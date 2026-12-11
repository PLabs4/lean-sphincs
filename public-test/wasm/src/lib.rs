//! Browser key generation for Ethereum EOA accounts and leanSPHINCS PQA accounts.

use blake2::digest::{KeyInit, Mac};
use blake2::{Blake2b512, Blake2bMac512, Blake2s256, Digest};

const N: usize = 18;
const STANDARD: u32 = 10;
const AUTOMATED: u32 = 18;

const CHAIN: u8 = 0;
const WOTS_PK: u8 = 1;
const TREE: u8 = 2;
const WOTS_PRF: u8 = 5;
const SURROGATE: u8 = 8;
const KEYS: u8 = 9;
const V: usize = 36;
const W: usize = 16;

static mut SEED: [u8; 32] = [0; 32];
static mut EOA_PRIV: [u8; 32] = [0; 32];
static mut EOA_ADDR: [u8; 20] = [0; 20];
static mut EOA_CHECK: [u8; 20] = [0; 20];
static mut PK: [u8; 36] = [0; 36];
static mut PUBLIC: [u8; N] = [0; N];
static mut LEAF_OUT: Vec<u8> = Vec::new();
static mut LEAF_STORE: Vec<u8> = Vec::new();

fn hash_kind(kind: u32) -> u32 {
    if kind == 1 {
        1
    } else {
        0
    }
}

struct Keygen {
    seed: [u8; 32],
    b: u32,
    kind: u32,
    p: [u8; N],
    leaves: Vec<[u8; N]>,
    done: usize,
}

static mut JOB: Option<Keygen> = None;

// ---------------------------------------------------------------- Keccak

const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

const ROT: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];
const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

fn keccak_f(s: &mut [u64; 25]) {
    for round in 0..24 {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                s[x + 5 * y] ^= d;
            }
        }
        let mut lane = s[1];
        for i in 0..24 {
            let next = PI[i];
            let tmp = s[next];
            s[next] = lane.rotate_left(ROT[i]);
            lane = tmp;
        }
        for y in 0..5 {
            let row = [
                s[5 * y],
                s[5 * y + 1],
                s[5 * y + 2],
                s[5 * y + 3],
                s[5 * y + 4],
            ];
            for x in 0..5 {
                s[5 * y + x] = row[x] ^ ((!row[(x + 1) % 5]) & row[(x + 2) % 5]);
            }
        }
        s[0] ^= RC[round];
    }
}

fn absorb_block(state: &mut [u64; 25], block: &[u8]) {
    for i in 0..17 {
        let mut lane = [0u8; 8];
        lane.copy_from_slice(&block[i * 8..i * 8 + 8]);
        state[i] ^= u64::from_le_bytes(lane);
    }
    keccak_f(state);
}

fn sponge(data: &[u8], suffix: u8, out: &mut [u8]) {
    let mut padded = Vec::with_capacity(data.len() + 136);
    padded.extend_from_slice(data);
    padded.push(suffix);
    while padded.len() % 136 != 0 {
        padded.push(0);
    }
    let last = padded.len() - 1;
    padded[last] |= 0x80;

    let mut state = [0u64; 25];
    for chunk in padded.chunks_exact(136) {
        absorb_block(&mut state, chunk);
    }

    let mut written = 0;
    loop {
        let mut block = [0u8; 136];
        for i in 0..17 {
            block[i * 8..i * 8 + 8].copy_from_slice(&state[i].to_le_bytes());
        }
        let take = (out.len() - written).min(136);
        out[written..written + take].copy_from_slice(&block[..take]);
        written += take;
        if written == out.len() {
            break;
        }
        keccak_f(&mut state);
    }
}

fn keccak256(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    sponge(data, 0x01, &mut out);
    out
}

fn shake256(data: &[u8], out: &mut [u8]) {
    sponge(data, 0x1f, out);
}

fn blake2s256(data: &[u8]) -> [u8; 32] {
    let mut hasher = Blake2s256::new();
    Digest::update(&mut hasher, data);
    hasher.finalize().into()
}

fn blake2b512(data: &[u8]) -> [u8; 64] {
    let mut hasher = Blake2b512::new();
    Digest::update(&mut hasher, data);
    hasher.finalize().into()
}

fn blake2b512_keyed(key: &[u8], data: &[u8]) -> [u8; 64] {
    let mut mac = <Blake2bMac512 as KeyInit>::new_from_slice(key).expect("blake2b key length");
    Mac::update(&mut mac, data);
    mac.finalize().into_bytes().into()
}

fn take_n(digest: &[u8]) -> [u8; N] {
    let mut out = [0u8; N];
    out.copy_from_slice(&digest[..N]);
    out
}

// ---------------------------------------------------------------- leanSPHINCS keygen

fn adrs(layer: u8, tree: u64, typ: u8, keypair: u32, word2: u32, word3: u32) -> [u8; 22] {
    let mut out = [0u8; 22];
    out[0] = layer;
    out[1..9].copy_from_slice(&tree.to_be_bytes());
    out[9] = typ;
    out[10..14].copy_from_slice(&keypair.to_be_bytes());
    out[14..18].copy_from_slice(&word2.to_be_bytes());
    out[18..22].copy_from_slice(&word3.to_be_bytes());
    out
}

fn th(kind: u32, p: &[u8; N], address: &[u8; 22], payload: &[u8]) -> [u8; N] {
    let mut buf = [0u8; 18 + 22 + 36 * 18];
    let len = 18 + 22 + payload.len();
    buf[..18].copy_from_slice(p);
    buf[18..40].copy_from_slice(address);
    buf[40..len].copy_from_slice(payload);
    if kind == 1 {
        if address[9] == TREE || address[9] == WOTS_PK {
            take_n(&blake2b512(&buf[..len]))
        } else {
            take_n(&blake2s256(&buf[..len]))
        }
    } else {
        let hash = keccak256(&buf[..len]);
        let mut out = [0u8; N];
        out.copy_from_slice(&hash[..N]);
        out
    }
}

fn secrets(p: &[u8; N], seed: &[u8; 32], count: usize, address: &[u8; 22]) -> Vec<[u8; N]> {
    let mut input = [0u8; 18 + 22 + 32];
    input[..18].copy_from_slice(p);
    input[18..40].copy_from_slice(address);
    input[40..].copy_from_slice(seed);
    let mut raw = vec![0u8; count * N];
    shake256(&input, &mut raw);
    raw.chunks_exact(N)
        .map(|chunk| {
            let mut item = [0u8; N];
            item.copy_from_slice(chunk);
            item
        })
        .collect()
}

fn blake2_secret(
    p: &[u8; N],
    seed: &[u8; 32],
    layer: u8,
    tree: u64,
    leaf: u32,
    index: u32,
) -> [u8; N] {
    let address = adrs(layer, tree, WOTS_PRF, leaf, index, 0);
    let mut input = [0u8; 18 + 22 + 32];
    input[..18].copy_from_slice(p);
    input[18..40].copy_from_slice(&address);
    input[40..].copy_from_slice(seed);
    take_n(&blake2s256(&input))
}

fn chain(
    kind: u32,
    p: &[u8; N],
    layer: u8,
    tree: u64,
    leaf: u32,
    index: u32,
    mut value: [u8; N],
    start: usize,
    end: usize,
) -> [u8; N] {
    for j in start..end {
        value = th(
            kind,
            p,
            &adrs(layer, tree, CHAIN, leaf, index, j as u32),
            &value,
        );
    }
    value
}

fn wots_pk(kind: u32, p: &[u8; N], seed: &[u8; 32], layer: u8, tree: u64, leaf: u32) -> [u8; N] {
    let starts: Vec<[u8; N]> = if kind == 1 {
        (0..V)
            .map(|index| blake2_secret(p, seed, layer, tree, leaf, index as u32))
            .collect()
    } else {
        secrets(p, seed, V, &adrs(layer, tree, WOTS_PRF, leaf, 0, 0))
    };
    let mut ends = [0u8; V * N];
    for (i, start) in starts.iter().enumerate() {
        let end = chain(kind, p, layer, tree, leaf, i as u32, *start, 0, W - 1);
        ends[i * N..(i + 1) * N].copy_from_slice(&end);
    }
    th(kind, p, &adrs(layer, tree, WOTS_PK, leaf, 0, 0), &ends)
}

fn tree_node(kind: u32, p: &[u8; N], height: u32, index: u32, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
    let mut pair = [0u8; 2 * N];
    pair[..N].copy_from_slice(left);
    pair[N..].copy_from_slice(right);
    th(kind, p, &adrs(2, 0, TREE, 0, height, index), &pair)
}

fn merkle_root(kind: u32, p: &[u8; N], leaves: &[[u8; N]]) -> [u8; N] {
    let mut level = leaves.to_vec();
    let mut height = 1u32;
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for i in 0..level.len() / 2 {
            next.push(tree_node(
                kind,
                p,
                height,
                i as u32,
                &level[2 * i],
                &level[2 * i + 1],
            ));
        }
        level = next;
        height += 1;
    }
    level[0]
}

fn derive_keys(kind: u32, seed: &[u8; 32], b: u32) -> ([u8; N], [u8; 32]) {
    let mut input = Vec::with_capacity(11 + 1 + 22 + 32);
    input.extend_from_slice(b"leanSPHINCS");
    input.extend_from_slice(&[0u8; 6]);
    input.push(b as u8);
    input.extend_from_slice(&adrs(0, 0, KEYS, 0, 0, 0));
    input.extend_from_slice(seed);
    let mut out = [0u8; N + 32];
    if kind == 1 {
        let digest = blake2b512_keyed(seed, &input);
        out[..N].copy_from_slice(&digest[..N]);
    } else {
        shake256(&input, &mut out);
    }
    let mut p = [0u8; N];
    let mut prf = [0u8; 32];
    p.copy_from_slice(&out[..N]);
    prf.copy_from_slice(&out[N..]);
    (p, prf)
}

fn surrogates(kind: u32, p: &[u8; N], seed: &[u8; 32], count: usize) -> Vec<[u8; N]> {
    if kind != 1 {
        return secrets(p, seed, count, &adrs(2, 0, SURROGATE, 0, 0, 0));
    }
    (0..count)
        .map(|index| {
            let address = adrs(2, 0, SURROGATE, 0, index as u32, 0);
            let mut input = [0u8; 18 + 22 + 32];
            input[..18].copy_from_slice(p);
            input[18..40].copy_from_slice(&address);
            input[40..].copy_from_slice(seed);
            take_n(&blake2b512_keyed(seed, &input))
        })
        .collect()
}

fn finish_key(kind: u32, job: &Keygen) -> [u8; 36] {
    let mut root = merkle_root(kind, &job.p, &job.leaves);
    if job.b < 18 {
        let above = surrogates(kind, &job.p, &job.seed, (18 - job.b) as usize);
        for (offset, surrogate) in above.iter().enumerate() {
            root = tree_node(kind, &job.p, job.b + 1 + offset as u32, 0, &root, surrogate);
        }
    }
    let mut pk = [0u8; 36];
    pk[..N].copy_from_slice(&job.p);
    pk[N..].copy_from_slice(&root);
    pk
}

fn keygen_public(kind: u32, seed: &[u8; 32], b: u32) -> [u8; 36] {
    let (p, _) = derive_keys(kind, seed, b);
    let count = 1usize << b;
    let mut leaves = Vec::with_capacity(count);
    for leaf in 0..count {
        leaves.push(wots_pk(kind, &p, seed, 2, 0, leaf as u32));
    }
    finish_key(
        kind,
        &Keygen {
            seed: *seed,
            b,
            kind,
            p,
            leaves,
            done: count,
        },
    )
}

// ---------------------------------------------------------------- secp256k1

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fe([u64; 4]);

const P: Fe = Fe([
    0xFFFFFFFEFFFFFC2F,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
]);

const GX: Fe = Fe([
    0x59F2815B16F81798,
    0x029BFCDB2DCE28D9,
    0x55A06295CE870B07,
    0x79BE667EF9DCBBAC,
]);
const GY: Fe = Fe([
    0x9C47D08FFB10D4B8,
    0xFD17B448A6855419,
    0x5DA4FBFC0E1108A8,
    0x483ADA7726A3C465,
]);

const N_ORDER: [u8; 32] = [
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41,
];

fn fe_zero() -> Fe {
    Fe([0; 4])
}

fn fe_one() -> Fe {
    Fe([1, 0, 0, 0])
}

fn fe_is_zero(a: Fe) -> bool {
    a.0 == [0; 4]
}

fn fe_ge(a: Fe, b: Fe) -> bool {
    for i in (0..4).rev() {
        if a.0[i] != b.0[i] {
            return a.0[i] > b.0[i];
        }
    }
    true
}

fn fe_add(a: Fe, b: Fe) -> Fe {
    let mut r = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let sum = a.0[i] as u128 + b.0[i] as u128 + carry;
        r[i] = sum as u64;
        carry = sum >> 64;
    }
    let mut out = Fe(r);
    if carry != 0 || fe_ge(out, P) {
        out = fe_sub_raw(out, P);
    }
    out
}

fn fe_sub_raw(a: Fe, b: Fe) -> Fe {
    let mut r = [0u64; 4];
    let mut borrow = 0i128;
    for i in 0..4 {
        let diff = a.0[i] as i128 - b.0[i] as i128 - borrow;
        if diff < 0 {
            r[i] = (diff + (1i128 << 64)) as u64;
            borrow = 1;
        } else {
            r[i] = diff as u64;
            borrow = 0;
        }
    }
    Fe(r)
}

fn fe_sub(a: Fe, b: Fe) -> Fe {
    if fe_ge(a, b) {
        fe_sub_raw(a, b)
    } else {
        fe_sub_raw(P, fe_sub_raw(b, a))
    }
}

fn fe_neg(a: Fe) -> Fe {
    if fe_is_zero(a) {
        a
    } else {
        fe_sub_raw(P, a)
    }
}

fn fe_mul(a: Fe, b: Fe) -> Fe {
    let mut t = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let idx = i + j;
            let cur = t[idx] as u128 + (a.0[i] as u128) * (b.0[j] as u128) + carry;
            t[idx] = cur as u64;
            carry = cur >> 64;
        }
        let mut k = i + 4;
        while carry != 0 && k < 8 {
            let cur = t[k] as u128 + carry;
            t[k] = cur as u64;
            carry = cur >> 64;
            k += 1;
        }
    }
    fe_reduce(t)
}

fn fe_reduce(t: [u64; 8]) -> Fe {
    const C: u128 = 0x1_0000_03D1;
    let mut low = [t[0], t[1], t[2], t[3]];
    let high = [t[4], t[5], t[6], t[7]];

    let mut prod = [0u64; 5];
    let mut carry = 0u128;
    for i in 0..4 {
        let cur = high[i] as u128 * C + carry;
        prod[i] = cur as u64;
        carry = cur >> 64;
    }
    prod[4] = carry as u64;

    carry = 0;
    for i in 0..4 {
        let sum = low[i] as u128 + prod[i] as u128 + carry;
        low[i] = sum as u64;
        carry = sum >> 64;
    }
    let mut overflow = carry + prod[4] as u128;

    while overflow != 0 {
        let mut fold = [0u64; 5];
        let mut c = overflow * C;
        fold[0] = c as u64;
        c >>= 64;
        fold[1] = c as u64;
        carry = 0;
        for i in 0..4 {
            let sum = low[i] as u128 + fold[i] as u128 + carry;
            low[i] = sum as u64;
            carry = sum >> 64;
        }
        overflow = carry + fold[4] as u128;
    }

    let mut out = Fe(low);
    while fe_ge(out, P) {
        out = fe_sub_raw(out, P);
    }
    out
}

fn fe_sqr(a: Fe) -> Fe {
    fe_mul(a, a)
}

fn fe_pow(base: Fe, exp: [u64; 4]) -> Fe {
    let mut result = fe_one();
    for bit in (0..256).rev() {
        result = fe_sqr(result);
        if (exp[bit / 64] >> (bit % 64)) & 1 == 1 {
            result = fe_mul(result, base);
        }
    }
    result
}

fn fe_inv(a: Fe) -> Fe {
    // p - 2
    fe_pow(
        a,
        [
            0xFFFFFFFEFFFFFC2D,
            0xFFFFFFFFFFFFFFFF,
            0xFFFFFFFFFFFFFFFF,
            0xFFFFFFFFFFFFFFFF,
        ],
    )
}

fn fe_from_bytes(bytes: &[u8; 32]) -> Fe {
    let mut limbs = [0u64; 4];
    for i in 0..4 {
        let mut chunk = [0u8; 8];
        chunk.copy_from_slice(&bytes[(3 - i) * 8..(4 - i) * 8]);
        limbs[i] = u64::from_be_bytes(chunk);
    }
    Fe(limbs)
}

fn fe_to_bytes(a: Fe) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[(3 - i) * 8..(4 - i) * 8].copy_from_slice(&a.0[i].to_be_bytes());
    }
    out
}

fn fe_mul_small(a: Fe, k: u64) -> Fe {
    let mut out = fe_zero();
    for _ in 0..k {
        out = fe_add(out, a);
    }
    out
}

#[derive(Clone, Copy)]
struct Point {
    x: Fe,
    y: Fe,
    inf: bool,
}

fn point_inf() -> Point {
    Point {
        x: fe_zero(),
        y: fe_zero(),
        inf: true,
    }
}

fn point_double(p: Point) -> Point {
    if p.inf || fe_is_zero(p.y) {
        return point_inf();
    }
    let lambda = fe_mul(
        fe_mul_small(fe_sqr(p.x), 3),
        fe_inv(fe_mul_small(p.y, 2)),
    );
    let x = fe_sub(fe_sub(fe_sqr(lambda), p.x), p.x);
    let y = fe_sub(fe_mul(lambda, fe_sub(p.x, x)), p.y);
    Point { x, y, inf: false }
}

fn point_add(a: Point, b: Point) -> Point {
    if a.inf {
        return b;
    }
    if b.inf {
        return a;
    }
    if a.x == b.x {
        if a.y == b.y {
            return point_double(a);
        }
        return point_inf();
    }
    let lambda = fe_mul(fe_sub(b.y, a.y), fe_inv(fe_sub(b.x, a.x)));
    let x = fe_sub(fe_sub(fe_sqr(lambda), a.x), b.x);
    let y = fe_sub(fe_mul(lambda, fe_sub(a.x, x)), a.y);
    Point { x, y, inf: false }
}

fn scalar_mul_g(scalar: &[u8; 32]) -> Point {
    let mut result = point_inf();
    let generator = Point {
        x: GX,
        y: GY,
        inf: false,
    };
    for byte in scalar {
        for bit in (0..8).rev() {
            result = point_double(result);
            if (byte >> bit) & 1 == 1 {
                result = point_add(result, generator);
            }
        }
    }
    result
}

fn valid_private_key(key: &[u8; 32]) -> bool {
    if key.iter().all(|b| *b == 0) {
        return false;
    }
    key.as_slice() < N_ORDER.as_slice()
}

fn address_from_private(key: &[u8; 32]) -> Option<[u8; 20]> {
    if !valid_private_key(key) {
        return None;
    }
    let point = scalar_mul_g(key);
    if point.inf {
        return None;
    }
    let mut pub_bytes = [0u8; 64];
    pub_bytes[..32].copy_from_slice(&fe_to_bytes(point.x));
    pub_bytes[32..].copy_from_slice(&fe_to_bytes(point.y));
    let hash = keccak256(&pub_bytes);
    let mut addr = [0u8; 20];
    addr.copy_from_slice(&hash[12..]);
    Some(addr)
}

// ---------------------------------------------------------------- exports

#[no_mangle]
pub extern "C" fn seed_ptr() -> *mut u8 {
    core::ptr::addr_of_mut!(SEED) as *mut u8
}

#[no_mangle]
pub extern "C" fn eoa_priv_ptr() -> *mut u8 {
    core::ptr::addr_of_mut!(EOA_PRIV) as *mut u8
}

#[no_mangle]
pub extern "C" fn eoa_addr_ptr() -> *mut u8 {
    core::ptr::addr_of_mut!(EOA_ADDR) as *mut u8
}

#[no_mangle]
pub extern "C" fn eoa_check_ptr() -> *mut u8 {
    core::ptr::addr_of_mut!(EOA_CHECK) as *mut u8
}

#[no_mangle]
pub extern "C" fn pk_ptr() -> *mut u8 {
    core::ptr::addr_of_mut!(PK) as *mut u8
}

#[no_mangle]
pub extern "C" fn eoa_generate() -> i32 {
    unsafe {
        let mut key = SEED;
        if !valid_private_key(&key) {
            // Fold an out-of-range seed back into the valid range by hashing it.
            key = keccak256(&key);
            if !valid_private_key(&key) {
                return 0;
            }
        }
        match address_from_private(&key) {
            Some(addr) => {
                EOA_PRIV = key;
                EOA_ADDR = addr;
                1
            }
            None => 0,
        }
    }
}

#[no_mangle]
pub extern "C" fn eoa_rederive() -> i32 {
    unsafe {
        match address_from_private(&EOA_PRIV) {
            Some(addr) => {
                EOA_CHECK = addr;
                if addr == EOA_ADDR {
                    1
                } else {
                    0
                }
            }
            None => 0,
        }
    }
}

#[no_mangle]
pub extern "C" fn keygen_start(b: u32) -> i32 {
    keygen_start_kind(0, b)
}

#[no_mangle]
pub extern "C" fn keygen_start_kind(kind: u32, b: u32) -> i32 {
    if b != STANDARD && b != AUTOMATED {
        return 0;
    }
    unsafe {
        let seed = SEED;
        let kind = hash_kind(kind);
        let (p, _) = derive_keys(kind, &seed, b);
        PUBLIC = p;
        let count = 1usize << b;
        JOB = Some(Keygen {
            seed,
            b,
            kind,
            p,
            leaves: Vec::with_capacity(count),
            done: 0,
        });
        1
    }
}

#[no_mangle]
pub extern "C" fn public_ptr() -> *mut u8 {
    core::ptr::addr_of_mut!(PUBLIC) as *mut u8
}

#[no_mangle]
pub extern "C" fn prepare_kind(kind: u32, b: u32) -> i32 {
    if b != STANDARD && b != AUTOMATED {
        return 0;
    }
    unsafe {
        let seed = SEED;
        let (p, _) = derive_keys(hash_kind(kind), &seed, b);
        PUBLIC = p;
        1
    }
}

#[no_mangle]
pub extern "C" fn compute_leaves(kind: u32, start: u32, count: u32) -> *const u8 {
    unsafe {
        let seed = SEED;
        let p = PUBLIC;
        let kind = hash_kind(kind);
        LEAF_OUT.clear();
        LEAF_OUT.reserve(count as usize * N);
        for offset in 0..count {
            let leaf = wots_pk(kind, &p, &seed, 2, 0, start + offset);
            LEAF_OUT.extend_from_slice(&leaf);
        }
        LEAF_OUT.as_ptr()
    }
}

#[no_mangle]
pub extern "C" fn store_ptr(len: u32) -> *mut u8 {
    unsafe {
        LEAF_STORE.resize(len as usize, 0);
        LEAF_STORE.as_mut_ptr()
    }
}

#[no_mangle]
pub extern "C" fn finish_stored(kind: u32, b: u32) -> i32 {
    if b != STANDARD && b != AUTOMATED {
        return 0;
    }
    unsafe {
        let count = 1usize << b;
        if LEAF_STORE.len() != count * N {
            return 0;
        }
        let mut leaves = Vec::with_capacity(count);
        for chunk in LEAF_STORE.chunks_exact(N) {
            let mut leaf = [0u8; N];
            leaf.copy_from_slice(chunk);
            leaves.push(leaf);
        }
        let kind = hash_kind(kind);
        PK = finish_key(
            kind,
            &Keygen {
                seed: SEED,
                b,
                kind,
                p: PUBLIC,
                leaves,
                done: count,
            },
        );
        if PK.iter().all(|byte| *byte == 0) {
            0
        } else {
            1
        }
    }
}

#[no_mangle]
pub extern "C" fn keygen_step(batch: u32) -> u32 {
    unsafe {
        let Some(job) = JOB.as_mut() else {
            return 0;
        };
        let total = 1usize << job.b;
        let end = (job.done + batch as usize).min(total);
        while job.done < end {
            let leaf = wots_pk(job.kind, &job.p, &job.seed, 2, 0, job.done as u32);
            job.leaves.push(leaf);
            job.done += 1;
        }
        job.done as u32
    }
}

#[no_mangle]
pub extern "C" fn keygen_done() -> u32 {
    unsafe { JOB.as_ref().map(|job| job.done as u32).unwrap_or(0) }
}

#[no_mangle]
pub extern "C" fn keygen_total() -> u32 {
    unsafe { JOB.as_ref().map(|job| 1u32 << job.b).unwrap_or(0) }
}

#[no_mangle]
pub extern "C" fn keygen_finish() -> i32 {
    unsafe {
        let Some(mut job) = JOB.take() else {
            return 0;
        };
        let total = 1usize << job.b;
        while job.done < total {
            job.leaves
                .push(wots_pk(job.kind, &job.p, &job.seed, 2, 0, job.done as u32));
            job.done += 1;
        }
        if job.leaves.len() != total {
            return 0;
        }
        PK = finish_key(job.kind, &job);
        if PK.iter().all(|b| *b == 0) {
            0
        } else {
            1
        }
    }
}

#[no_mangle]
pub extern "C" fn keccak_empty_ok() -> i32 {
    let hash = keccak256(b"");
    let expected = [
        0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03,
        0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85,
        0xa4, 0x70,
    ];
    if hash == expected {
        1
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keccak_empty() {
        assert_eq!(keccak_empty_ok(), 1);
    }

    #[test]
    fn standard_zero_seed_matches_reference() {
        let pk = keygen_public(0, &[0u8; 32], STANDARD);
        let hex: String = pk.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(
            hex,
            "bfa620a555fbb192a36d609f2004d659b720b63e4d20df2634c6115701c4ffffa4897b29"
        );
    }

    #[test]
    fn blake_standard_differs_and_is_stable() {
        let first = keygen_public(1, &[0u8; 32], STANDARD);
        let second = keygen_public(1, &[0u8; 32], STANDARD);
        let current = keygen_public(0, &[0u8; 32], STANDARD);
        assert_eq!(first, second);
        assert_ne!(first, current);
        assert!(first.iter().any(|byte| *byte != 0));
    }

    fn ranged_key(kind: u32, seed: &[u8; 32], b: u32) -> [u8; 36] {
        let (p, _) = derive_keys(kind, seed, b);
        let count = 1usize << b;
        let mut leaves = Vec::with_capacity(count);
        let mut leaf = 0usize;
        while leaf < count {
            let end = (leaf + 32).min(count);
            for index in leaf..end {
                leaves.push(wots_pk(kind, &p, seed, 2, 0, index as u32));
            }
            leaf = end;
        }
        finish_key(
            kind,
            &Keygen {
                seed: *seed,
                b,
                kind,
                p,
                leaves,
                done: count,
            },
        )
    }

    #[test]
    fn ranged_standard_leaves_match_sequential_key() {
        let seed = [0u8; 32];
        let (p, _) = derive_keys(0, &seed, STANDARD);
        let count = 1usize << STANDARD;
        let mut leaves = Vec::with_capacity(count);
        let mut leaf = 0usize;
        while leaf < count {
            let end = (leaf + 32).min(count);
            for index in leaf..end {
                leaves.push(wots_pk(0, &p, &seed, 2, 0, index as u32));
            }
            leaf = end;
        }
        let ranged = finish_key(
            0,
            &Keygen {
                seed,
                b: STANDARD,
                kind: 0,
                p,
                leaves,
                done: count,
            },
        );
        assert_eq!(ranged, keygen_public(0, &seed, STANDARD));
        assert_eq!(ranged_key(0, &seed, STANDARD), keygen_public(0, &seed, STANDARD));
        assert_eq!(ranged_key(1, &seed, STANDARD), keygen_public(1, &seed, STANDARD));
    }

    #[test]
    #[ignore]
    fn automated_seed_seven_matches_benchmark() {
        let current = keygen_public(0, &[7u8; 32], AUTOMATED);
        let blake = keygen_public(1, &[7u8; 32], AUTOMATED);
        let hex = |pk: [u8; 36]| pk.iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(
            hex(current),
            "e3013c3fb819a68182cf0dd9a16c3f41cfe9095eb7a42adacdd98c11453bf14b780f7e3f"
        );
        assert_eq!(
            hex(blake),
            "60c82f670f8efee39f130bff48e3c2f710960c887b023345d945d2ea913f37b6f47a6684"
        );
    }

    #[test]
    fn eoa_private_key_one_address() {
        let mut key = [0u8; 32];
        key[31] = 1;
        let addr = address_from_private(&key).unwrap();
        let hex: String = addr.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex, "7e5f4552091a69125d5dfcb7b8c2659029395bdf");
    }

    #[test]
    fn fe_sub_less_than_works() {
        let a = Fe([1, 0, 0, 0]);
        let b = Fe([2, 0, 0, 0]);
        let diff = fe_sub(a, b);
        let expected = fe_sub_raw(P, Fe([1, 0, 0, 0]));
        assert_eq!(diff, expected);
    }
}

// silence unused warning for prf in derive if needed
#[allow(dead_code)]
fn _keep_fe_from_bytes() {
    let _ = fe_from_bytes(&[0u8; 32]);
}
