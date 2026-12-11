//! Compare leanSPHINCS-style Automated key generation across thread counts and hashes.

use blake2::digest::{Update, VariableOutput};
use blake2::Blake2sVar;
use std::hint::black_box;
use std::thread;
use std::time::Instant;

const N: usize = 18;
const V: usize = 36;
const W: usize = 16;
const CHAIN: u8 = 0;
const WOTS_PK: u8 = 1;
const TREE: u8 = 2;
const WOTS_PRF: u8 = 5;
const KEYS: u8 = 9;
const AUTOMATED: u32 = 18;

#[derive(Clone, Copy)]
enum HashKind {
    Keccak,
    Blake2s,
    Blake3,
}

fn hash_name(kind: HashKind) -> &'static str {
    match kind {
        HashKind::Keccak => "keccak256",
        HashKind::Blake2s => "blake2s",
        HashKind::Blake3 => "blake3",
    }
}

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

fn blake2s(data: &[u8], out: &mut [u8]) {
    let mut hasher = Blake2sVar::new(out.len()).expect("blake2s output length");
    hasher.update(data);
    hasher.finalize_variable(out).expect("blake2s finalize");
}

fn blake2s32(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    blake2s(data, &mut out);
    out
}

fn blake3_hash(data: &[u8], out: &mut [u8]) {
    let mut hasher = blake3::Hasher::new();
    hasher.update(data);
    hasher.finalize_xof().fill(out);
}

fn blake3_32(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    blake3_hash(data, &mut out);
    out
}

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

fn th(kind: HashKind, p: &[u8; N], address: &[u8; 22], payload: &[u8]) -> [u8; N] {
    let mut buf = [0u8; 18 + 22 + 36 * 18];
    let len = 18 + 22 + payload.len();
    buf[..18].copy_from_slice(p);
    buf[18..40].copy_from_slice(address);
    buf[40..len].copy_from_slice(payload);
    let mut out = [0u8; N];
    match kind {
        HashKind::Keccak => {
            let hash = keccak256(&buf[..len]);
            out.copy_from_slice(&hash[..N]);
        }
        HashKind::Blake2s => blake2s(&buf[..len], &mut out),
        HashKind::Blake3 => blake3_hash(&buf[..len], &mut out),
    }
    out
}

fn secrets(kind: HashKind, p: &[u8; N], seed: &[u8; 32], count: usize, address: &[u8; 22]) -> Vec<[u8; N]> {
    let mut input = [0u8; 18 + 22 + 32];
    input[..18].copy_from_slice(p);
    input[18..40].copy_from_slice(address);
    input[40..].copy_from_slice(seed);
    let mut raw = vec![0u8; count * N];
    match kind {
        HashKind::Keccak => shake256(&input, &mut raw),
        HashKind::Blake2s => expand_blake2s(&input, &mut raw),
        HashKind::Blake3 => blake3_hash(&input, &mut raw),
    }
    raw.chunks_exact(N)
        .map(|chunk| {
            let mut item = [0u8; N];
            item.copy_from_slice(chunk);
            item
        })
        .collect()
}

fn expand_blake2s(input: &[u8], out: &mut [u8]) {
    let mut written = 0usize;
    let mut counter = 0u32;
    while written < out.len() {
        let mut block_in = [0u8; 18 + 22 + 32 + 4];
        block_in[..input.len()].copy_from_slice(input);
        block_in[input.len()..].copy_from_slice(&counter.to_be_bytes());
        let take = (out.len() - written).min(32);
        blake2s(&block_in, &mut out[written..written + take]);
        written += take;
        counter += 1;
    }
}

fn chain(
    kind: HashKind,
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

fn wots_pk(kind: HashKind, p: &[u8; N], seed: &[u8; 32], layer: u8, tree: u64, leaf: u32) -> [u8; N] {
    let starts = secrets(kind, p, seed, V, &adrs(layer, tree, WOTS_PRF, leaf, 0, 0));
    let mut ends = [0u8; V * N];
    for (i, start) in starts.iter().enumerate() {
        let end = chain(kind, p, layer, tree, leaf, i as u32, *start, 0, W - 1);
        ends[i * N..(i + 1) * N].copy_from_slice(&end);
    }
    th(kind, p, &adrs(layer, tree, WOTS_PK, leaf, 0, 0), &ends)
}

fn tree_node(kind: HashKind, p: &[u8; N], height: u32, index: u32, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
    let mut pair = [0u8; 2 * N];
    pair[..N].copy_from_slice(left);
    pair[N..].copy_from_slice(right);
    th(kind, p, &adrs(2, 0, TREE, 0, height, index), &pair)
}

fn merkle_root(kind: HashKind, p: &[u8; N], leaves: &[[u8; N]]) -> [u8; N] {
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

fn derive_keys(kind: HashKind, seed: &[u8; 32], b: u32) -> [u8; N] {
    let mut input = Vec::with_capacity(11 + 1 + 22 + 32);
    input.extend_from_slice(b"leanSPHINCS");
    input.extend_from_slice(&[0u8; 6]);
    input.push(b as u8);
    input.extend_from_slice(&adrs(0, 0, KEYS, 0, 0, 0));
    input.extend_from_slice(seed);
    let mut out = [0u8; N + 32];
    match kind {
        HashKind::Keccak => shake256(&input, &mut out),
        HashKind::Blake2s => expand_blake2s(&input, &mut out),
        HashKind::Blake3 => blake3_hash(&input, &mut out),
    }
    let mut p = [0u8; N];
    p.copy_from_slice(&out[..N]);
    p
}

fn compute_leaves(kind: HashKind, p: &[u8; N], seed: &[u8; 32], count: usize, threads: usize) -> Vec<[u8; N]> {
    let mut leaves = vec![[0u8; N]; count];
    if threads <= 1 {
        for (index, leaf) in leaves.iter_mut().enumerate() {
            *leaf = wots_pk(kind, p, seed, 2, 0, index as u32);
        }
        return leaves;
    }
    let chunk = count.div_ceil(threads);
    let p = *p;
    let seed = *seed;
    thread::scope(|scope| {
        for (slot, part) in leaves.chunks_mut(chunk).enumerate() {
            scope.spawn(move || {
                let start = slot * chunk;
                for (offset, leaf) in part.iter_mut().enumerate() {
                    *leaf = wots_pk(kind, &p, &seed, 2, 0, (start + offset) as u32);
                }
            });
        }
    });
    leaves
}

fn keygen(kind: HashKind, seed: &[u8; 32], b: u32, threads: usize) -> [u8; 36] {
    let p = derive_keys(kind, seed, b);
    let count = 1usize << b;
    let leaves = compute_leaves(kind, &p, seed, count, threads);
    let root = merkle_root(kind, &p, &leaves);
    let mut pk = [0u8; 36];
    pk[..N].copy_from_slice(&p);
    pk[N..].copy_from_slice(&root);
    pk
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn time_keygen(kind: HashKind, seed: &[u8; 32], b: u32, threads: usize) -> (f64, [u8; 36]) {
    let started = Instant::now();
    let pk = keygen(kind, seed, b, threads);
    (started.elapsed().as_secs_f64() * 1000.0, pk)
}

fn bench_raw(name: &str, iterations: u32, hash: impl FnMut(&[u8]) -> u8) {
    bench_raw_sized("raw", name, 58, iterations, hash);
}

fn bench_raw_sized(
    record: &str,
    name: &str,
    input_len: usize,
    iterations: u32,
    mut hash: impl FnMut(&[u8]) -> u8,
) {
    let mut input = vec![0u8; input_len];
    for (i, byte) in input.iter_mut().enumerate() {
        *byte = (i % 251) as u8;
    }
    let warmup = if input_len > 65_536 { 20 } else { 2_000 };
    for i in 0..warmup {
        input[0] = i as u8;
        black_box(hash(&input));
    }
    let started = Instant::now();
    let mut sink = 0u8;
    for i in 0..iterations {
        input[0] = i as u8;
        if input_len > 1 {
            input[1] = (i >> 8) as u8;
        }
        sink ^= hash(&input);
    }
    let elapsed = started.elapsed().as_secs_f64();
    black_box(sink);
    let ns = elapsed * 1e9 / f64::from(iterations);
    let mbps = (f64::from(iterations) * input_len as f64) / elapsed / 1_000_000.0;
    if record == "raw" {
        println!("raw,{name},{iterations},{elapsed:.6},{ns:.2},{mbps:.2}");
    } else {
        println!(
            "rawlen,{name},{input_len},{iterations},{elapsed:.6},{ns:.2},{mbps:.2}"
        );
    }
}

fn bench_raw_lengths() {
    for (input_len, iterations) in [
        (688usize, 100_000u32),
        (4_096, 20_000),
        (65_536, 2_000),
        (1_048_576, 200),
    ] {
        bench_raw_sized("rawlen", "keccak256", input_len, iterations, |input| {
            keccak256(input)[0]
        });
        bench_raw_sized("rawlen", "blake2s", input_len, iterations, |input| {
            let mut out = [0u8; 18];
            blake2s(input, &mut out);
            out[0]
        });
        bench_raw_sized("rawlen", "blake3", input_len, iterations, |input| {
            let mut out = [0u8; 18];
            blake3_hash(input, &mut out);
            out[0]
        });
    }
}

fn main() {
    let empty = keccak256(b"");
    assert_eq!(
        hex(&empty),
        "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    );
    let blake_empty = blake2s32(b"");
    assert_eq!(
        hex(&blake_empty),
        "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9"
    );
    let blake3_empty = blake3_32(b"");
    assert_eq!(
        hex(&blake3_empty),
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );

    let threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let seed = [7u8; 32];
    println!("meta,threads,{threads}");
    println!("meta,machine,Apple M4 Pro");

    bench_raw("keccak256-58", 400_000, |input| keccak256(input)[0]);
    bench_raw("blake2s-58", 400_000, |input| {
        let mut out = [0u8; 18];
        blake2s(input, &mut out);
        out[0]
    });
    bench_raw("blake2s256-58", 400_000, |input| blake2s32(input)[0]);
    bench_raw("blake3-58", 400_000, |input| {
        let mut out = [0u8; 18];
        blake3_hash(input, &mut out);
        out[0]
    });
    bench_raw_lengths();

    // Warm the keygen path with a small tree before the timed Automated runs.
    let _ = keygen(HashKind::Keccak, &seed, 10, 1);
    let _ = keygen(HashKind::Blake2s, &seed, 10, 1);
    let _ = keygen(HashKind::Blake3, &seed, 10, 1);

    let cases = [
        ("single-keccak", HashKind::Keccak, 1usize),
        ("single-blake2s", HashKind::Blake2s, 1usize),
        ("single-blake3", HashKind::Blake3, 1usize),
        ("multi-keccak", HashKind::Keccak, threads),
        ("multi-blake2s", HashKind::Blake2s, threads),
        ("multi-blake3", HashKind::Blake3, threads),
    ];

    let mut keccak_single = None;
    let mut blake2s_single = None;
    let mut blake3_single = None;
    for (name, kind, thread_count) in cases {
        let (ms, pk) = time_keygen(kind, &seed, AUTOMATED, thread_count);
        println!(
            "keygen,{name},{},{thread_count},{ms:.3},{}",
            hash_name(kind),
            hex(&pk)
        );
        match (kind, thread_count) {
            (HashKind::Keccak, 1) => keccak_single = Some(pk),
            (HashKind::Blake2s, 1) => blake2s_single = Some(pk),
            (HashKind::Blake3, 1) => blake3_single = Some(pk),
            (HashKind::Keccak, _) => assert_eq!(Some(pk), keccak_single),
            (HashKind::Blake2s, _) => assert_eq!(Some(pk), blake2s_single),
            (HashKind::Blake3, _) => assert_eq!(Some(pk), blake3_single),
        }
    }

    // A second pass of the faster cases, to show run-to-run spread.
    for (name, kind, thread_count) in [
        ("multi-keccak-repeat", HashKind::Keccak, threads),
        ("multi-blake2s-repeat", HashKind::Blake2s, threads),
        ("multi-blake3-repeat", HashKind::Blake3, threads),
        ("single-blake2s-repeat", HashKind::Blake2s, 1usize),
        ("single-blake3-repeat", HashKind::Blake3, 1usize),
    ] {
        let (ms, pk) = time_keygen(kind, &seed, AUTOMATED, thread_count);
        println!(
            "keygen,{name},{},{thread_count},{ms:.3},{}",
            hash_name(kind),
            hex(&pk)
        );
    }
}
