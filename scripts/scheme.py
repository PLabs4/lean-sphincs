#!/usr/bin/env python3
"""Size and hash costs of leanSphincs at 143 bits, a stateless hash-based signature with one parameter set.

The scheme: FORS under a hypertree of three layers of XMSS trees of WOTS+C one-time keys, FIPS 205's layout with
Keccak-256.

    hash values         n = 18 bytes (the claim: 143 bits of security)
    messages            m = 36 bytes (288 bits, 2n)
    hypertree           three layers, heights 22 (top), 6 and 6: h = 34, 2^34 FORS instances
    FORS                k = 18 trees of height a = 9, compressed into one 18-byte FORS key
    WOTS+C              v = 36 chains of length 16, target sum T = 340, a 4-byte counter (one key per layer)

One parameter set and one verifier for every signer; how much of the hypertree a key builds is the signer's
choice, which a verifier does not see. A key may keep a subtree of 2^b leaves of the top layer (the nodes above
it are pseudorandom surrogates) and grind the randomizer of a signature until its index lands in it, 2^(22 - b)
attempts on average; the two lower trees of a signature (64 leaves each) are rebuilt when it is made. Two modes:

    standard users (hardware wallets, phones, laptops)   keep 2^9 leaves of the top layer (16 KiB of cache), rebuild the lower trees
    automated users                      keep the whole top layer, 2^22 leaves

A hash of a tree, of FORS or of a chain is Keccak-256(P || ADRS || payload) truncated to n bytes, P the n-byte
public parameter and ADRS FIPS 205's 22-byte compressed address (the WOTS+C encoding and the digest keep more of the 32 bytes:
the 144 bits of the 36 digits, and every byte), and l bytes cost floor(l / 136) + 1 Keccak-f permutations, the
unit of every cost here. The digest is one call in FIPS 205's H_msg layout, R || P || root || M' with
M' = 0x00 || 40 || context || m (132 bytes: the context is 40 bytes, the message m 36), read as FIPS 205 does: one permutation,
so a grinding attempt costs one permutation; so does a WOTS+C counter.

The signer derives its secrets with SHAKE256 over P || ADRS || SK.seed, read as an extendable output: one call for
the 36 chain starts of a one-time key, one call for the 512 leaf secrets of a FORS tree (at the address of its first
leaf), each a permutation plus one per further 136 bytes. A verifier never derives a secret: it only computes
Keccak-256.

The lifetimes, at 143 bits (BITS), are the limits formal/ proves (LIMITS), and nothing
else: by reachable height r, the key signing with 2^r of the 2^34 FORS instances (21 = 9 + 6 + 6 for the standard users,
34 for the automated users).

    python3 scripts/scheme.py            a summary
    python3 scripts/scheme.py --json     every figure of the site (site/data.json)
"""

import argparse
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- the parameters

N = 18            # bytes of a hash value
BITS = 8 * N - 1  # the security claim: q hash queries forge with probability at most q / 2^143
LAYERS = (22, 6, 6)  # the heights of the layers, top first
TOP, LOWER = LAYERS[0], LAYERS[1:]
HEIGHT = sum(LAYERS)  # h: 2^h FORS instances
FORS_TREES, FORS_HEIGHT = 18, 9
MESSAGE = 36       # bytes of a message: 288 bits, 2n
CHAINS, CHAIN_LENGTH, TARGET_SUM = 36, 16, 340
# the fewest chains that encode a hash value: 36 chains of 16 positions (4-bit digits) are 144 bits, the first 144
# of the 256 bits of the encoding hash
assert CHAIN_LENGTH ** (CHAINS - 1) < 2 ** (8 * N) <= CHAIN_LENGTH**CHAINS

ADRS = 22   # FIPS 205's compressed address (ADRSc): layer 1, tree 8, type 1, key pair 4, two words of 4
RATE = 136  # bytes Keccak-256 (and SHAKE256) absorbs per Keccak-f permutation

# The two modes: the height of the subtree of the top layer each keeps (log2 of its leaves), its Keccak-f
# permutations per second and its cache of tree nodes, in KiB. The standard users' rate is a hardware wallet's, measured
# (github.com/TomWambsgans/hardware-wallet-benchmark); the automated users run on a CPU, all cores, with a cache of 1 MiB
# (the whole top layer, 2^(TOP + 1) - 1 nodes of 18 bytes, would be 144 MiB).
DEVICES = [
    dict(name="Standard users", short="standard users", kept=9, rate=5_800, cache_kib=16),
    dict(name="Automated users", short="automated users", kept=TOP, rate=2**29, cache_kib=1024),
]
# The devices of the first profile (the page has a toggle): Keccak-f permutations per second and node cache (KiB),
# 16 KiB for all of them, so they do the same work.
# The two hardware wallets are measured (github.com/TomWambsgans/hardware-wallet-benchmark, Keccak-256); the phone
# and the laptop are assumptions: 1M per second on a phone, 10M per second on a laptop.
WALLET_DEVICES = [
    dict(name="Ledger Nano S+", rate=5_800, cache_kib=16, measured=True),
    dict(name="Trezor Safe 3", rate=14_400, cache_kib=16, measured=True),
    dict(name="Phone", rate=1_000_000, cache_kib=16, measured=False),
    dict(name="Laptop", rate=10_000_000, cache_kib=16, measured=False),
]


def reach(b):
    """The height reachable by a key that keeps 2^b leaves of the top layer: it signs with 2^reach(b) of the
    2^HEIGHT FORS instances (every lower tree is rebuilt in full)."""
    return b + sum(LOWER)


# The signature limits proved in Lean at 143 bits, by reachable height (formal/leanSphincs: the theorems standardUsers and
# automatedUsers, in the random permutation model); scripts/check.py compares them with the Lean statements.
LIMITS = {21: 715_800, 34: 1_480_000_000}


# ---------------------------------------------------------------- hash calls


def cost(length):
    """Keccak-f permutations of a hash of `length` bytes."""
    return length // RATE + 1


def call(payload):
    """Keccak-f permutations of a tweakable hash call: P (n bytes) || ADRS || payload."""
    return cost(N + ADRS + payload)


def n_sum(v, q, s):
    """Number of v-tuples in [0, q - 1] with sum s."""
    poly = [1]
    for _ in range(v):
        new = [0] * (len(poly) + q - 1)
        for i, c in enumerate(poly):
            for d in range(q):
                new[i + d] += c
        poly = new
    return poly[s] if 0 <= s < len(poly) else 0


ALPHA = n_sum(CHAINS, CHAIN_LENGTH, TARGET_SUM) / CHAIN_LENGTH**CHAINS  # a counter gives the target sum
TRIES = 1 / ALPHA  # expected counters per WOTS+C signature

STEP, NODE = call(N), call(2 * N)  # a chain step or FORS leaf; a node
# One derivation: SHAKE256(P || ADRS || SK.seed), which absorbs 72 bytes in one permutation and gives its output in
# blocks of 136 bytes, one more permutation for each block after the first.
SEED = 32   # bytes of SK.seed
DERIVE = cost(N + ADRS + SEED)
assert DERIVE == 1


def derive(count):
    """Permutations of one SHAKE256 call that gives `count` secrets of n bytes."""
    return DERIVE + -(-count * N // RATE) - 1


WOTS_DERIVE = derive(CHAINS)                         # the chain starts of a one-time key: one call
FORS_TREE_DERIVE = derive(2**FORS_HEIGHT)            # the leaf secrets of one FORS tree: one call
WOTS_PK = call(CHAINS * N)                           # the one-time public key, from its chain ends
FRAME = 2 + 40          # 0x00, the length of the context, the context (40 bytes): FIPS 205's framing of the message
RND = cost(32 + N + FRAME + MESSAGE)  # PRF_msg over SK.prf || P || M' (128 bytes): the randomizer
DIGEST = cost(3 * N + FRAME + MESSAGE)  # the digest, R || P || root || M' (132 bytes)
KEYS = DERIVE            # P and SK.prf from SK.seed: one SHAKE256(tag || 0^6 || b || ADRS(type 9) || S), 50 bytes read; the kept subtree is the first 2^b top leaves
ENCODING = call(N + 4)   # the WOTS+C encoding of what a one-time key signs, per counter
ROOTS = call(FORS_TREES * N)  # T_k: the k FORS roots into the FORS key

LEAF = WOTS_DERIVE + CHAINS * (CHAIN_LENGTH - 1) * STEP + WOTS_PK  # one leaf of a tree: a WOTS+C key
FORS_SIGN = FORS_TREES * (FORS_TREE_DERIVE + 2**FORS_HEIGHT * STEP + (2**FORS_HEIGHT - 1) * NODE) + ROOTS
FORS_VERIFY = FORS_TREES * (STEP + FORS_HEIGHT * NODE) + ROOTS
WOTS_SIGN = ENCODING * TRIES + WOTS_DERIVE + TARGET_SUM * STEP   # one layer's one-time signature
WOTS_VERIFY_STEPS = (CHAIN_LENGTH - 1) * CHAINS - TARGET_SUM  # chain steps left to the verifier, per layer
# A lower tree, rebuilt at every signature: its leaves and every node up to its root, which the layer above signs.
LOWER_TREES = sum(2**hl * LEAF + (2**hl - 1) * NODE for hl in LOWER)

# The digest, FIPS 205's fields in its order: the k FORS leaves, then the index of the bottom tree (h - 6 bits) and of
# its leaf (6 bits), in whole bytes each, in the 32 bytes of its one call.
INDEX_BYTES = -(-(HEIGHT - LAYERS[-1]) // 8) + -(-LAYERS[-1] // 8)
DIGEST_BYTES = INDEX_BYTES + -(-(FORS_TREES * FORS_HEIGHT) // 8)
DIGEST_CALLS = 1
assert DIGEST_BYTES <= 32  # one call: a grinding attempt is one permutation

# A signature: R, k FORS openings (a secret and a path of a nodes), and per layer a 4-byte counter, v chain values
# and the path in its tree.
SIZE = N + FORS_TREES * (1 + FORS_HEIGHT) * N + len(LAYERS) * (4 + CHAINS * N) + HEIGHT * N

VERIFY = (DIGEST_CALLS * DIGEST + FORS_VERIFY + len(LAYERS) * (ENCODING + WOTS_VERIFY_STEPS * STEP + WOTS_PK)
          + HEIGHT * NODE)
VERIFY_CALLS = DIGEST_CALLS + FORS_TREES * (FORS_HEIGHT + 1) + 1 + len(LAYERS) * (2 + WOTS_VERIFY_STEPS) + HEIGHT


def keygen(b):
    """Permutations of the key generation of a key that keeps 2^b leaves of the top layer: P and SK.prf, its
    leaves, the nodes above them, and a surrogate and a node per level above the kept subtree."""
    return KEYS + 2**b * LEAF + (2**b - 1) * NODE + (derive(TOP - b) if b < TOP else 0) + (TOP - b) * NODE


def keygen_calls(b):
    """Hash calls of the same key generation: one derivation of P and SK.prf from SK.seed, per leaf one derivation
    of its chain starts, a call per chain step and the one-time public key, a call per node, a surrogate and a node per
    level above the kept subtree."""
    leaf = 1 + CHAINS * (CHAIN_LENGTH - 1) + 1
    return 1 + 2**b * leaf + (2**b - 1) + (1 if b < TOP else 0) + (TOP - b)


def tree_cost(height, cache_nodes):
    """Per-signature work for the path in a tree of 2^height leaves with a cache of that many nodes: the best of
    keeping one level c (rebuild the 2^c leaves below the cached node, hash the cached level up) or keeping every
    level >= c. The subtree below the cached node is rebuilt up to its two top nodes: its root is the cached
    node. (The surrogates above a kept subtree are not counted: TOP - b of them, one permutation each.)"""
    if 2 ** (height + 1) - 1 <= cache_nodes:
        return 0
    best = 2**height * LEAF + (2**height - 2) * NODE
    for c in range(1, height + 1):
        below = 2**c * LEAF + (2**c - 2) * NODE
        if 2 ** (height - c + 1) - 1 <= cache_nodes:
            best = min(best, below)
        if 2 ** (height - c) <= cache_nodes:
            best = min(best, below + max(0, 2 ** (height - c) - 2) * NODE)   # up to the root's two children
    return best


def grind(b):
    """Expected permutations of grinding the randomizer into the kept subtree of the top layer."""
    return 2 ** (TOP - b) * DIGEST


def sign(b, cache_bytes):
    """Expected permutations of one signature of a key that keeps 2^b leaves of the top layer, with a cache of
    tree nodes: the randomizer, the grinding (a grinding attempt is call 0 of the digest: the landing one needs
    only the other calls, none here), the FORS instance, the two lower trees rebuilt, a WOTS+C signature per layer
    and the path in the kept subtree."""
    return (RND + grind(b) + (DIGEST_CALLS - 1) * DIGEST + FORS_SIGN + LOWER_TREES + len(LAYERS) * WOTS_SIGN
            + tree_cost(b, cache_bytes // N))


# ---------------------------------------------------------------- the EVM

# After Glamsterdam a transaction that sends no ETH has a base of 15,000 gas (EIP-2780) and pays at least 64 gas
# per calldata byte (the floor of EIP-7976), else 16 gas per non-zero byte, 4 per zero byte, and its execution.
GAS_BASE, GAS_FLOOR_BYTE, GAS_BYTE, GAS_ZERO_BYTE = 15_000, 64, 16, 4
# The execution of one verification is measured: evm/gas.json, the gas of a call to the verifier of this
# parameter set (evm/src/LeanSphincs.sol, inline assembly, generated and tested by evm/gen.py, run with Foundry).
# verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig): selector, P, root, the 36-byte message in two
# words (m1 left-aligned), offset, length
CALLDATA_HEAD = 4 + 32 + 32 + 32 + 32 + 32 + 32


def evm_gas():
    """What a signature costs on the EVM. `calldata`: the bytes of the ABI-encoded call verify(P, root, m0, m1, sig),
    P, the root and the message's last 4 bytes (m1) each left-aligned in a word, 196 before the signature, which is padded to 32 bytes; `floor`: the
    least a transaction carrying it pays (base included); `execution`: of one verification, called from a contract with
    the account warm (measured: evm/gas.json, the largest of its vectors and of `sample` more signatures); `above`:
    the most the signature adds to a transaction over the floor (its calldata and its verification, no base). Its
    calldata is priced at its most: only the bytes that are zero in every call count as zero, the 61 of the offset
    and the length, the 14 after P and after the root, the 28 after the message and the padding."""
    measured = json.load(open(os.path.join(HERE, "..", "evm", "gas.json")))
    calldata = CALLDATA_HEAD + -(-SIZE // 32) * 32
    assert (measured["n"], measured["layers"], measured["fors"], measured["wots"]) == (
        N, list(LAYERS), [FORS_TREES, FORS_HEIGHT], [CHAINS, CHAIN_LENGTH, TARGET_SUM]), "evm/gas.json is of another parameter set"
    assert (measured["signature_bytes"], measured["calldata_bytes"], measured["hash_calls"]) == (SIZE, calldata, VERIFY_CALLS)
    zeros = 61 + 2 * (32 - N) + (64 - MESSAGE) + (calldata - CALLDATA_HEAD - SIZE)
    execution, sample = measured["execution_gas"], measured["execution_gas_sample"]
    assert execution == max(measured["execution_gas_of_each_vector"] + [sample["largest"]])
    floor = GAS_BASE + GAS_FLOOR_BYTE * calldata
    above = GAS_BYTE * (calldata - zeros) + GAS_ZERO_BYTE * zeros + execution
    return dict(calldata=calldata, floor=floor, execution=execution, sample=sample["signatures"], above=above,
                base=GAS_BASE, floor_byte=GAS_FLOOR_BYTE, byte=GAS_BYTE, zero_byte=GAS_ZERO_BYTE)


# ---------------------------------------------------------------- lifetimes


def lifetime(b):
    """The limit proved in Lean at 143 bits for a key that keeps 2^b leaves of the top layer (LIMITS)."""
    return LIMITS[reach(b)]


# ---------------------------------------------------------------- aggregation

PROVER_RATE = 500_000  # Keccak-f permutations per second a STARK prover proves: signature aggregation

# ---------------------------------------------------------------- output


def site_data():
    """Every figure of the site."""
    keys = []
    for d in DEVICES:
        b = d["kept"]
        keys.append(dict(device=d["name"], short=d["short"], kept=b, rate=d["rate"],
                         cache_kib=d["cache_kib"], keygen=math.ceil(keygen(b)), sign=math.ceil(sign(b, d["cache_kib"] * 1024)),
                         grind=grind(b), lifetime=lifetime(b)))
    # the first profile on each of its devices: the same key generation, the signing with the device's cache
    keys[0]["devices"] = [dict(name=w["name"], rate=w["rate"], cache_kib=w["cache_kib"], measured=w["measured"],
                               sign=math.ceil(sign(DEVICES[0]["kept"], w["cache_kib"] * 1024))) for w in WALLET_DEVICES]
    return dict(
        params=dict(n=N, bits=BITS, h=HEIGHT, layers=list(LAYERS), k=FORS_TREES, a=FORS_HEIGHT,
                    v=CHAINS, w=CHAIN_LENGTH, t=TARGET_SUM, tries=math.ceil(TRIES), message=MESSAGE),
        size=SIZE, verify=VERIFY, verify_calls=VERIFY_CALLS, gas=evm_gas(),
        keys=keys,
        prover_rate=PROVER_RATE,
    )


def fmt(x):
    for dv, u in ((10**9, "B"), (10**6, "M"), (10**3, "K")):
        if x >= dv:
            return f"{x / dv:.3g}{u}"
    return f"{x:.3g}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--json", action="store_true", help="every figure of the site, as JSON (site/data.json)")
    if ap.parse_args().json:
        print(json.dumps(site_data(), indent=1))
        return
    d = site_data()
    g = d["gas"]
    print(f"leanSphincs: {BITS} bits, hash values of {N} bytes; layers {' + '.join(map(str, LAYERS))} = {HEIGHT}, "
          f"FORS {FORS_TREES}x{FORS_HEIGHT}, WOTS+C {CHAINS} chains of length {CHAIN_LENGTH}, T = {TARGET_SUM} "
          f"({TRIES:,.0f} counters expected)")
    print(f"signature {SIZE:,} bytes; verification {VERIFY} Keccak-f permutations in {VERIFY_CALLS} hash calls")
    print(f"EVM: calldata {g['calldata']:,} bytes, floor {g['floor']:,} gas; above the floor {g['above']:,} "
          f"({g['execution']:,} of execution, measured)")
    for k in d["keys"]:
        print(f"{k['device']}, 2^{k['kept']} top leaves, reach {reach(k['kept'])}: {k['lifetime']:,} signatures at {BITS} bits (proved in Lean); key generation {k['keygen']:,} permutations in {keygen_calls(k['kept']):,} hash calls "
              f"({k['keygen'] / k['rate']:.4g} s), "
              f"signing {fmt(k['sign'])} ({k['sign'] / k['rate']:.4g} s, {k['cache_kib']} KiB cache; grinding {k['grind']:,}, "
              f"lower trees {LOWER_TREES:,})")

if __name__ == "__main__":
    main()
