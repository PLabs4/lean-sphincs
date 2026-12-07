#!/usr/bin/env python3
"""The EVM verifier of leanSphincs, with test vectors, and its measured gas.

This writes src/LeanSphincs.sol, a verifier in inline assembly with the parameters of scripts/scheme.py as
literals, and test/LeanSphincs.t.sol, a Foundry test that checks a valid signature, logs the gas of one
verification, and checks that tampered signatures are rejected (a bit of every byte, every bit of the key, the
message and the counters, other lengths, signatures whose bottom one-time key signs at a sum one below and one
above the target, and signatures made for a root that differs in one bit, a bit in each of its bytes). A
rejection is the value false, not a revert. The signatures come from the reference signer below (Python, slow),
which keeps a subtree of 2^9 leaves of the top layer, as a hardware wallet does, and rebuilds the lower trees at every
signature: a verifier does not depend on the subtree a key keeps. The accepted signatures are of two keys; each
lands in the first 2^9 leaves of the top layer, so the high bits of their indices are zero. The test
also checks the verifier's sum of the digits of a WOTS+C code against a plain sum, on edge patterns.

The scheme: Th = Keccak-256(P || ADRS || payload) truncated to n bytes (18 here), FIPS 205's 32-byte address; the
message m is 36 bytes (288 bits); the digest is one call, FIPS 205's H_msg layout R || P || root || M' with M' = 0x00 || 11 || "leanSPHINCS" || m
(3n + 49 bytes, the framing of the randomizer), read as FIPS 205 does (the k FORS leaves, then the bottom tree, then its leaf, in whole
bytes each); WOTS+C with v chains of 2^w positions, the fewest that encode 8n bits, and a
target sum T, one one-time key per layer. Every hash value, node, secret, the randomizer R and P are n bytes, the
digits of a WOTS+C code are the first v w bits of the 32 bytes of its encoding hash (Keccak-256 before any
truncation: 144 bits for 36 chains of 16), most significant digit first, and the digest gives 32 bytes. The
public key P || root is 2n bytes: at n = 16 one word, `verify(bytes32 pk, bytes32 m0, bytes32 m1, bytes sig)`, P
in its high 16 bytes and the root in its low 16; at n > 16 two words, `verify(bytes32 P, bytes32 root, bytes32 m0,
bytes32 m1, bytes sig)`, P and the root left-aligned, whose 32 - n low bytes must be zero (the verifier returns
false otherwise, so a key has one encoding). The message is two words: m0 its bytes 0 to 31, m1 its bytes 32 to 35
left-aligned, whose 28 low bytes must be zero likewise. The signer derives its secrets with SHAKE256, 136 // n per
call (`prf`: seven of 18 bytes, 126 bytes read, one Keccak-f permutation): a verifier never derives one. The randomizer is that of the specification
(formal/leanSphincs/Scheme/Definitions.lean: deriveRandomizer, walkStep): see `Scheme.sign`.

The generator and its reference signer are written for any hash size of 16, 18, 20 or 24 bytes, chains of length
4, 8, 16 or 32 and any number of layers of trees; this repository uses one parameter set (`configs`).

    python3 evm/gen.py                 writes src/ and test/ (needs pycryptodome)
    python3 evm/gen.py --measure       runs `forge test` and writes gas.json, which scripts/scheme.py reads

The gas of the verifier is that of a call to it from a contract, the account warm (a cold account adds 2,500):
nearly the same for every signature (the target sum fixes the number of chain steps), so `--measure` also runs it
on GAS_SAMPLE signatures and keeps the largest, with the least and the mean (gas.json).
"""

import json
import os
import re
import subprocess
import sys

from Crypto.Hash import SHAKE256, keccak

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "scripts"))
import scheme
from scheme import n_sum

WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF, WOTS_ENC, SURROGATE, KEYGEN = 0, 1, 2, 3, 4, 5, 6, 7, 11, 12


def H(data):
    return keccak.new(digest_bits=256, data=data).digest()


FRAME = b"\x00\x0b" + b"leanSPHINCS"   # SLH-DSA's pure framing of m under the tag: M' = 0x00 || 11 || tag || m


def adrs(layer, tree, typ, keypair=0, word2=0, word3=0):
    return (layer.to_bytes(4, "big") + tree.to_bytes(12, "big") + typ.to_bytes(4, "big")
            + keypair.to_bytes(4, "big") + word2.to_bytes(4, "big") + word3.to_bytes(4, "big"))


def prf(P, address, seed, length):
    """The signer's derivation of secrets: SHAKE256(P || ADRS || SK.seed), `length` bytes, at most the 136 of one
    Keccak-f permutation."""
    assert length <= 136
    return SHAKE256.new(P + address + seed).read(length)


def th(P, address, payload):
    """The tweakable hash, truncated to n bytes: the length of P."""
    return H(P + address + payload)[:len(P)]


class Scheme:
    """layers: the layer heights, bottom first; kept: the height of the top layer's kept subtree; n: the bytes
    of a hash value."""

    def __init__(self, name, layers, w, T, k, a, kept=None, note="", n=16):
        assert w in (2, 3, 4, 5) and n in (16, 18, 20, 24)
        self.name, self.layers, self.w, self.T, self.k, self.a, self.note = name, layers, w, T, k, a, note
        self.n = n
        self.per = 136 // n                     # secrets per derivation: what one permutation of SHAKE256 gives
        self.d, self.c, self.v = len(layers), 1 << w, -(-8 * n // w)   # the fewest chains that encode 8n bits
        self.h, self.h0, self.top = sum(layers), layers[0], layers[-1]
        self.kept = self.top if kept is None else kept
        assert self.kept in [d["kept"] for d in scheme.DEVICES]    # the two pruning profiles
        self.tb, self.lb, self.mb = -(-(self.h - self.h0) // 8), -(-self.h0 // 8), -(-k * a // 8)
        self.calls = 1                          # the digest is one call: its fields fit in 32 bytes
        assert self.mb + self.tb + self.lb <= 32
        self.sig_size = n + k * (a + 1) * n + sum(4 + n * self.v + n * hl for hl in layers)

    def below(self, layer):
        return sum(self.layers[:layer])

    # WOTS+C
    def wots_secrets(self, layer, tree, leaf):
        """The chain starts of a one-time key, `self.per` of them per derivation: the call of a group has the
        address of its first chain."""
        n, per, out = self.n, self.per, []
        for g in range(0, self.v, per):
            o = prf(self.P, adrs(layer, tree, WOTS_PRF, leaf, g), self.seed, per * n)
            out += [o[n * i:n * (i + 1)] for i in range(per)]
        return out[:self.v]

    def chain(self, layer, tree, leaf, i, start, steps, value):
        prefix = self.P + adrs(layer, tree, WOTS_HASH, leaf, i)[:-4]
        for j in range(start, start + steps):
            value = H(prefix + j.to_bytes(4, "big") + value)[:self.n]
        return value

    def wots_leaf(self, layer, tree, leaf):
        secrets = self.wots_secrets(layer, tree, leaf)
        ends = b"".join(self.chain(layer, tree, leaf, i, 0, self.c - 1, secrets[i]) for i in range(self.v))
        return th(self.P, adrs(layer, tree, WOTS_PK, leaf), ends)

    def digits(self, h32):
        bits = int.from_bytes(h32, "big")
        return [(bits >> (256 - self.w * (i + 1))) & (self.c - 1) for i in range(self.v)]

    def codeword(self, h32):
        x = self.digits(h32)
        return x if sum(x) == self.T else None

    def wots_sign(self, layer, tree, leaf, message, total=None):
        """`total`: the sum of the digits signed, the target sum unless a test asks for a signature to reject."""
        counter, prefix = 0, self.P + adrs(layer, tree, WOTS_ENC, leaf) + message
        while sum(x := self.digits(H(prefix + counter.to_bytes(4, "big")))) != (self.T if total is None else total):
            counter += 1
        secrets = self.wots_secrets(layer, tree, leaf)
        return counter.to_bytes(4, "big") + b"".join(
            self.chain(layer, tree, leaf, i, 0, x[i], secrets[i]) for i in range(self.v))

    def levels(self, layer, tree, leaves, first=0):
        out = [leaves]
        for level in range(1, len(leaves).bit_length()):
            below, f = out[-1], first >> level
            out.append([th(self.P, adrs(layer, tree, TREE, 0, level, f + j), below[2 * j] + below[2 * j + 1])
                        for j in range(len(below) // 2)])
        return out

    # FORS
    def fors(self, tree, keypair, leaves):
        a, roots, opening = self.a, [], b""
        for c, s in enumerate(leaves):
            secrets = []                        # `self.per` leaf secrets per derivation, tree by tree: the call
            for g in range(0, 1 << a, self.per):    # of a group has the address of its first leaf
                o = prf(self.P, adrs(0, tree, FORS_PRF, keypair, 0, (c << a) + g), self.seed, self.per * self.n)
                secrets += [o[self.n * i:self.n * (i + 1)] for i in range(self.per)]
            secrets = secrets[:1 << a]
            lv = [[th(self.P, adrs(0, tree, FORS_TREE, keypair, 0, (c << a) + j), secrets[j]) for j in range(1 << a)]]
            for z in range(1, a + 1):
                below = lv[-1]
                lv.append([th(self.P, adrs(0, tree, FORS_TREE, keypair, z, (c << (a - z)) + j),
                              below[2 * j] + below[2 * j + 1]) for j in range(len(below) // 2)])
            roots.append(lv[a][0])
            opening += secrets[s] + b"".join(lv[z][(s >> z) ^ 1] for z in range(a))
        return th(self.P, adrs(0, tree, FORS_ROOTS, keypair), b"".join(roots)), opening

    # the digest: FIPS 205's H_msg layout, R || P || root || M' with M' = 0x00 || 11 || "leanSPHINCS" || m, 3n + 49 bytes
    def digest(self, P, root, m, R):
        assert len(m) == scheme.MESSAGE
        return H(R + P + root + FRAME + m)

    def fields(self, D):
        # FIPS 205's order: the k FORS indices (a bits each, in whole bytes), the tree index, the leaf index
        tb, lb, mb = self.tb, self.lb, self.mb
        tree = int.from_bytes(D[mb:mb + tb], "big") & ((1 << (self.h - self.h0)) - 1) if tb else 0
        leaf = int.from_bytes(D[mb + tb:mb + tb + lb], "big") & ((1 << self.h0) - 1)
        bits, total = int.from_bytes(D, "big"), 8 * len(D)
        leaves = [(bits >> (total - self.a * (c + 1))) & ((1 << self.a) - 1) for c in range(self.k)]
        return (tree << self.h0) | leaf, leaves

    # Gen, Sign, Ver
    def keygen(self, seed):
        # P and SK.prf: SHAKE256(T || ADRS(type 12) || S), 50 bytes read; T, in P's slot, is the tag, zero bytes and
        # in its last byte the kept height b (9 or 22): a seed has one key per profile, with nothing in common
        keys = prf(b"leanSPHINCS".ljust(self.n - 1, b"\0") + bytes([self.kept]), adrs(0, 0, KEYGEN), seed, self.n + 32)
        self.seed, self.P, self.prf = seed, keys[:self.n], keys[self.n:]
        t, b, top = self.top, self.kept, self.d - 1
        # the kept subtree: the first 2^b leaves of the top layer, 0 ... 2^b - 1
        self.start = 0
        self.top_levels = self.levels(top, 0, [self.wots_leaf(top, 0, self.start + j) for j in range(1 << b)], self.start)
        node, self.surrogates = self.top_levels[b][0], []
        for level in range(b, t):
            surrogate = th(self.P, adrs(0, 0, SURROGATE, 0, level), seed)
            self.surrogates.append(surrogate)
            j = self.start >> level
            left, right = (node, surrogate) if j & 1 == 0 else (surrogate, node)
            node = th(self.P, adrs(top, 0, TREE, 0, level + 1, j >> 1), left + right)
        self.root = node
        return self.P + self.root

    def sign(self, m, off_sum=0, root=None):
        """For the tests, signatures to reject. `off_sum`: the bottom layer is signed at the sum T + off_sum (-1: one
        below the target; 1: one above, the direction of a forgery), which only the sum check rejects. `root`: the digest takes this root, so the signature is one of the key (P, root),
        which only the comparison with the root rejects."""
        # the randomizer: one PRF_msg call, SK.prf || P || M' with M' = 0x00 || 11 || "leanSPHINCS" || m, 49 bytes
        # (FIPS 205's pure framing, the tag as context), n + 81 bytes in all; its first n bytes are the base R0, its other 32 - n bytes the step,
        # with its lowest bit set; the walk R0, R0 + step, ... (little-endian, mod 2^8n) until the index lands in
        # the kept subtree (formal/leanSphincs/Scheme/Definitions.lean: deriveRandomizer, walkStep, signDigestLoop)
        out = H(self.prf + self.P + FRAME + m)
        n, below_top = self.n, self.below(self.d - 1)
        R0, step = int.from_bytes(out[:n], "little"), int.from_bytes(out[n:32], "little") | 1
        i = 0
        while True:
            R = ((R0 + i * step) % (1 << (8 * n))).to_bytes(n, "little")
            idx, leaves = self.fields(self.digest(self.P, root or self.root, m, R))
            if (idx >> below_top) >> self.kept == self.start >> self.kept:
                break
            i += 1
        self.last_index = idx                   # for the tests: the index the signature lands on
        message, opening = self.fors(idx >> self.h0, idx & ((1 << self.h0) - 1), leaves)
        sig = R + opening
        for layer, height in enumerate(self.layers):
            e = idx >> self.below(layer)
            tree, leaf = e >> height, e & ((1 << height) - 1)
            sig += self.wots_sign(layer, tree, leaf, message, self.T + off_sum if off_sum and layer == 0 else None)
            if layer == self.d - 1:
                local = leaf - self.start
                path = [self.top_levels[z][(local >> z) ^ 1] if z < self.kept else self.surrogates[z - self.kept]
                        for z in range(height)]
                message = self.root
            else:
                lv = self.levels(layer, tree, [self.wots_leaf(layer, tree, j) for j in range(1 << height)])
                path, message = [lv[z][(leaf >> z) ^ 1] for z in range(height)], lv[height][0]
            sig += b"".join(path)
        assert len(sig) == self.sig_size
        return sig

    def verify(self, pk, m, sig):
        """The reference verifier; also returns the number of hash calls. `pk` is P || root, 2n bytes."""
        n = self.n
        if len(sig) != self.sig_size or len(pk) != 2 * n:
            return False, 0
        P, root, at, calls = pk[:n], pk[n:], n, self.calls
        idx, leaves = self.fields(self.digest(P, root, m, sig[:n]))
        tree, keypair, roots = idx >> self.h0, idx & ((1 << self.h0) - 1), []
        for c, s in enumerate(leaves):
            node = th(P, adrs(0, tree, FORS_TREE, keypair, 0, (c << self.a) + s), sig[at:at + n])
            for z in range(1, self.a + 1):
                sibling = sig[at + n * z:at + n * z + n]
                left, right = (node, sibling) if (s >> (z - 1)) & 1 == 0 else (sibling, node)
                node = th(P, adrs(0, tree, FORS_TREE, keypair, z, (c << (self.a - z)) + (s >> z)), left + right)
            roots.append(node)
            at += n * (self.a + 1)
            calls += self.a + 1
        message = th(P, adrs(0, tree, FORS_ROOTS, keypair), b"".join(roots))
        calls += 1
        for layer, height in enumerate(self.layers):
            e = idx >> self.below(layer)
            tree, leaf = e >> height, e & ((1 << height) - 1)
            x = self.codeword(H(P + adrs(layer, tree, WOTS_ENC, leaf) + message + sig[at:at + 4]))
            self.last_codeword = x              # for the tests: the digits this signature was checked at
            if x is None:
                return False, calls
            at += 4
            ends = b""
            for i in range(self.v):
                value, prefix = sig[at:at + n], P + adrs(layer, tree, WOTS_HASH, leaf, i)[:-4]
                for j in range(x[i], self.c - 1):
                    value = H(prefix + j.to_bytes(4, "big") + value)[:n]
                ends += value
                at += n
            node = th(P, adrs(layer, tree, WOTS_PK, leaf), ends)
            calls += 2 + self.v * (self.c - 1) - self.T
            for level in range(height):
                sibling = sig[at:at + n]
                left, right = (node, sibling) if (leaf >> level) & 1 == 0 else (sibling, node)
                node = th(P, adrs(layer, tree, TREE, 0, level + 1, leaf >> (level + 1)), left + right)
                at += n
            calls += height
            message = node
        return message == root, calls


def defined(n, v, q, t, layers, k, a):
    """What the definition of the scheme gives for a configuration (`layers` top first), whatever the code
    below does: (the bytes of a signature, the hash calls of a verification).

    A signature is R, k FORS openings (a secret and a path of a nodes), and per layer a 4-byte counter, v chain
    values and a path. A verification hashes the digest (one call, 32 bytes: the index of the bottom tree and of
    its leaf, each in whole bytes, then k leaves of a bits), k FORS leaves and their paths, the FORS key, and
    per layer the encoding, the chain steps left after the target sum, the one-time key and the path."""
    h, d = sum(layers), len(layers)
    size = n + k * (1 + a) * n + sum(4 + v * n + hl * n for hl in layers)
    digest_bytes = -(-(h - layers[-1]) // 8) + -(-layers[-1] // 8) + -(-(k * a) // 8)
    assert digest_bytes <= 32
    calls = 1 + k * (1 + a) + 1 + d * (1 + (q - 1) * v - t + 1) + h
    return size, calls


def configs():
    """The Scheme of scripts/scheme.py's parameter set, its size and hash calls counted again here (`defined`).
    The reference signer keeps the hardware wallet's subtree of the top layer (height 9)."""
    n, v, q, t = scheme.N, scheme.CHAINS, scheme.CHAIN_LENGTH, scheme.TARGET_SUM
    layers, k, a = list(scheme.LAYERS), scheme.FORS_TREES, scheme.FORS_HEIGHT     # top first
    w = q.bit_length() - 1
    assert q in (4, 8, 16, 32) and (v - 1) * w < 8 * n <= v * w   # the fewest chains that encode a hash value
    note = ("%d bits (hash values of %d bytes), layers of heights %s (top first), FORS %dx%d; WOTS+C %d chains of "
            "length %d, target sum %d" % (scheme.BITS, n, " + ".join(map(str, layers)), k, a, v, q, t))
    s = Scheme("LeanSphincs", layers[::-1], w, t, k, a, kept=scheme.DEVICES[0]["kept"], note=note, n=n)
    assert (s.v, s.c, s.per) == (v, q, scheme.PER_DERIVATION) and s.calls == scheme.DIGEST_CALLS
    s.expected_calls = scheme.VERIFY_CALLS
    assert (s.sig_size, s.expected_calls) == (scheme.SIZE, scheme.VERIFY_CALLS) == defined(n, v, q, t, layers, k, a)
    return [s]


CONFIGS = configs()


def ones(lane, count):
    """`count` ones, one at the bottom of each lane of `lane` bits."""
    return sum(1 << (lane * i) for i in range(count))


def digit_sum5(v):
    """The sum of v digits of 5 bits, the first 5v bits of the word `digits`, in lanes: (the Yul statements that
    set `d`, the Yul expression of the sum) and the same computation in Python, over 256-bit words.

    No lane carries, for any word. The 5v bits are shifted down; one fold adds the two digits of each lane of 10
    bits (the digits 2i and 2i + 1), at most 2 x 31 = 62 < 2^10. The product by the sum of 2^(10 j), j < v / 2,
    holds in its lane m the sum of lanes 0 to m: at most v x 31 = 992 < 2^10 at 32 digits, so no partial sum
    reaches the lane above, and its top lane (bits 5v - 10 to 5v - 1) is the sum of all the digits; the product is
    taken mod 2^256, which drops only bits above that lane."""
    assert v % 2 == 0 and v * 31 < 1 << 10 and 5 * v <= 256
    lanes = v // 2
    mask, one, top = ones(10, lanes) * 31, ones(10, lanes), 10 * (lanes - 1)
    yul = ("let d := shr(%d, digits)\nd := add(and(d, %#x), and(shr(5, d), %#x))" % (256 - 5 * v, mask, mask),
           "and(shr(%d, mul(d, %#x)), 0x3ff)" % (top, one))

    def py(digits):
        word = (1 << 256) - 1
        d = digits >> (256 - 5 * v)
        d = ((d & mask) + ((d >> 5) & mask)) & word
        return (((d * one) & word) >> top) & 0x3ff
    return yul, py


def digit_sum4(v):
    """The sum of v digits of 4 bits, the first 4v bits of the word `digits`, in lanes: (the Yul statements that
    set `d`, the Yul expression of the sum) and the same computation in Python, over 256-bit words.

    No lane carries, for any word. The 4v bits are shifted down; a first fold adds the two digits of each lane of 8
    bits (the digits 2i and 2i + 1), at most 2 x 15 = 30 < 2^8; a second adds the two 8-bit lanes of each lane of
    16 bits (four digits), at most 60 < 2^16. The product by the sum of 2^(16 j), j < v / 4, holds in its lane m
    the sum of lanes 0 to m: at most v x 15 = 600 < 2^16 at 40 digits, so no partial sum reaches the lane above,
    and its top lane (bits 4v - 16 to 4v - 1) is the sum of all the digits; the product is taken mod 2^256, which
    drops only bits above that lane."""
    assert v % 4 == 0 and v * 15 < 1 << 16 and 4 * v <= 256
    l8, l16 = v // 2, v // 4
    m8, m16, one, top = ones(8, l8) * 15, ones(16, l16) * 255, ones(16, l16), 16 * (l16 - 1)
    yul = ("let d := shr(%d, digits)\nd := add(and(d, %#x), and(shr(4, d), %#x))\nd := add(and(d, %#x), and(shr(8, d), %#x))"
           % (256 - 4 * v, m8, m8, m16, m16), "and(shr(%d, mul(d, %#x)), 0xffff)" % (top, one))

    def py(digits):
        word = (1 << 256) - 1
        d = digits >> (256 - 4 * v)
        d = ((d & m8) + ((d >> 4) & m8)) & word
        d = ((d & m16) + ((d >> 8) & m16)) & word
        return (((d * one) & word) >> top) & 0xffff
    return yul, py


def digit_sum(v, w):
    return digit_sum4(v) if w == 4 else digit_sum5(v)


def digit_patterns(v, w):
    """Words to check a sum of the digits on: for each lane of two digits, its 2^(2w) values, the other digits all
    0, all 2^w - 1, alternately 2^w - 1 and 0, or those of a hash, the 256 - vw bits past the code all 0 or all 1;
    and words of hashes."""
    top, bits = (1 << w) - 1, v * w
    code = ((1 << bits) - 1) << (256 - bits)
    bases = [0, code, sum(top << (256 - w * (i + 1)) for i in range(0, v, 2))] + [int.from_bytes(H(bytes([i])), "big") for i in range(2)]
    for base in bases:
        for tail in (0, (1 << (256 - bits)) - 1):
            word = (base & code) | tail
            for lane in range(v // 2):
                at = 256 - 2 * w * (lane + 1)
                cleared = word & ~(((1 << 2 * w) - 1) << at)
                for xy in range(1 << 2 * w):
                    yield cleared | (xy << at)
    for i in range(4096):
        yield int.from_bytes(H(b"digits" + i.to_bytes(4, "big")), "big")


def chain_tree(s, lo, hi, step, pad):
    """The body of the function `chain(d)` for the digits x in [lo, hi), x the top w bits of the word d (the
    code shifted left to the chain's digit): a test `lt(d, K << (256 - w))`, x < K whatever the bits below, splits
    them, the lower part running in the `if` and leaving the function, the upper part after it; the leaf of a
    digit x runs the steps x, ..., c - 2 with constant positions. The splits make the expected number of tests least, the
    digits weighted by their law in a codeword of sum T (the law of one of v digits whose sum is T)."""
    w = [n_sum(s.v - 1, s.c, s.T - x) for x in range(s.c)]
    best = {}

    def cost(a, b):                             # (expected tests times the total weight, the split)
        if b - a == 1:
            return 0, None
        if (a, b) not in best:
            best[a, b] = min((cost(a, k)[0] + cost(k, b)[0] + sum(w[a:b]), k) for k in range(a + 1, b))
        return best[a, b]

    def emit(a, b, pad):
        if b - a == 1:
            return "".join(pad + step(j) + "\n" for j in range(a, s.c - 1))
        k = cost(a, b)[1]
        return "%sif lt(d, %#x) {\n%s%s    leave\n%s}\n%s" % (pad, k << (256 - s.w), emit(a, k, pad + "    "), pad, pad, emit(k, b, pad))
    return emit(lo, hi, pad).rstrip("\n")


def verifier_source(s):
    """The Solidity source of the verifier of a parameter set: inline assembly, loops unrolled.

    Memory, n being the bytes of a hash value: P at 0x00, the 32-byte address after it, the payload after
    that, so a chain step or a FORS leaf hashes 2n + 32 bytes from 0 and a node 3n + 32:

         n    address   payload   keccak256(0, .) of a step   of a node   chain, step (mstore8)
        16     0x10      0x30              0x40                 0x50          0x2b, 0x2f
        18     0x12      0x32              0x44                 0x56          0x2d, 0x31
        20     0x14      0x34              0x48                 0x5c          0x2f, 0x33
        24     0x18      0x38              0x50                 0x68          0x33, 0x37

    A hash value stays a 32-byte word whose first n bytes count: `mstore(payload, h)` puts it where the next
    hash reads it (the 32 - n bytes written after it are either overwritten or past the hashed length), so no
    value is shifted or masked. An address is written whole (one `mstore` after P, which also covers what a
    32-byte write of P left after its n bytes) or by its low bytes (`mstore8`): the chain, the step.

    A node of a path hashes the value and its sibling, the value on the left or on the right by the low bit
    of its index: the value is written first, as a word, and the sibling is then copied from the calldata,
    n bytes exactly, on the other side (on the right it overwrites the tail of the value; on the left the
    tail of the value is past the hashed length). The place of the value is read in a constant,
    `byte(bit, payload | payload + n | 0...)`, and the sibling's is their sum minus it: 6 gas for the place,
    where a multiplication by n and an addition would take 14. At n = 16 the two places differ by a shift of
    the bit, which with the addition takes 12: the constant is used there too (measured: 0.7 to 3.5% less
    execution gas).

    The digest input is R | P | root | 0x00 | 11 | "leanSPHINCS" | m at 0, n, 2n, 3n, 3n + 13: R (the first word
    of the signature), P and the root are words written in that order, each over the tail of the one before (at
    n = 16 P | root is the one word `pk`), then the 13 bytes of the frame (a constant word), m1's first 4 bytes
    as the low bytes of a word ending at 3n + 49, and m0 at 3n + 13 over the zeros between; 3n + 49 bytes are
    hashed, and P is then written back at 0.

    Three regions: the scratch space above, up to 0x80 (the last byte written is at 3n + 48, the end of the digest's input); LEAF, the input
    of a one-time key (P | ADRS | the chain ends); ROOTS, the input of the FORS key (P | ADRS | the roots).
    Chain ends and roots are stored as words at steps of n bytes, each over the tail of the one before; the
    tail of the last is in the gap left before the next region.

    A chain value is read from the calldata as a word to the payload, the chain's byte of the address is set, and
    the steps are run from the chain's digit: with chains of length 16 or 32 by one function `chain` for every
    chain, a tree of comparisons of the digit whose leaves run the steps left with their positions as constants
    (`chain_tree`: about 3.3 tests a chain at 40 x 16, against 4 bit tests and a running position, and one copy of
    the steps instead of one per chain: 104,428 gas before, 96,039 after, and a third of the code).

    The digits of a WOTS+C code are the first v w bits of its encoding hash; their sum is taken in lanes over
    the whole code. With chains of length 4 at n = 24 the 24 byte lanes (at most 12 each) could carry into one
    another in the final multiplication, so they are folded once more, into 12 lanes of 16 bits. With chains of
    length 16 (4-bit digits) they are folded into lanes of 8 bits (two digits), then of 16 (four), whose product
    sums them: see `digit_sum4`; with chains of length 32 (5-bit digits) the 32 digits are folded into 16 lanes of
    10 bits, whose product sums them: see `digit_sum5`. The test checks either against a plain sum.

    At n > 16 the key is the two words P and root, left-aligned, whose 32 - n low bytes must be zero: those of
    the root because the root computed, masked to its n bytes, is compared with the whole word; those of P by
    one `shl` in the result. The 28 low bytes of m1 must be zero too, by one `shl` in the result. (None enters a
    hash: the root's are written over by the frame, P's
    by the root, m1's are not written, and P at 0 is followed by an address.)"""
    A, K, W, V, C1, N = s.a, s.k, s.w, s.v, s.c - 1, s.n
    AD, PL = N, N + 32                          # where the address and the payload start
    STEP, NODE = PL + N, PL + 2 * N             # the bytes hashed by a chain step or a FORS leaf, and by a node
    # The address is assembled by `or` without masks, and the sum is checked in lanes: the fields must fit.
    assert max(s.layers) <= 32 and K << A <= 1 << 32 and V <= 256 and s.T < {2: 1 << 8, 3: 1 << 12, 4: 1 << 16, 5: 1 << 10}[W]
    o = 0                                       # the bit where the FORS leaves start in the digest: FIPS 205's order
    LEAF = 0x80                                 # P | ADRS(WOTS_PK) | the chain ends
    ROOTS = (LEAF + PL + N * V + 0x20 + 31) // 32 * 32             # P | ADRS(FORS_ROOTS) | the roots
    assert 3 * N + 49 <= LEAF                   # the scratch space: a node's value on the right, the digest's input
    fail = "{ mstore(0, 0) return(0, 32) }"

    def step(j):
        return "mstore8(%#x, %s) mstore(%#x, keccak256(0, %#x))" % (AD + 31, j, PL, STEP)

    chain_fn = ""
    if s.c <= 8:                                # nested tests that fall through: the steps from position x
        steps = "if iszero(x) { %s }" % step(0)
        for j in range(1, C1):
            steps = "if lt(x, %d) { %s %s }" % (j + 1, steps, step(j))
        call = "let x := %s\n                    " + steps
    else:                                       # one function for every chain: a tree of tests on x, whose
        # leaf x runs the c - 1 - x steps from x, their positions constants (see chain_tree)
        call = "chain(%s)"                      # the code shifted left to the chain's digit
        chain_fn = f"""
            /// The steps of a chain from position x, the top {W} bits of `d`, to its end, the value at {PL:#x}, the
            /// address at {AD:#x}.
            function chain(d) {{
{chain_tree(s, 0, s.c, step, "                ")}
            }}
"""
    chains = ""
    for i in range(V):
        if s.c <= 8:
            x = "and(shr(%d, digits), %#x)" % (256 - W * (i + 1), C1) if i else "shr(%d, digits)" % (256 - W)
        else:
            x = "shl(%d, digits)" % (W * i) if i else "digits"
        chains += f"""                {{
                    mstore({PL:#x}, calldataload(add(p, {4 + N * i})))
                    mstore8({AD + 27:#x}, {i})
                    {call % x}
                    mstore({LEAF + PL + N * i:#x}, mload({PL:#x}))
                }}
"""

    def level(index, z, offset):
        # `b`: where the value goes, the payload's first or second place; the sibling goes to the other
        return f"""                {{
                    let b := byte(and({index}, 1), {(PL << 8 | PL + N) << 240:#x})
                    {index} := shr(1, {index})
                    mstore(b, h)
                    calldatacopy(sub({2 * PL + N:#x}, b), add(p, {offset}), {N})
                    mstore({AD:#x}, or(or(base, {z << 32:#x}), {index}))
                    h := keccak256(0, {NODE:#x})
                }}
"""

    # The sum of the digits, in parallel over the codeword, the first v w bits of the encoding hash.
    if W == 2 and 12 * N < 256:                 # byte lanes of at most 12: their sum fits a byte
        sum_code = f"""                {{
                    let d := shr({256 - 8 * N}, digits)
                    d := add(and(d, {ones(4, 2 * N) * 3:#x}), and(shr(2, d), {ones(4, 2 * N) * 3:#x}))
                    d := and(add(d, shr(4, d)), {ones(8, N) * 15:#x})
                    if iszero(eq(and(shr({8 * N - 8}, mul(d, {ones(8, N):#x})), 0xff), {s.T})) {fail}
                }}"""
    elif W == 2:                                # one more fold: 16-bit lanes of at most 24
        sum_code = f"""                {{
                    let d := shr({256 - 8 * N}, digits)
                    d := add(and(d, {ones(4, 2 * N) * 3:#x}), and(shr(2, d), {ones(4, 2 * N) * 3:#x}))
                    d := and(add(d, shr(4, d)), {ones(8, N) * 15:#x})
                    d := and(add(d, shr(8, d)), {ones(16, N // 2) * 255:#x})
                    if iszero(eq(and(shr({8 * N - 16}, mul(d, {ones(16, N // 2):#x})), 0xffff), {s.T})) {fail}
                }}"""
    elif W == 3:                                # 3-bit digits: lanes of 6 bits (at most 14), then of 12 (at most 28)
        L6, L12 = -(-V // 2), -(-V // 4)
        sum_code = f"""                {{
                    let d := shr({256 - 3 * V}, digits)
                    d := add(and(d, {ones(6, L6) * 7:#x}), and(shr(3, d), {ones(6, L6) * 7:#x}))
                    d := add(and(d, {ones(12, L12) * 63:#x}), and(shr(6, d), {ones(12, L12) * 63:#x}))
                    if iszero(eq(and(shr({12 * (L12 - 1)}, mul(d, {ones(12, L12):#x})), 0xfff), {s.T})) {fail}
                }}"""
    else:                                       # lanes of two digits (and of four at w = 4), then the product:
        (fold, total), py = digit_sum(V, W)     # see digit_sum4 and digit_sum5
        assert all(py(x) == sum(s.digits(x.to_bytes(32, "big"))) for x in digit_patterns(V, W))
        sum_code = "                {\n%s\n                    if iszero(eq(%s, %d)) %s\n                }" % (
            "\n".join("                    " + line for line in fold.split("\n")), total, s.T, fail)
    assert N % 2 == 0 and V * C1 < (1 << 8 if W == 2 and 12 * N < 256 else 1 << 12 if W == 3 else 1 << 10 if W == 5 else 1 << 16)   # no lane carries

    fors_levels = "".join(level("t", z, N * z) for z in range(1, A + 1))
    paths = ""
    for height in sorted(set(s.layers)):
        paths += f"""
            /// The root of a tree of height {height} from its leaf `e` (hash `h`) and the path at `p`; `base` is its TREE address.
            function path{height}(h0, e, p, base) -> h {{
                h := h0
{"".join(level("e", z, N * (z - 1)) for z in range(1, height + 1))}            }}
"""

    def digest_bits(at, n):
        """The n digest bits from bit `at`, as an expression."""
        mask = (1 << n) - 1
        if at + n <= 256:
            return "and(shr(%d, d0), %#x)" % (256 - at - n, mask)
        if at >= 256:
            return "and(shr(%d, d1), %#x)" % (512 - at - n, mask)
        return "and(or(shl(%d, d0), shr(%d, d1)), %#x)" % (at + n - 256, 512 - at - n, mask)

    trees = ""
    for c in range(K):
        trees += "            mstore(%#x, fors(or(%#x, %s), add(p, %d), base))\n" % (
            ROOTS + PL + N * c, c << A, digest_bits(o + A * c, A), N + N * (A + 1) * c)
    at = N + N * (A + 1) * K
    layer_code = ""
    for layer, height in enumerate(s.layers):
        if layer:
            layer_code += f"""            leaf := and(tree, {(1 << height) - 1:#x})
            tree := shr({height}, tree)
            lay := or({layer << 224:#x}, shl(128, tree))
"""
        layer_code += f"""            h := wots(h, add(p, {at}), or(lay, shl(64, leaf)))
            h := path{height}(h, leaf, add(p, {at + 4 + N * V}), or(lay, {TREE << 96:#x}))
"""
        at += 4 + N * V + N * height
    assert at == s.sig_size and s.calls == 1
    frame = int.from_bytes(FRAME.ljust(32, b"\0"), "big")
    digest = (f"            mstore({3 * N:#x}, {frame:#x})\n"
              f"            mstore({3 * N + 17:#x}, shr(224, m1))\n"
              f"            mstore({3 * N + 13:#x}, m0)\n"
              f"            let d0 := keccak256(0, {3 * N + 49:#x})\n")
    tree_field = digest_bits(8 * s.mb, 8 * s.tb).replace("%#x" % ((1 << (8 * s.tb)) - 1), "%#x" % ((1 << (s.h - s.h0)) - 1)) if s.tb else "0"
    m_doc = ("\n/// The message m is 36 bytes: `m0` its bytes 0 to 31, `m1` its bytes 32 to 35 at the start of their word, whose\n"
             "/// 28 low bytes must be zero, or the signature is rejected.")
    if N == 16:
        doc = "`pk` is P (16 bytes) then the root (16 bytes)." + m_doc
        key, key_stores, restore = "bytes32 pk", f"            mstore({N:#x}, pk)\n", "            mstore(0x00, pk)\n"
        P, result = "pk", "and(eq(shr(128, h), and(pk, %#x)), iszero(shl(32, m1)))" % ((1 << 128) - 1)
    else:
        doc = (f"`P` and `root` are the halves of the public key, {N} bytes each, at the start of\n"
               f"/// their words: the {32 - N} bytes after them must be zero, or the signature is rejected." + m_doc)
        key = "bytes32 P, bytes32 root"
        key_stores = f"            mstore({N:#x}, P)\n            mstore({2 * N:#x}, root)\n"
        restore = "            mstore(0x00, P)\n"
        P = "P"
        result = "and(eq(and(h, %#x), root), iszero(or(shl(%d, P), shl(32, m1))))" % (((1 << 8 * N) - 1) << (256 - 8 * N), 8 * N)
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. {s.note}.
pragma solidity ^0.8.24;

/// Verifies a {s.sig_size}-byte signature. {doc}
contract {s.name} {{
    function verify({key}, bytes32 m0, bytes32 m1, bytes calldata sig) external pure returns (bool) {{
        assembly {{
            // Memory: P at 0x00, the address at {AD:#x}, the payload from {PL:#x} (see evm/gen.py). The block uses memory
            // from 0 without allocating, free-memory pointer included, and always ends in `return`: not to be inlined.
            // {LEAF:#x}: the input of a one-time leaf. {ROOTS:#x}: the input of the FORS key.

            /// The root of the FORS tree of the leaf of tree index `t`, whose secret and path are at `p`.
            function fors(t, p, base) -> h {{
                mstore({PL:#x}, calldataload(p))
                mstore({AD:#x}, or(base, t))
                h := keccak256(0, {STEP:#x})
{fors_levels}            }}

{chain_fn}
            /// The leaf of the WOTS+C key of address `base` from its signature of `M` at `p`.
            function wots(M, p, base) -> h {{
                mstore({AD:#x}, or(base, {WOTS_ENC << 96:#x}))
                mstore({PL:#x}, M)
                calldatacopy({STEP:#x}, p, 4)
                let digits := keccak256(0, {STEP + 4:#x})
                mstore({LEAF + AD:#x}, or(base, {WOTS_PK << 96:#x}))
                mstore({AD:#x}, base)
{sum_code}
{chains}
                h := keccak256({LEAF:#x}, {PL + N * V})
            }}
{paths}
            if iszero(eq(sig.length, {s.sig_size})) {fail}
            let p := sig.offset
            // the digest: keccak256(R | P | root | 0x00 | 11 | "leanSPHINCS" | m), m the 36 bytes of m0 and m1's first 4
            mstore(0x00, calldataload(p))
{key_stores}{digest}{restore}            let tree := {tree_field}
            let leaf := {digest_bits(8 * (s.mb + s.tb), 8 * s.lb).replace("%#x" % ((1 << (8 * s.lb)) - 1), "%#x" % ((1 << s.h0) - 1))}
            let lay := shl(128, tree)                    // layer 0, the bottom tree
            // FORS, at the address of the bottom one-time key
            mstore({LEAF:#x}, {P})
            mstore({ROOTS:#x}, {P})
            mstore({ROOTS + AD:#x}, or(lay, or({FORS_ROOTS << 96:#x}, shl(64, leaf))))
            let base := or(lay, or({FORS_TREE << 96:#x}, shl(64, leaf)))
{trees}            let h := keccak256({ROOTS:#x}, {PL + N * K})
{layer_code}            mstore(0, {result})
            return(0, 32)
        }}
    }}
}}
"""


def test_source(s, vectors, rejected):
    """The test of a verifier. `vectors` and `rejected`: (label, pk, m, signature), pk being P || root, m 36 bytes:
    the words m0 (its bytes 0 to 31) and m1 (its bytes 32 to 35, left-aligned)."""
    N = s.n
    if N == 16:
        key_types, key_names, at_sig = "bytes32 pk", "pk", 164
        literal = lambda pk: "0x" + pk.hex()
    else:                                       # two words, P and the root at the start of theirs
        key_types, key_names, at_sig = "bytes32 P, bytes32 root", "P, root", 196
        literal = lambda pk: "0x%s, 0x%s" % (pk[:N].ljust(32, b"\0").hex(), pk[N:].ljust(32, b"\0").hex())
    assert at_sig == 4 + 32 * (2 if N == 16 else 3) + 64 + 32 and (N == 16 or at_sig == scheme.CALLDATA_HEAD)

    def message(m):
        assert len(m) == 36
        return "0x%s, 0x%s" % (m[:32].hex(), m[32:].ljust(32, b"\0").hex())
    cases = ""
    for label, pk, m, sig in vectors:
        cases += f"""
    function test_{label}() public {{
        check("{label}", {literal(pk)}, {message(m)},
            hex"{sig.hex()}");
    }}
"""
    for label, pk, m, sig in rejected:
        cases += f"""
    function test_{label}() public view {{
        refused(abi.encodeCall(v.verify, ({literal(pk)}, {message(m)},
            hex"{sig.hex()}")), "{label}: accepted");
    }}
"""
    counters, at = [], N + N * (s.a + 1) * s.k
    for height in s.layers:
        counters.append(at)
        at += 4 + N * s.v + N * height
    if N == 16:
        key_checks = """        // the calldata: selector, pk at 4, m0 at 36, m1 at 68, offset at 100, length at 132, the signature at 164
        // every bit of pk, m0 and m1, the 28 low bytes of m1 (which must be zero) included
        for (uint256 i = 0; i < 768; i++) flipped(cd, 4 + i / 8, i % 8);
        // the 28 low bytes of m1: anything but zero is rejected
        refused(abi.encodeCall(v.verify, (pk, m0, m1 | bytes32(uint256(type(uint224).max)), sig)),
            "a message with low bytes set is accepted");
        for (uint256 i = 4; i < 32; i++) {
            refused(abi.encodeCall(v.verify, (pk, m0, m1 | bytes32(uint256(0x5a) << (8 * (31 - i))), sig)),
                "a message with a low byte set is accepted");
        }
"""
    else:
        key_checks = f"""        // the calldata: selector, P at 4, root at 36, m0 at 68, m1 at 100, offset at 132, length at 164, the
        // signature at 196
        // every bit of P, of the root, of m0 and of m1: for P and the root, of their {N} bytes and of the {32 - N} that
        // must be zero; for m1, of its 4 bytes and of the 28 that must be zero
        for (uint256 i = 0; i < 1024; i++) flipped(cd, 4 + i / 8, i % 8);
        // the {32 - N} low bytes of P, of the root, the 28 low bytes of m1, of every nonempty subset of the three:
        // anything but zero is rejected
        for (uint256 which = 1; which < 8; which++) {{
            bytes32 low = bytes32(uint256(type(uint{8 * (32 - N)}).max));
            bytes32 lowM = bytes32(uint256(type(uint224).max));
            refused(abi.encodeCall(v.verify, (which & 1 != 0 ? P | low : P, which & 2 != 0 ? root | low : root, m0,
                which & 4 != 0 ? m1 | lowM : m1, sig)), "a key or message with low bytes set is accepted");
            for (uint256 i = 4; i < 32; i++) {{
                if (which & 4 == 0 && i < {N}) continue;     // no low byte of the key at i: nothing is set
                lowM = bytes32(uint256(0x5a) << (8 * (31 - i)));
                low = i < {N} ? bytes32(0) : lowM;
                refused(abi.encodeCall(v.verify, (which & 1 != 0 ? P | low : P, which & 2 != 0 ? root | low : root, m0,
                    which & 4 != 0 ? m1 | lowM : m1, sig)), "a key or message with a low byte set is accepted");
            }}
        }}
"""
    if s.w in (4, 5):                           # the verifier's sum of the digits, against a plain sum
        (fold, total), _ = digit_sum(s.v, s.w)
        V, W, code_bits = s.v, s.w, s.w * s.v
        D, LANE = (1 << s.w) - 1, 2 * s.w
        cases += f"""
    /// The sum of the digits as the verifier takes it (evm/gen.py: digit_sum{W}).
    function lanes(uint256 digits) internal pure returns (uint256 total) {{
        assembly {{
            {fold.replace(chr(10), chr(10) + "            ")}
            total := {total}
        }}
    }}

    /// The sum of the {V} digits of {W} bits, the first {code_bits} bits of the word, one by one.
    function plain(uint256 digits) internal pure returns (uint256 total) {{
        for (uint256 i = 0; i < {V}; i++) total += (digits >> (256 - {W} * (i + 1))) & {D};
    }}

    /// For each lane of two digits (2i and 2i + 1), its {1 << LANE:,} values, the other digits all 0, all {D}, alternately
    /// {D} and 0, or those of two hashes, the {256 - code_bits} bits past the code all 0 or all 1; and 4,096 words of hashes.
    function test_digit_sum() public pure {{
        uint256 code = ((uint256(1) << {code_bits}) - 1) << {256 - code_bits};
        uint256 alternate;
        for (uint256 i = 0; i < {V}; i += 2) alternate |= uint256({D}) << (256 - {W} * (i + 1));
        uint256[5] memory bases = [uint256(0), code, alternate, uint256(keccak256("base0")), uint256(keccak256("base1"))];
        for (uint256 b = 0; b < bases.length; b++) {{
            for (uint256 tail = 0; tail < 2; tail++) {{
                uint256 word = (bases[b] & code) | (tail == 0 ? 0 : (uint256(1) << {256 - code_bits}) - 1);
                for (uint256 lane = 0; lane < {V // 2}; lane++) {{
                    uint256 at = 256 - {LANE} * (lane + 1);
                    uint256 cleared = word & ~(uint256({(1 << LANE) - 1}) << at);
                    for (uint256 xy = 0; xy < {1 << LANE}; xy++) {{
                        uint256 w = cleared | (xy << at);
                        require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
                    }}
                }}
            }}
        }}
        for (uint256 i = 0; i < 4096; i++) {{
            uint256 w = uint256(keccak256(abi.encode(i)));
            require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
        }}
    }}
"""
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity ^0.8.24;

import {{{s.name}}} from "../src/{s.name}.sol";

contract {s.name}Test {{
    event log_named_uint(string key, uint256 val);

    {s.name} v = new {s.name}();

    function run(bytes memory cd) internal view returns (bool ok, uint256 used) {{
        address a = address(v);
        uint256 g = gasleft();
        assembly {{
            let success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            ok := and(success, mload(0))
        }}
        used = g - gasleft();
    }}

    /// The call returns false: it neither returns true nor reverts.
    function refused(bytes memory cd, string memory what) internal view {{
        address a = address(v);
        bool success;
        uint256 size;
        uint256 value;
        assembly {{
            mstore(0, 1)
            success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            size := returndatasize()
            value := mload(0)
        }}
        require(success, string.concat(what, " (the call reverts)"));
        require(size == 32 && value == 0, what);
    }}

    /// The call with one bit of its calldata flipped (byte `at`, bit `bit`) is rejected.
    function flipped(bytes memory cd, uint256 at, uint256 bit) internal view {{
        cd[at] ^= bytes1(uint8(1 << bit));
        refused(cd, "a tampered call is accepted");
        cd[at] ^= bytes1(uint8(1 << bit));
    }}

    function check(string memory label, {key_types}, bytes32 m0, bytes32 m1, bytes memory sig) internal {{
        bytes memory cd = abi.encodeCall(v.verify, ({key_names}, m0, m1, sig));
        (bool ok,) = run(cd);                      // warms the account
        require(ok, "a valid signature is rejected");
        uint256 used;
        (ok, used) = run(cd);
        require(ok);
        uint256 zeros;
        for (uint256 i = 0; i < cd.length; i++) if (cd[i] == 0) zeros++;
        emit log_named_uint(string.concat(label, ": signature bytes"), sig.length);
        emit log_named_uint(string.concat(label, ": calldata bytes"), cd.length);
        emit log_named_uint(string.concat(label, ": calldata zero bytes"), zeros);
        emit log_named_uint(string.concat(label, ": execution gas (call, warm)"), used);
{key_checks}        for (uint256 i = 0; i < sig.length; i++) flipped(cd, {at_sig} + i, i % 8);            // a bit of every byte
        uint256[{len(counters)}] memory counters = [{", ".join(("uint256(%d)" if i == 0 else "%d") % c for i, c in enumerate(counters))}];
        for (uint256 c = 0; c < counters.length; c++) {{
            for (uint256 i = 0; i < 32; i++) flipped(cd, {at_sig} + counters[c] + i / 8, i % 8);   // every bit of a counter
        }}
        (ok,) = run(cd);
        require(ok);
        // other lengths, the bytes of the call left as they are: the length word alone, one less and one more
        // (the length is the word before the signature, at {at_sig - 32} of the calldata)
        uint256 len = sig.length;
        assembly {{
            mstore(add(cd, {at_sig}), sub(len, 1))
        }}
        refused(cd, "a signature declared one byte shorter is accepted");
        assembly {{
            mstore(add(cd, {at_sig}), add(len, 1))
        }}
        refused(cd, "a signature declared one byte longer is accepted");
        assembly {{
            mstore(add(cd, {at_sig}), len)
        }}
        (ok,) = run(cd);
        require(ok);
        // and re-encoded: one byte more, one byte less
        refused(abi.encodeCall(v.verify, ({key_names}, m0, m1, bytes.concat(sig, hex"00"))), "a longer signature is accepted");
        assembly {{
            mstore(sig, sub(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, ({key_names}, m0, m1, sig)), "a shorter signature is accepted");
    }}
{cases}}}
"""


def build(s):
    # Accepted signatures of two keys, two messages each; then of the first key, enough more messages that one has a
    # last digit whose bits lie past the 8n bits of a hash value (when the code is wider than a hash value, a
    # verifier that read the digits from the truncated hash would reject it), and at least three in all of it.
    wide, vectors, j, tops = s.v * s.w > 8 * s.n, [], 0, {}
    for key, seed in enumerate((bytes([9]) * 32, bytes([7]) * 32)):
        pk = s.keygen(seed)
        while j < 2 * (key + 1) or (key == 1 and (j < 4 or (wide and not any(v[4] for v in vectors)))):
            m = (H(b"message" + bytes([j])) + H(b"message, end" + bytes([j])))[:scheme.MESSAGE]   # 36 random bytes
            sig = s.sign(m)
            ok, calls = s.verify(pk, m, sig)
            assert ok and calls == s.expected_calls and len(pk) == 2 * s.n, s.name
            past = wide and s.last_codeword[-1] & ((1 << (s.v * s.w - 8 * s.n)) - 1) != 0
            vectors.append(("python_key%d_%d" % (key, j), pk, m, sig, past))
            tops.setdefault(key, set()).add(s.last_index >> s.below(s.d - 1))
            j += 1
    # every signature lands in the kept subtree, the first 2^kept leaves of the top layer
    assert all(t >> s.kept == 0 for ts in tops.values() for t in ts), tops
    vectors = [v[:4] for v in vectors]
    m = vectors[-1][2]                          # the rejected signatures are of the second key, active now
    rejected = []
    for name, off in (("below", -1), ("above", 1)):     # one-time keys signed at a sum next to the target
        off_sum = s.sign(m, off_sum=off)
        assert not s.verify(pk, m, off_sum)[0] and len(off_sum) == s.sig_size
        rejected.append(("python_sum_" + name, pk, m, off_sum))
    # the key (P, the root with one bit flipped), signed as that key: a bit in every byte of the root, and its last
    for bit in sorted({8 * byte + byte % 8 for byte in range(s.n)} | {8 * s.n - 1}):
        other = (int.from_bytes(s.root, "big") ^ (1 << bit)).to_bytes(s.n, "big")
        forged = s.sign(m, root=other)
        assert not s.verify(s.P + other, m, forged)[0]
        rejected.append(("python_root_bit%d" % bit, s.P + other, m, forged))
    os.makedirs(os.path.join(HERE, "src"), exist_ok=True)
    os.makedirs(os.path.join(HERE, "test"), exist_ok=True)
    open(os.path.join(HERE, "src", s.name + ".sol"), "w").write(verifier_source(s))
    open(os.path.join(HERE, "test", s.name + ".t.sol"), "w").write(test_source(s, vectors, rejected))
    print("top-layer leaves of the accepted signatures, by key:", {k: sorted(v) for k, v in tops.items()})
    return s.name, s.sig_size, calls


GAS_SAMPLE = 1000       # signatures the gas is measured on
SAMPLE_TEST = """// SPDX-License-Identifier: MIT OR Apache-2.0
// Written and removed by evm/gen.py --measure: the gas of the verifier on the calls of cache/gas_sample.bin.
pragma solidity ^0.8.24;

import {NAME} from "../src/NAME.sol";

interface Vm {
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

contract GasSampleTest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    NAME v = new NAME();

    function run(bytes memory cd) internal view returns (bool ok, uint256 used) {
        address a = address(v);
        uint256 g = gasleft();
        assembly {
            let success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            ok := and(success, mload(0))
        }
        used = g - gasleft();
    }

    function test_sample() public {
        bytes memory all = vm.readFileBinary("cache/gas_sample.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 at = 0; at < all.length; at += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), at), SIZE)
            }
            (bool ok,) = run(cd);                      // warms the account
            require(ok, "a valid signature is rejected");
            uint256 used;
            (ok, used) = run(cd);
            require(ok);
            emit log_named_uint("sample: execution gas (call, warm)", used);
        }
    }
}
"""


def sample_calls(job):
    """The calls verify(P, root, m0, m1, sig) of `count` signatures of the key of seed `seed`, ABI-encoded."""
    seed, first, count = job
    (s,) = configs()
    pk, out = s.keygen(seed), b""
    for j in range(first, first + count):
        m = (H(b"gas" + j.to_bytes(4, "big")) + H(b"gas, end" + j.to_bytes(4, "big")))[:scheme.MESSAGE]
        sig = s.sign(m)
        assert s.verify(pk, m, sig)[0]
        word = lambda x: x.ljust(32, b"\0")
        out += (bytes.fromhex(SELECTOR) + word(pk[:s.n]) + word(pk[s.n:]) + word(m[:32]) + word(m[32:])
                + (5 * 32).to_bytes(32, "big") + len(sig).to_bytes(32, "big") + sig.ljust(-(-len(sig) // 32) * 32, b"\0"))
    return out


SELECTOR = keccak.new(digest_bits=256, data=b"verify(bytes32,bytes32,bytes32,bytes32,bytes)").hexdigest()[:8]


def measure_sample(forge, s, calldata):
    """The gas of the verifier on GAS_SAMPLE signatures, of 8 keys: (least, mean, largest)."""
    import multiprocessing
    per = GAS_SAMPLE // 8
    with multiprocessing.Pool() as pool:
        calls = b"".join(pool.map(sample_calls, [(bytes([32 + k]) * 32, k * per, per) for k in range(8)]))
    assert len(calls) == GAS_SAMPLE * calldata
    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    data, test = os.path.join(HERE, "cache", "gas_sample.bin"), os.path.join(HERE, "test", "GasSample.t.sol")
    try:
        open(data, "wb").write(calls)
        open(test, "w").write(SAMPLE_TEST.replace("NAME", s.name).replace("SIZE", str(calldata)))
        run = subprocess.run([forge, "test", "-vv", "--match-path", "test/GasSample.t.sol"], cwd=HERE, capture_output=True, text=True)
    finally:
        for path in (data, test):
            if os.path.exists(path):
                os.remove(path)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    gas = [int(x) for x in re.findall(r"sample: execution gas \(call, warm\): (\d+)", run.stdout)]
    assert len(gas) == GAS_SAMPLE, len(gas)
    return min(gas), round(sum(gas) / len(gas)), max(gas)


def file_sha256(*path):
    import hashlib
    return hashlib.sha256(open(os.path.join(HERE, *path), "rb").read()).hexdigest()


def measure():
    """Runs the tests of the verifier and writes gas.json: the verifier's parameters and the gas of a call to it,
    the largest over the test vectors and GAS_SAMPLE more signatures."""
    forge = os.environ.get("FORGE", "forge")
    version = subprocess.run([forge, "--version"], capture_output=True, text=True, check=True).stdout.split("\n")[0].split()[-1]
    (s,) = CONFIGS
    run = subprocess.run([forge, "test", "-vv", "--match-path", "test/%s.t.sol" % s.name], cwd=HERE, capture_output=True, text=True)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    solc = re.search(r'^solc *= *"(.*)"', open(os.path.join(HERE, "foundry.toml")).read(), re.M).group(1)
    log = {key: [int(x) for x in re.findall(r"\w+: %s: (\d+)" % re.escape(key), run.stdout)]
           for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)")}
    gas = log["execution gas (call, warm)"]             # one per accepted vector
    assert len(gas) >= 3 and set(log["signature bytes"]) == {s.sig_size} and len(set(log["calldata bytes"])) == 1, log
    least, mean, largest = measure_sample(forge, s, log["calldata bytes"][0])
    out = dict(forge=version, solc=solc, verifier=s.name, n=s.n, layers=s.layers[::-1], fors=[s.k, s.a], wots=[s.v, s.c, s.T],
               signature_bytes=s.sig_size, calldata_bytes=log["calldata bytes"][0],
               hash_calls=s.expected_calls, execution_gas=max(gas + [largest]), execution_gas_of_each_vector=gas,
               execution_gas_sample=dict(signatures=GAS_SAMPLE, least=least, mean=mean, largest=largest),
               verifier_sha256=file_sha256("src", s.name + ".sol"), test_sha256=file_sha256("test", s.name + ".t.sol"),
               calldata_zero_bytes_of_each_vector=log["calldata zero bytes"])
    print(f"{s.name}: at most {out['execution_gas']} gas (vectors {' '.join(map(str, gas))}; {GAS_SAMPLE} signatures: {least} to {largest}, mean {mean}), {s.sig_size} bytes, {s.expected_calls} hash calls")
    open(os.path.join(HERE, "gas.json"), "w").write(json.dumps(out, indent=1) + "\n")


def main():
    if sys.argv[1:] == ["--measure"]:
        return measure()
    for s in CONFIGS:
        name, size, calls = build(s)
        print(f"{name}: {size} bytes, {calls} hash calls", flush=True)


if __name__ == "__main__":
    main()
