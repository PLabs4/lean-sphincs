module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import Mathlib.Data.BitVec
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import leanSphincs.Proof.Base.Probability

@[expose] public section

/-!
# leanSphincs: FORS under a tree of WOTS+C keys

The library proves one key (`Params.hyper18`, `Statements/Security.lean`): hash values of 18 bytes, a hypertree of three
layers of heights 22 (the top), 6 and 6 of WOTS+C keys of 36 chains of length 16 (target sum 340), FORS of
18 trees of height 9, and a kept subtree of the top layer of height 9 (the standard users) or 22 (the automated users).
The hash size and the WOTS+C code are fixed; the definitions take the shape of the hypertree as a
parameter (`Params`): several layers whose top layer may be pruned. The key is its case
`numLayers = 3`.

The scheme has the hash size `n = hashBytes = 18` (a hash value is the first 18 bytes of a 32-byte
hash output, and every node, secret and randomizer and the public parameter `P` is one), a
height `h = totalHeight` (at most 34, the top layer at most 32) and a shape (`Params`): a hypertree of
`numLayers = d` layers whose layers below the top have one height (`lowerHeight`, at least 5), the top one
the rest, of which key
generation builds a kept subtree of the top layer; the kept instances are those of `2^b` indices,
`b = subtreeHeight` (`b = h`: every index; the layers below the top are always whole). One tree
(`d = 1`) is the case of a pruned single tree. The few-time signature under every bottom leaf is
**FORS** with `k = forsTrees` trees of height `a = forsHeight`:

* a FORS leaf is the hash of a secret. The `2^a` secrets of a tree are one SHAKE256 call: the
  derivation of tree `κ` (FIPS 205's `PRF` at `FORS_PRF` with `word3 = κ 2^a`, the address of its
  first leaf), read to `n 2^a` bytes (9,216 for the key), gives leaf `j` its bytes
  `n j .. n j + n - 1`;
* a tree is hashed up to its root (levels `1 .. a`), and the FORS key of an instance is
  `T_k(root_0 || ... || root_{k-1})`, one `n`-byte hash of the `k` roots (FIPS 205's `fors_pkFromSig`);
* the digest is FIPS 205's `H_msg`, one call `H(R || P || root || M')` (`M'` the framing of the
  randomizer) cut to its first `DIGEST_BYTES = MD + TB + LB ≤ 32` bytes, whose fields are FIPS 205
  Algorithm 19's in its order: the `k` leaf indices (`a` bits each, most significant bit first),
  then the tree and the leaf of the bottom layer (big-endian integers), which make the index `idx`.
  A grinding attempt is that one call;
* an opening reveals, per tree, the secret of the selected leaf and its `a` auth nodes, the siblings
  at heights `0 .. a - 1`: the verifier folds all `a` levels to the root.

At every layer a WOTS+C key signs an `n`-byte message: the FORS key at the bottom layer, the root of
the tree below at a layer above. Its code is 36 chains of length 16 with target sum 340 at 18 bytes
(`numChains`, `winternitzBits`, `targetSum`: its 144 bits of four-bit digits are the first
144 bits of the 32-byte output of the encoding hash). Its `v` chain starts are one SHAKE256 call: the
derivation at `WOTS_PRF` (key pair the leaf, `word2 = word3 = 0`), read to `n v` bytes (648), gives
chain `c` its bytes `n c .. n c + n - 1`. Layers are numbered from the
top (`topLayer = 0`). Every tweakable hash input is FIPS 205's `PK.seed || ADRS || M`: the `n`-byte
public parameter `P`, then the 22-byte address of the call (`fieldBytes`, FIPS 205's compressed
address `ADRSc` of its Section 11.2: the layer counted from the bottom on one byte, the tree on 8
bytes, the type on one byte, then the words `keypair`, `word2`, `word3` on 4 bytes each, every field
big-endian), so the payload starts at byte `n + 22` and the type is byte `n + 9`. The
types are FIPS
205's (`WOTS_HASH = 0` to `FORS_PRF = 6`), then `WOTS_ENC = 7` and ours (`hashDomainFields`,
`keygenDomainFields`). FORS hashes carry layer 0 and the instance as FIPS 205 splits the index at the
bottom layer: the tree `idx >> h_bottom` and the key pair `idx mod 2^h_bottom`, the bottom WOTS+C key
that signs the instance's key.

The key derivation is SHAKE256 over `T || ADRS || S` (`deriveKeys`): `T` (`keyTag`), in the place of
`P`, is the tag `leanSPHINCS`, six zero bytes and, as the last of its `n` bytes, the height of the
kept subtree of the top layer (`keptHeight topLayer`: 9 for the standard users, 22 for the automated users);
`ADRS` has the type `KEYS = 9`; its answer gives `P` (its first `n` bytes) and the 32-byte secret
`SK.prf` (the next 32). `T` binds the pruning profile: one seed gives the two profiles different
`P`, `SK.prf` and secrets. Two Keccak-256 inputs have no
address: the randomizer `SK.prf || P || M'` (`n + 110` bytes, 128 at 18 bytes; FIPS 205's `PRF_msg`
with `M'` pure SLH-DSA's framing of `m` under the 40-byte context `messageContext`) and the digest
`R || P || root || M'` (`3 n + 78` bytes, 132 at 18 bytes; FIPS 205's `H_msg`, the message starting
at byte 96). Their lengths are not those of a tweakable
input of the scheme (`n + 22 + payload`, the payloads having `n`, `n + 4`, `2 n`, `n k` and `n v`
bytes: at 18 bytes 58, 62, 76, `40 + 18 k` and `40 + 18 v`, 364 and 688 for the key) nor of each
other, which separates them. The key
derivation and the secrets (the WOTS+C chain starts and the FORS secrets) are SHAKE256, one call
per WOTS+C key and per FORS tree, and the digest is FIPS 205's `H_msg`.

The seed `S` is where the model starts (`Seeded.keygenFromSeed`): a hash that an implementation makes
before it, to derive `S` from another secret, is not in this model.

**Two hash functions.** Every hash of the scheme is Keccak-256, which hashes these inputs as they are
(FIPS 205's SHAKE instance, Keccak-256 standing in for SHAKE256), except the derivations from the
seed of the key, of the secrets of the signer and of the surrogates, which are SHAKE256 over
`P || ADRS || S` (`T` in the place of `P` for the key; `n + 54` bytes, one block of the rate of 136
bytes), read as the extendable-output function it is (`ShakeRead`): to `n + 32` bytes for the key,
`n v` for the chain starts of a WOTS+C key, `n 2^a` for the secrets of a FORS tree and `n (t - k)`
for the surrogates of the top layer, `t` its height and `k` the height of its kept part (50, 648,
9,216 and, for the standard key, 234 bytes: 1, 5, 68 and 2 Keccak-f permutations, one for the input
and one more per further block of 136 bytes read; no call for the surrogates when the top layer is
whole). The seed `S` enters SHAKE256 only, never Keccak-256.
Within SHAKE256 the address type separates them: `WOTS_PRF = 5`
and `FORS_PRF = 6` for the secrets, `SURROGATE = 8`, `KEYS = 9` for the key, whose `T` also separates the pruning
profiles (its last byte, the kept height of the top layer). The model has two random oracles, `HashSpec`
for Keccak-256 (32-byte answers) and `ShakeSpec` for SHAKE256 (answers of the longest read, `shakeBytes`:
9,216 bytes for the key; a call gets the bytes it reads, the first ones, `shakePrefix`): the two functions
run the same permutation on inputs padded with different domain bytes, so they are independent random
functions when the permutation is ideal: `Proof/Transfer/` proves it (`Transfer.rpm_bound`: a bound
with the model's two random oracles holds over a random permutation with `Q² / 2^509` more, `Q` its
calls), and `Statements/Security.lean` states the result (`standardUsers`, `automatedUsers`). A verifier never
calls SHAKE256: `Concrete` needs `HashSpec` alone. The verification costs (`Cost`) count Keccak-f
permutations.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs

/-! ## The instance: parameters, types, and hash-input layout -/

def hashOutputBits : Nat := 256
def messageBits : Nat := 288
def counterBits : Nat := 32
/-- Randomizers tried per signature (`ctr` is a `u32`), `A_max`. -/
def digestAttemptLimit : Nat := 2 ^ 32
/-- Encoding counters tried per signature, `C_max`. -/
def encodingAttemptLimit : Nat := 2 ^ 32

/-- The key's shape and lifetime. The index has `totalHeight = h` bits. The key is a hypertree of
`numLayers = d` layers, every layer below the top one of height `lowerHeight ≥ 5` (`d = 1` is one
tree of height `h`). Its top layer keeps a subtree: the kept instances are the `2^subtreeHeight`
indices that land in it (`subtreeHeight = h` keeps them all: a full or a layered key). The key signs
at most `signatureLimit` messages. Its hash values have 18 bytes and its WOTS+C code has 36 chains of
length 16 with the target sum 340 (`code`). -/
class Params where
  totalHeight : Nat
  numLayers : Nat
  /-- `k`, the number of FORS trees. -/
  forsTrees : Nat
  /-- `a`, the height of a FORS tree. -/
  forsHeight : Nat
  /-- The height of every layer below the top one. -/
  lowerHeight : Nat
  subtreeHeight : Nat
  signatureLimit : Nat
  /-- `n`, the bytes of a hash value (a node, a secret, a randomizer, the public parameter): 18. A
  hash output has 32 bytes, of which the first 18 are kept (`truncateHash`). -/
  hashBytes : Nat
  /-- `w`, the bits of a WOTS+C digit: a chain has `2^w = 16` positions. -/
  winternitzBits : Nat
  /-- `v`, the chains of a WOTS+C key: 36 digits of four bits, the 144 bits of a hash value. -/
  numChains : Nat
  /-- `T`, the digit sum of a WOTS+C codeword. -/
  targetSum : Nat
  /-- The hash size and the WOTS+C code: 18 bytes, 36 chains of length 16, target sum 340. -/
  code : hashBytes = 18 ∧ winternitzBits = 4 ∧ numChains = 36 ∧ targetSum = 340
  numLayers_pos : 0 < numLayers
  lowerHeight_ge : 5 ≤ lowerHeight
  /-- The top layer is at least as tall as the others. -/
  lower_le : lowerHeight * numLayers ≤ totalHeight
  /-- The index has at most 34 bits (the tree address has 64, the digest's index at most 6 bytes). -/
  totalHeight_le : totalHeight ≤ 34
  /-- The top layer, the tallest, has at most 32 levels: a key pair fits its 32-bit address word. -/
  topHeight_le : totalHeight ≤ 32 + lowerHeight * (numLayers - 1)
  /-- The kept subtree lies in the top layer. -/
  below_le : lowerHeight * (numLayers - 1) ≤ subtreeHeight
  subtreeHeight_le : subtreeHeight ≤ totalHeight
  forsTrees_pos : 0 < forsTrees
  /-- `T_k` hashes at most `n v` bytes, no more than a WOTS+C leaf (`Reduction/ShortInputs`). -/
  forsTrees_le : forsTrees ≤ numChains
  /-- A tree has a level below its root. -/
  forsHeight_ge : 2 ≤ forsHeight
  /-- The FORS tree index `κ 2^a + j` fits `word3` with room to spare. -/
  forsHeight_le : forsHeight ≤ 13
  /-- The `k` leaf indices fit 26 bytes, so the digest (`DIGEST_BYTES ≤ 32`) is one call. -/
  forsBits_le : forsTrees * forsHeight ≤ 208

export Params (totalHeight numLayers forsTrees forsHeight lowerHeight subtreeHeight signatureLimit
  hashBytes winternitzBits numChains targetSum)

/-- **The key of the library.** 18-byte hash values; WOTS+C with 36 chains of length 16 and target sum
340; a hypertree of `lay` layers and `H` index bits, the layers below the top of height `low`, the top
layer of height `H - low (lay - 1)`; key generation keeps the first subtree of height `b` of the top layer, its leaves
`0 .. 2^(b - low (lay - 1)) - 1` (the layers below the top are always whole); FORS with `k` trees of height `a`; at most
`N` signatures. `Statements/Security.lean` uses `H = 34`, `lay = 3`, `low = 6`, `k = 18`, `a = 9`, with `b = 9` (standard users)
or `b = 22` (automated users). -/
abbrev Params.hyper18 (H lay low b k a N : Nat) (hlay : 0 < lay := by decide)
    (hlow : 5 ≤ low := by decide) (hle : low * lay ≤ H := by decide) (hH : H ≤ 34 := by decide)
    (htop : H ≤ 32 + low * (lay - 1) := by decide)
    (hb : low * (lay - 1) + b ≤ H := by decide) (hk : 0 < k := by decide) (hk' : k ≤ 32 := by decide)
    (ha : 2 ≤ a := by decide) (ha' : a ≤ 13 := by decide) (hka : k * a ≤ 208 := by decide) :
    Params where
  totalHeight := H
  numLayers := lay
  forsTrees := k
  forsHeight := a
  lowerHeight := low
  subtreeHeight := low * (lay - 1) + b
  signatureLimit := N
  hashBytes := 18
  winternitzBits := 4
  numChains := 36
  targetSum := 340
  code := ⟨rfl, rfl, rfl, rfl⟩
  numLayers_pos := hlay
  lowerHeight_ge := hlow
  lower_le := hle
  totalHeight_le := hH
  topHeight_le := htop
  below_le := Nat.le_add_right _ _
  subtreeHeight_le := hb
  forsTrees_pos := hk
  forsTrees_le := Nat.le_trans hk' (by decide)
  forsHeight_ge := ha
  forsHeight_le := ha'
  forsBits_le := hka

variable [Params]

/-- `D = 8 n = 144`, the bits of a hash value. A forgery has probability at most `q / 2^(D - 1)`. -/
def digestBits : Nat := 8 * hashBytes

/-- The public parameter `P` has the size of a hash value. -/
def publicParameterBits : Nat := digestBits

/-- The bytes of the longest read of a SHAKE256 call, the secrets of a FORS tree or the chain starts
of a WOTS+C key: `n · max(v, 2^a)`, 9,216 for the key (`n 2^a`, `a = 9`). -/
def shakeBytes : Nat := hashBytes * max numChains (2 ^ forsHeight)

/-- The bits of an answer of the SHAKE256 oracle, those of the longest read: 73,728 for the key. -/
def shakeOutputBits : Nat := 8 * shakeBytes

/-- The positions of a WOTS+C chain, `2^w = 16`. -/
def chainLength : Nat := 2 ^ winternitzBits

theorem hashBytes_eq : hashBytes = 18 := Params.code.1

theorem winternitzBits_eq : winternitzBits = 4 := Params.code.2.1

theorem numChains_eq : numChains = 36 := Params.code.2.2.1

theorem targetSum_eq : targetSum = 340 := Params.code.2.2.2

theorem digestBits_eq : digestBits = 144 := by
  rw [digestBits, hashBytes_eq]

theorem digestBits_pos : 0 < digestBits := by
  rw [digestBits_eq]
  decide

/-- A hash value is cut from a hash output. -/
theorem digestBits_le_output : digestBits ≤ hashOutputBits := by
  rw [digestBits_eq]
  decide

/-- Two hash values cover a hash output. -/
theorem output_le_two_digestBits : hashOutputBits ≤ 2 * digestBits := by
  rw [digestBits_eq]
  decide

/-- The randomizers tried per signature are far fewer than the randomizers. -/
theorem digestAttemptLimit_lt : digestAttemptLimit < 2 ^ digestBits := by
  rw [digestBits_eq]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem digestAttemptLimit_le : digestAttemptLimit ≤ 2 ^ digestBits := digestAttemptLimit_lt.le

theorem two_pow_digestBits : 2 ^ digestBits = 2 * 2 ^ (digestBits - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel digestBits_pos]

theorem chainLength_eq : chainLength = 16 := by
  rw [chainLength, winternitzBits_eq]
  decide

/-- The digits cover the bits of a hash value exactly: `36 · 4 = 144`. -/
theorem numChains_mul_winternitzBits : digestBits ≤ numChains * winternitzBits := by
  rw [digestBits_eq, numChains_eq, winternitzBits_eq]

theorem numChains_le : numChains ≤ 96 := by
  rw [numChains_eq]
  decide

theorem numChains_ge : 32 ≤ numChains := by
  rw [numChains_eq]
  decide

theorem numChains_pos : 0 < numChains := by
  rw [numChains_eq]
  decide

theorem chainLength_ge : 4 ≤ chainLength := by
  rw [chainLength_eq]
  decide

theorem two_le_chainLength : 2 ≤ chainLength := by
  rw [chainLength_eq]
  decide

theorem chainLength_le : chainLength ≤ 16 := by
  rw [chainLength_eq]

theorem forsTrees_le_96 : forsTrees ≤ 96 := Params.forsTrees_le.trans numChains_le

/-- The height of the top layer, the tallest: `h - lowerHeight (d - 1)`. -/
def maxLayerHeight : Nat := totalHeight - lowerHeight * (numLayers - 1)

abbrev MasterSeed := BitVec 256

abbrev Digest := BitVec digestBits
abbrev HashOutput := BitVec hashOutputBits
abbrev Message := BitVec messageBits
abbrev PublicParameter := BitVec publicParameterBits
abbrev Randomness := Digest
abbrev Counter := BitVec counterBits
/-- A layer, `0` being the top one. -/
abbrev Layer := Fin numLayers
/-- `idx`, the bottom leaf and the FORS instance a digest selects. -/
abbrev Index := Fin (2 ^ totalHeight)
/-- `tau`, a tree of a layer. Layer `lay` only uses the values below `2^heightAbove lay`. -/
abbrev TreeIndex := Fin (2 ^ totalHeight)
/-- `e`, a leaf of a tree. Layer `lay` only uses the values below `2^layerHeight lay`. -/
abbrev LeafIndex := Fin (2 ^ maxLayerHeight)
/-- An answer of the SHAKE256 oracle: `shakeBytes` bytes, byte `i` its bits `8 i .. 8 i + 7`. -/
abbrev ShakeOutput := BitVec shakeOutputBits
abbrev ChainIndex := Fin numChains
abbrev Digit := Fin chainLength
abbrev ChainStep := Fin (chainLength - 1)
abbrev Encoding := ChainIndex → Digit
abbrev HashInput := List UInt8

/-! ### FORS types -/

/-- `κ`, a FORS tree. -/
abbrev FTree := Fin forsTrees
/-- A leaf, or a node index at any level, of a FORS tree. -/
abbrev FLeaf := Fin (2 ^ forsHeight)
/-- A level of a FORS tree above the leaves, `1 .. a` (the root), as `level - 1`. -/
abbrev FLevel := Fin forsHeight
/-- The height of a layer: `h - ℓ (d - 1)` at the top (`maxLayerHeight`), `ℓ = lowerHeight` below. -/
def layerHeight (lay : Layer) : Nat := if lay.val = 0 then maxLayerHeight else lowerHeight

def topLayer : Layer := ⟨0, Params.numLayers_pos⟩

/-- The bottom layer, whose WOTS+C keys sign the FORS keys. -/
def bottomLayer : Layer := ⟨numLayers - 1, Nat.sub_lt Params.numLayers_pos Nat.one_pos⟩

/-- `sum_{j > lay} h_j`, the index bits below layer `lay`. -/
def heightBelow (lay : Layer) : Nat := lowerHeight * (numLayers - 1 - lay.val)

/-- Keep the first `n` output bytes, the low `digestBits` bits of the little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- The part of the output of its derivation that starts chain `i` (or is the secret of leaf `i`):
its bytes `n i .. n i + n - 1`. -/
def secretOf (i : Nat) (output : ShakeOutput) : Digest :=
  output.extractLsb' (digestBits * i) digestBits

/-! ### What a SHAKE256 call is read to -/

/-- What a SHAKE256 call is read to: the key derivation to `P` and `SK.prf`, the derivation of a
WOTS+C key to its `v` chain starts, the derivation of a FORS tree to its `2^a` secrets, the
derivation of the surrogates to one per level of the top layer above its kept part. -/
inductive ShakeRead where
  | keys
  | chains
  | leaves
  | surrogates
deriving DecidableEq

/-- The bytes read from a SHAKE256 call: `n + 32` (50), `n v` (648), `n 2^a` (9,216 for the key),
`n (h - b)`, one hash value per level of the top layer above its kept part (234 for the standard
key; `h - b` is the height of the top layer less that of its kept part). -/
def ShakeRead.bytes : ShakeRead → Nat
  | .keys => hashBytes + 32
  | .chains => hashBytes * numChains
  | .leaves => hashBytes * 2 ^ forsHeight
  | .surrogates => hashBytes * (totalHeight - subtreeHeight)

/-- The blocks of 136 bytes (the rate of SHAKE256) that a read covers, `⌈bytes / 136⌉`: 1, 5, 68 and 2
for the standard key. The call costs the Keccak-f permutations of its input and one more per block after the
first. -/
def ShakeRead.blocks (read : ShakeRead) : Nat := (read.bytes - 1) / 136 + 1

/-- A read is at most the longest read. -/
theorem ShakeRead.bytes_le (read : ShakeRead) : read.bytes ≤ shakeBytes := by
  have hn := hashBytes_eq
  have hv := numChains_eq
  cases read
  · simp only [ShakeRead.bytes, shakeBytes, hn, hv]
    have : 36 ≤ max 36 (2 ^ forsHeight) := le_max_left _ _
    omega
  · exact Nat.mul_le_mul_left _ (le_max_left _ _)
  · exact Nat.mul_le_mul_left _ (le_max_right _ _)
  · refine Nat.mul_le_mul_left _ (le_trans ?_ (le_max_left _ _))
    have := Params.topHeight_le
    have := Params.below_le
    omega

/-- The bytes of a SHAKE256 answer that a call reads, the first `read.bytes`: the other bytes are
zero. -/
def shakePrefix (read : ShakeRead) (output : ShakeOutput) : ShakeOutput :=
  BitVec.ofNat shakeOutputBits (output.toNat % 2 ^ (8 * read.bytes))

/-! ### The message digest: `DIGEST_BYTES` bytes from `⌈DIGEST_BYTES / 32⌉` calls

The digest is FIPS 205's `H_msg` output, read in FIPS 205's order (`slh_sign_internal`): `MD` bytes
of FORS leaf indices, then `TB` bytes of the bottom layer's tree, then `LB` bytes of its leaf (21,
then 4, then 1 for the key of `Statements/Security.lean`). `TB + LB ≤ 6` since `h ≤ 34` and
`MD ≤ 26` (`Params.forsBits_le`), so `DIGEST_BYTES ≤ 32` (`indexBytes_le`, `digestBytes_le`,
`Scheme/DigestView.lean`) and the index lies in the first call, the only one. -/

/-- `h_bottom`, the height of the bottom layer: `h` for a one-layer key, `lowerHeight` for a layered
one. The index is the bottom layer's tree, then its leaf, after the `k` leaf indices. -/
def bottomHeight : Nat := layerHeight bottomLayer

/-- `MD = ⌈k a / 8⌉`, the bytes of the `k` leaf indices: the first bytes of the digest. -/
def forsMessageBytes : Nat := (forsTrees * forsHeight + 7) / 8

/-- `TB = ⌈(h - h_bottom) / 8⌉`, the bytes of the bottom layer's tree: the bytes after the `MD`. -/
def treeIndexBytes : Nat := (totalHeight - bottomHeight + 7) / 8

/-- `LB = ⌈h_bottom / 8⌉`, the bytes of the bottom layer's leaf: the last bytes of the digest. -/
def leafIndexBytes : Nat := (bottomHeight + 7) / 8

/-- `DIGEST_BYTES = TB + LB + MD`; the bytes lie in the order `MD`, `TB`, `LB`. -/
def digestBytes : Nat := treeIndexBytes + leafIndexBytes + forsMessageBytes

/-- The digest's length in bits. -/
def messageDigestBits : Nat := 8 * digestBytes

/-- The number of digest calls: `⌈DIGEST_BYTES / 32⌉`, one (`digestCalls_eq_one`). -/
def digestCalls : Nat := (digestBytes + 31) / 32

theorem forsMessageBytes_pos : 0 < forsMessageBytes := by
  have hk := Params.forsTrees_pos
  have ha := Params.forsHeight_ge
  unfold forsMessageBytes
  have : 1 ≤ forsTrees * forsHeight := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem digestCalls_pos : 0 < digestCalls := by
  have := forsMessageBytes_pos
  unfold digestCalls digestBytes
  omega

/-- A digest call. -/
abbrev DigestCall := Fin digestCalls

/-- The first digest call. -/
def firstCall : DigestCall := ⟨0, digestCalls_pos⟩

abbrev MessageDigest := BitVec messageDigestBits

/-- The outputs of the digest calls as one number: byte `j` of call `i` is byte `32 i + j`, the calls
`out_0 || out_1 || ...` in order. -/
def digestValue (outputs : DigestCall → HashOutput) : Nat :=
  ∑ call : DigestCall, (outputs call).toNat * 2 ^ (hashOutputBits * call.val)

/-- The first `DIGEST_BYTES` bytes of the concatenated calls. -/
def truncateMessageDigest (outputs : DigestCall → HashOutput) : MessageDigest :=
  BitVec.ofNat messageDigestBits (digestValue outputs)

/-- The FORS key of an instance: `T_k` of the `k` roots, `n` bytes, which the bottom WOTS+C key signs
like any root. -/
abbrev ForsKey := Digest

/-- `pk = (root, P)`. -/
structure PublicKey where
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

/-- The WOTS+C signature and authentication path. -/
structure LayerSignature (lay : Layer) where
  counter : Counter
  chainValues : ChainIndex → Digest
  path : Fin (layerHeight lay) → Digest
deriving DecidableEq

/-- The opening of one FORS tree: the secret of the selected leaf and its `a` auth nodes. -/
structure TreeOpening where
  secret : Digest
  path : Fin forsHeight → Digest
deriving DecidableEq

/-- The randomizer, the FORS opening, and the WOTS+C signature with its path at every layer:
`n + n k (a + 1) + (4 + n v) d + n h` bytes, `n = hashBytes` (`Layout.signature_size`). -/
structure Signature where
  randomness : Randomness
  fors : FTree → TreeOpening
  layers : (lay : Layer) → LayerSignature lay
deriving DecidableEq

/-- Serialize a bit vector into a fixed number of bytes, least significant byte first. -/
def bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- Serialize a bit vector into a fixed number of bytes, most significant byte first (FIPS 205's
`toByte`): the address words. -/
def bytesBE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  (bytesLE byteCount value).reverse

/-- The address of a hash call, FIPS 205's compressed address `ADRSc` (its Section 11.2): the layer
(counted from the bottom) on one byte, the tree on 8 bytes, the type on one byte, and three words of
4 bytes: the key pair, `word2` (a chain or a tree height) and `word3` (a chain step or a node
index). -/
structure TweakFields where
  layer : BitVec 8
  tree : BitVec 64
  type : BitVec 8
  keypair : BitVec 32
  word2 : BitVec 32
  word3 : BitVec 32
deriving DecidableEq

/-- The 22 address bytes `layer || tree || type || keypair || word2 || word3`: the layer and the type
on one byte, the tree on 8 bytes, every word on 4, each most significant byte first (FIPS 205's
`ADRSc`, §11.2: of the 32-byte `ADRS` of §4.2 the last byte of the layer, the last 8 of the tree and
the last of the type, then the 12 bytes of the words). -/
def fieldBytes (fields : TweakFields) : HashInput :=
  bytesBE 1 fields.layer ++ bytesBE 8 fields.tree ++ bytesBE 1 fields.type ++
    bytesBE 4 fields.keypair ++ bytesBE 4 fields.word2 ++ bytesBE 4 fields.word3

/-- Convert the integer fields of an address outside the hypertree (layer, tree and key pair 0). -/
def globalFields (type word2 word3 : Nat) : TweakFields :=
  ⟨0, 0, BitVec.ofNat 8 type, 0, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

/-- The layer address of layer `lay`: the layers are counted from the bottom on the wire. -/
def layerAddress (lay : Layer) : Nat := numLayers - 1 - lay.val

/-- Convert the integer fields of an address in tree `tree` of layer `lay`. -/
def treeFields (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) : TweakFields :=
  ⟨BitVec.ofNat 8 (layerAddress lay), BitVec.ofNat 64 tree.val, BitVec.ofNat 8 type,
    BitVec.ofNat 32 keypair, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

theorem layerHeight_le (lay : Layer) : layerHeight lay ≤ maxLayerHeight := by
  unfold layerHeight
  split
  · exact le_refl _
  · have h1 := Params.lower_le
    have h2 := Params.numLayers_pos
    unfold maxLayerHeight
    have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

/-! ### FORS addresses -/

/-- `tau_0 = idx >> h_bottom`, the tree of the bottom layer whose WOTS+C key signs the key of
instance `idx`: FIPS 205's split of the index at the bottom layer (`0` for a one-layer key). -/
def instanceTree (index : Index) : TreeIndex :=
  ⟨index.val / 2 ^ layerHeight bottomLayer, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

/-- `e_0 = idx mod 2^h_bottom`, the key pair (leaf) of that tree (`idx` itself for a one-layer key). -/
def instanceKeypair (index : Index) : LeafIndex :=
  ⟨index.val % 2 ^ layerHeight bottomLayer,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (layerHeight_le bottomLayer))⟩

/-- An address of instance `idx`: layer 0 (the bottom layer), tree `tau_0`, key pair `e_0`. -/
def instanceFields (type : Nat) (index : Index) (word2 word3 : Nat) : TweakFields :=
  treeFields type bottomLayer (instanceTree index) (instanceKeypair index) word2 word3

/-- `κ 2^(a - z) + j`, the FORS tree index of node `j` at height `z` of tree `κ` (FIPS 205's
`word3` of a `FORS_TREE` address; a leaf is height 0). -/
def forsTreeIndex (κ : FTree) (height node : Nat) : Nat := κ.val * 2 ^ (forsHeight - height) + node

/-- The verification hash domains. Seed derivation uses `KeygenDomain`. A `forsNode` at `level` is the
node of FORS tree level `level + 1`, the root at `level = a - 1`; `forsRoots` is `T_k`. The digest
calls are not tweakable hashes (`messageDigestInput`). -/
inductive HashDomain where
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (step : ChainStep)
  | leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | node (lay : Layer) (tree : TreeIndex) (level : Nat) (nodeIdx : Nat)
  | encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf)
  | forsNode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf)
  | forsRoots (index : Index)
deriving DecidableEq

/-- The address of a hash domain (FIPS 205 numbering):
* `WOTS_HASH = 0`, a chain step: key pair the leaf, `word2` the chain, `word3` the step (the position
  it leaves, `0 .. 2^w - 2`);
* `WOTS_PK = 1`, a one-time leaf: key pair the leaf;
* `TREE = 2`, a node of a layer's tree: `word2` its level (`1 ..`), `word3` its index;
* `FORS_TREE = 3`, a FORS leaf (height 0) or node: `word2` the height `z`, `word3` the tree index
  `κ 2^(a - z) + j`;
* `FORS_ROOTS = 4`, `T_k`;
* `WOTS_ENC = 7`, the WOTS+C encoding: key pair the leaf.
A hash of the hypertree carries its layer and its tree; a FORS hash carries the instance
(`instanceFields`). -/
def hashDomainFields : HashDomain → TweakFields
  | .chain lay tree leaf chainIdx step => treeFields 0 lay tree leaf chainIdx step
  | .leaf lay tree leaf => treeFields 1 lay tree leaf 0 0
  | .node lay tree level nodeIdx => treeFields 2 lay tree 0 level nodeIdx
  | .encoding lay tree leaf => treeFields 7 lay tree leaf 0 0
  | .forsLeaf index κ leaf => instanceFields 3 index 0 (forsTreeIndex κ 0 leaf.val)
  | .forsNode index κ level node =>
      instanceFields 3 index (level.val + 1) (forsTreeIndex κ (level.val + 1) node.val)
  | .forsRoots index => instanceFields 4 index 0 0

/-- The exact 22 address bytes of a hash domain. -/
def tweakBytes (domain : HashDomain) : HashInput :=
  fieldBytes (hashDomainFields domain)

/-- The random-oracle input `P || ADRS || payload` of every tweakable hash call. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (message : HashInput) : HashInput :=
  bytesLE hashBytes parameter ++ tweakBytes domain ++ message

/-! ### The tag, the randomizer and the digest: the inputs without an address -/

/-- The scheme's tag, the 11 ASCII bytes of `leanSPHINCS`: the first bytes of `T` in the key
derivation (`keyTag`) and of the message's context (`messageContext`). -/
def seedTag : HashInput := [108, 101, 97, 110, 83, 80, 72, 73, 78, 67, 83]

/-- The context of a message, the 40 ASCII bytes of `leanSPHINCS:n18:h6.6.22:k18a9:w16v36T340`: the
tag, then the parameter set (`n = 18` bytes; layers of heights 6, 6 and 22; FORS with `k = 18` trees
of height `a = 9`; WOTS+C with `w = 16`, `v = 36` chains and target sum `T = 340`). -/
def messageContext : HashInput :=
  seedTag ++ [58, 110, 49, 56, 58, 104, 54, 46, 54, 46, 50, 50, 58, 107, 49, 56, 97, 57, 58,
    119, 49, 54, 118, 51, 54, 84, 51, 52, 48]

/-- `M' = 0x00 || len(ctx) || ctx || m`, pure SLH-DSA's framing of the message (FIPS 205 Algorithms
22 and 24) with `messageContext` as the context: 2 + 40 + 36 = 78 bytes. -/
def framedMessage (message : Message) : HashInput :=
  [0, 40] ++ messageContext ++ bytesLE 36 message

/-- `SK.prf || P || M'` (`n + 110` bytes): the randomizer of a message, FIPS 205's `PRF_msg` with
`opt_rand = P`. -/
def randomizerHashInput (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) : HashInput :=
  bytesLE 32 prf ++ bytesLE hashBytes parameter ++ framedMessage message

/-- `R || P || root || M'` (`3 n + 78` bytes, 132 at 18 bytes): the input of the message digest,
FIPS 205's `H_msg`, with the framing `M'` of the randomizer. The randomizer `R` is an integer below
`2^(8 n)`, serialized on `n` bytes most significant byte first. -/
def messageDigestInput (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : HashInput :=
  bytesBE hashBytes randomness ++ bytesLE hashBytes parameter ++ bytesLE hashBytes root ++
    framedMessage message

theorem two_pow_forsHeight : 2 ^ forsHeight = 2 * 2 ^ (forsHeight - 1) := by
  have := Params.forsHeight_ge
  rw [← pow_succ']
  congr 1
  omega

/-- The seed derivations (FIPS 205's `PRF`). `ots` and `fors` are SHAKE256 calls: `ots` gives the
starts of the `v` chains of the one-time key at a leaf, and `fors` the secrets of the `2^a` leaves of
tree `κ` of instance `idx` (`secretOf`); `surrogates` is the SHAKE256 call that gives the surrogate
siblings of the pruned top layer, one per level; `keys` is the key derivation. Every one is a
SHAKE256 call: the seed never enters Keccak-256. -/
inductive KeygenDomain where
  | ots (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | fors (index : Index) (κ : FTree)
  | surrogates
  | keys
deriving DecidableEq

/-- The addresses of the seed derivations: `WOTS_PRF = 5` (key pair the leaf, `word2` and `word3`
0), `FORS_PRF = 6` (the instance, `word3` the tree index of the first leaf of the tree, `κ 2^a`),
`SURROGATE = 8` (the top layer, tree 0, every other field 0), `KEYS = 9` (the key derivation: every
other field 0). -/
def keygenDomainFields : KeygenDomain → TweakFields
  | .ots lay tree leaf => treeFields 5 lay tree leaf 0 0
  | .fors index κ => instanceFields 6 index 0 (forsTreeIndex κ 0 0)
  | .surrogates => treeFields 8 topLayer ⟨0, Nat.two_pow_pos _⟩ 0 0 0
  | .keys => globalFields 9 0 0

/-- `P || ADRS || S`, FIPS 205's `PRF(PK.seed, SK.seed, ADRS)` (`n + 54` bytes). -/
def keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : HashInput :=
  bytesLE hashBytes parameter ++ fieldBytes (keygenDomainFields domain) ++ bytesLE 32 seed

/-! ### The target-sum code

`v` digits of `w` bits, read from the 32-byte output of the encoding hash before any truncation: its
first `v w` bits, the most significant digit first (`outputEncoding`; FIPS 205's `base_2b` on the whole
output). They cover the `digestBits` bits of a hash value exactly, `v w = 144`. The code is the
words of digit sum `T`. -/

namespace TargetSum

/-- The digit sum of a word. -/
def sum (x : Encoding) : Nat := ∑ i, (x i).val

/-- Membership in the code `C`: digit sum `T`. -/
def Valid (x : Encoding) : Prop := sum x = targetSum

instance : DecidablePred Valid :=
  fun x => inferInstanceAs (Decidable (sum x = targetSum))

/-- The 32 bytes of a hash output read as one big-endian number: byte `j` of the output (bits
`8 j .. 8 j + 7` of the little-endian bit vector) has the weight `256^(31 - j)`. -/
def outputValue (output : HashOutput) : Nat :=
  ∑ j ∈ Finset.range 32, (output.toNat / 256 ^ j % 256) * 256 ^ (31 - j)

/-- `x_i`, the digits of a hash output: its first `v w` bits, before any truncation, cut into `v`
digits of `w` bits, the most significant digit first. With `X` the 32 bytes as a big-endian number,
digit `i` is `(X >> (256 - w (i + 1))) mod 2^w`: `v w = 144` bits, the 18 bytes of a hash value, 36
digits of four bits. -/
def outputEncoding (output : HashOutput) : Encoding :=
  fun i => ⟨outputValue output / 2 ^ (256 - winternitzBits * (i.val + 1)) % chainLength,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- A hash output decodes exactly when its `v` digits reach the target sum. -/
def decodeOutput (output : HashOutput) : Option Encoding :=
  if Valid (outputEncoding output) then some (outputEncoding output) else none

end TargetSum

/-! ## The algorithms

`Concrete` contains the hash and verification routines; `Seeded` contains key generation and
signing. Hashing routines work in any monad with access to `HashSpec`. -/

/-- A Keccak-256 query takes an arbitrary byte string and returns 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- A SHAKE256 query takes an arbitrary byte string and returns the bytes of the longest read
(`shakeBytes`, 9,216 for the key): a second random oracle, independent of Keccak-256. -/
abbrev ShakeSpec := HashInput →ₒ ShakeOutput

/-- The two hash functions of the scheme: Keccak-256 and SHAKE256. -/
abbrev HashesSpec := HashSpec + ShakeSpec

/-- **A SHAKE256 call of the scheme**: an input and what the call is read to. Its answer is the
bytes read, the first `read.bytes` bytes of SHAKE256 of the input (the other bytes of the answer
are zero). The signer's algorithms make these calls (`deriveSecrets`); with the SHAKE256 oracle a
call is the prefix it reads of the oracle's answer (`shakeCallOfOracle`), and over the permutation
it is SHAKE256 read to that length (`Scheme/OverPermutation.lean`). -/
abbrev ShakeCallSpec := (HashInput × ShakeRead) →ₒ ShakeOutput

/-- The hash calls of the scheme's algorithms: Keccak-256 and SHAKE256 read to a length. -/
abbrev SchemeHashSpec := HashSpec + ShakeCallSpec

/-- A SHAKE256 call where SHAKE256 is an oracle with answers of the longest read: the oracle's
answer, cut to the bytes that the call reads. -/
instance shakeCallOfOracle {m : Type → Type} [Functor m] [HasQuery ShakeSpec m] :
    HasQuery ShakeCallSpec m where
  query call := shakePrefix call.2 <$> HasQuery.query (spec := ShakeSpec) (m := m) call.1

namespace Concrete

/-- Run the `n` computations in index order and collect their results. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return Fin.cases head tail

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One query to the random oracle `H`. -/
def oracleHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, tw, M) = Truncate_n(H(P || tw || M))`. -/
def tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    m Digest := do
  let output ← oracleHash (tweakableHashInput parameter domain payload)
  return truncateHash output

/-! ### The index -/

/-- `tau`, the tree of layer `lay` on the path of `idx`: the bits above the layer. -/
def treeIndexAt (index : Index) (lay : Layer) : TreeIndex :=
  ⟨index.val / 2 ^ (heightBelow lay + layerHeight lay),
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

/-- The tree below the leaf `leaf` of tree `tree` of layer `lay` (the tree that leaf's key signs the
root of), or at the bottom layer the FORS instance it signs the key of: `tree · 2^h_lay + leaf`. -/
def childTree (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : TreeIndex :=
  ⟨(tree.val * 2 ^ layerHeight lay + leaf.val) % 2 ^ totalHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `e`, the leaf of that tree on the path of `idx`: the layer's bits of the index. -/
def leafIndexAt (index : Index) (lay : Layer) : LeafIndex :=
  ⟨index.val / 2 ^ heightBelow lay % 2 ^ layerHeight lay,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (layerHeight_le lay))⟩

/-! ### The one-time signature -/

/-- A node index at level `0` read as a leaf index. -/
def leafOfNat (value : Nat) : LeafIndex :=
  ⟨value % 2 ^ maxLayerHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `steps` chain steps from position `start`: the step onto position `start + steps + 1` carries
step `start + steps` (`chain_tweak` with `to = start + steps + 1`). -/
def chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) : Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← chainWalk parameter lay tree leaf chainIdx start steps value
      if hstep : start + steps < chainLength - 1 then
        tweakableHash parameter (.chain lay tree leaf chainIdx ⟨start + steps, hstep⟩)
          (bytesLE hashBytes previous)
      else
        pure 0

/-- The verifier's half of a chain: walk the remaining `2^w - 1 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (digit : Digit) (value : Digest) : m Digest :=
  chainWalk parameter lay tree leaf chainIdx digit.val (chainLength - 1 - digit.val) value

/-- `pk_0 || ... || pk_{v-1}`. -/
def leafPayload (endpoints : ChainIndex → Digest) : HashInput :=
  (List.ofFn endpoints).flatMap (bytesLE hashBytes)

/-- The one-time leaf: the hash of the `v` chain ends (`wots_leaf_hash`). -/
def leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash parameter (.leaf lay tree leaf) (leafPayload endpoints)

/-- The two children of a Merkle node. -/
def nodePayload (left right : Digest) : HashInput :=
  bytesLE hashBytes left ++ bytesLE hashBytes right

/-- `root_0 || ... || root_{k-1}`, what `T_k` hashes: the roots of the `k` FORS trees. -/
def rootsPayload (roots : FTree → Digest) : HashInput :=
  (List.ofFn roots).flatMap (bytesLE hashBytes)

/-- The message a layer's WOTS+C key signs, as bytes: the `n`-byte FORS key at the bottom layer, the
`n`-byte root of the tree below at a layer above. -/
def rootPayload (root : Digest) : HashInput := bytesLE hashBytes root

/-- `Enc(P, e, M, c)`: hash the message, then the counter (big-endian), under the leaf's encoding
tweak, and decode the 32-byte output: the digits are read before any truncation (`outputEncoding`).
There is no message hash: the counter falls in the last block of this one
(`P || ADRS || M || BE32(c)`, `2 n + 26` bytes, at every layer). -/
def encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) : m (Option Encoding) := do
  let output ← oracleHash (tweakableHashInput parameter (.encoding lay tree leaf)
    (message ++ bytesBE 4 counter))
  return TargetSum.decodeOutput output

/-- `Ots.leaf` (`wots_recover`): the verifier's leaf, or nothing if the counter does not encode the message. -/
def otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (values : ChainIndex → Digest) : m (Option Digest) := do
  let some encoding ← encode parameter lay tree leaf message counter | return none
  let endpoints ← sequenceFin fun chainIdx =>
    recoverChain parameter lay tree leaf chainIdx (encoding chainIdx) (values chainIdx)
  let value ← leafHash parameter lay tree leaf endpoints
  return some value

/-! ### The tree -/

/-- `Tree.fold` (`tree_fold`): fold a leaf and a path into the root. -/
def treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : Nat → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← treeFold parameter lay tree leaf path levels value
      let sibling := path levels
      let nodeIdx := leaf.val / 2 ^ (levels + 1)
      if leaf.val.testBit levels then
        tweakableHash parameter (.node lay tree (levels + 1) nodeIdx) (nodePayload sibling current)
      else
        tweakableHash parameter (.node lay tree (levels + 1) nodeIdx) (nodePayload current sibling)

/-! ### FORS -/

/-- A FORS leaf: the hash of its secret. -/
def forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) : m Digest :=
  tweakableHash parameter (.forsLeaf index κ leaf) (bytesLE hashBytes secret)

/-- Fold a FORS leaf and a path over `levels` levels. -/
def forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← forsFold parameter index κ leaf path levels value
      if hlevel : levels < forsHeight then
        let sibling := path ⟨levels, hlevel⟩
        let node : FLeaf := ⟨leaf.val / 2 ^ (levels + 1),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩
        if leaf.val.testBit levels then
          tweakableHash parameter (.forsNode index κ ⟨levels, hlevel⟩ node) (nodePayload sibling current)
        else
          tweakableHash parameter (.forsNode index κ ⟨levels, hlevel⟩ node) (nodePayload current sibling)
      else
        pure 0

/-- The root's level as a `forsNode` level (`a - 1`: tree level `a`). -/
def rootLevel : FLevel := ⟨forsHeight - 1, by have := Params.forsHeight_ge; omega⟩

/-- The root of a FORS tree that an opening reaches: the leaf hash of the secret, folded through
all `a` auth nodes. -/
def treeRecover (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (opening : TreeOpening) : m Digest := do
  let value ← forsLeafHash parameter index κ leaf opening.secret
  forsFold parameter index κ leaf opening.path forsHeight value

/-- `T_k`: the FORS key of instance `idx`, the hash of its `k` roots (`FORS_ROOTS`). -/
def forsRootsHash (parameter : PublicParameter) (index : Index) (roots : FTree → Digest) : m ForsKey :=
  tweakableHash parameter (.forsRoots index) (rootsPayload roots)

/-- `Fts.recover` (FIPS 205's `fors_pkFromSig`): the FORS key an opening reaches, `T_k` of the `k`
roots it reaches. -/
def forsRecover (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) : m ForsKey := do
  let roots ← sequenceFin fun κ => treeRecover parameter index κ (leaves κ) (opening κ)
  forsRootsHash parameter index roots

/-! ### The message digest -/

/-- The untruncated digest call, `H(R || P || root || M')`. -/
def messageDigestCall (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : m HashOutput :=
  oracleHash (messageDigestInput parameter root message randomness)

/-- `Digest(R, P, root, m)` (`H_msg`): the call, cut to `DIGEST_BYTES` bytes (`digestCalls` is one,
`Params.forsBits_le`). -/
def messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : m MessageDigest := do
  let outputs ← sequenceFin fun (_ : DigestCall) => messageDigestCall parameter root message randomness
  return truncateMessageDigest outputs

/-- Byte `i` of the digest. -/
def digestByte (digest : MessageDigest) (i : Nat) : Nat := digest.toNat / 2 ^ (8 * i) % 256

/-- The big-endian integer of the `count` digest bytes from byte `start` (FIPS 205's `toInt`): byte
`start + count - 1 - i` is its digit `i` in base 256. -/
def digestInt (digest : MessageDigest) (start count : Nat) : Nat :=
  ∑ i : Fin count, digestByte digest (start + (count - 1 - i.val)) * 256 ^ i.val

/-- The leaf indices of a digest (FIPS 205's `base_2b(md, a, k)`, `md` the first `MD` bytes): the leaf
of tree `κ` is bits `a κ .. a κ + a - 1` of the digest, most significant bit first (bit `8 i + j` is
bit `7 - j` of byte `i`; the last `8 MD - k a` bits of the `MD` bytes are not read). -/
def digestLeaves (digest : MessageDigest) : FTree → FLeaf := fun κ =>
  ⟨digestInt digest 0 forsMessageBytes /
      2 ^ (8 * forsMessageBytes - forsHeight * (κ.val + 1)) % 2 ^ forsHeight,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The bottom layer's tree (FIPS 205's `idx_tree`): the `TB` bytes after the `MD`, a big-endian
integer cut to `h - h_bottom` bits. -/
def digestTree (digest : MessageDigest) : Nat :=
  digestInt digest forsMessageBytes treeIndexBytes % 2 ^ (totalHeight - bottomHeight)

/-- The bottom layer's leaf (FIPS 205's `idx_leaf`): the `LB` bytes after the tree, the last of the
digest, a big-endian integer cut to `h_bottom` bits. -/
def digestKeypair (digest : MessageDigest) : Nat :=
  digestInt digest (forsMessageBytes + treeIndexBytes) leafIndexBytes % 2 ^ bottomHeight

theorem bottomHeight_le : bottomHeight ≤ totalHeight :=
  (layerHeight_le bottomLayer).trans (Nat.sub_le _ _)

/-- `idx = tree · 2^h_bottom + leaf` (FIPS 205's split of the index). -/
def digestIndex (digest : MessageDigest) : Index :=
  ⟨digestTree digest * 2 ^ bottomHeight + digestKeypair digest, by
    have ht : digestTree digest < 2 ^ (totalHeight - bottomHeight) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hk : digestKeypair digest < 2 ^ bottomHeight := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsplit : (2 : Nat) ^ totalHeight = 2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight := by
      rw [← pow_add, Nat.sub_add_cancel bottomHeight_le]
    rw [hsplit]
    calc digestTree digest * 2 ^ bottomHeight + digestKeypair digest
        < digestTree digest * 2 ^ bottomHeight + 2 ^ bottomHeight := by omega
      _ = (digestTree digest + 1) * 2 ^ bottomHeight := by ring
      _ ≤ 2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)⟩

/-- The index the first digest call selects, its `TB + LB` bytes after the first `MD`: the index of
every digest whose first call it is (`digestIndex_truncate`; the digest is the first `DIGEST_BYTES ≤ 32`
bytes of that call). -/
def blockIndex (first : HashOutput) : Index :=
  digestIndex (BitVec.ofNat messageDigestBits first.toNat)

/-! ### Verification -/

/-- Read a layer's path, returning zero outside its height. -/
def signaturePath (signature : Signature) (lay : Layer) (level : Nat) : Digest :=
  if hlevel : level < layerHeight lay then (signature.layers lay).path ⟨level, hlevel⟩ else 0

/-- The walk up the layers: `remaining + 1` enters at layer `remaining`, whose WOTS+C key signs
`message` (the FORS key at the bottom layer, the root of the tree below above it, `n` bytes each); the
fold of the top layer is the value compared against the public root. -/
def verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    Nat → HashInput → m (Option Digest)
  | 0, _ => pure none
  | remaining + 1, message => do
      if hlayer : remaining < numLayers then
        let lay : Layer := ⟨remaining, hlayer⟩
        let tree := treeIndexAt index lay
        let leaf := leafIndexAt index lay
        let part := signature.layers lay
        let some value ← otsLeaf parameter lay tree leaf message part.counter part.chainValues
          | return none
        let root ← treeFold parameter lay tree leaf (signaturePath signature lay) (layerHeight lay) value
        if remaining = 0 then
          return some root
        else
          verifyLayers parameter index signature remaining (rootPayload root)
      else
        pure none

/-- `Ver(pk, m, sigma)`: recompute the digest, recover the FORS key (the `k` roots and `T_k`), walk the
layers (recover the one-time leaf, fold the path) and compare with the root. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool := do
  let digest ← messageDigest publicKey.parameter publicKey.root message signature.randomness
  let index := digestIndex digest
  let forsKey ← forsRecover publicKey.parameter index (digestLeaves digest) signature.fors
  let some root ← verifyLayers publicKey.parameter index signature numLayers (rootPayload forsKey)
    | return false
  return decide (root = publicKey.root)

/-! ### Signing -/

/-- The top layer holds one tree, at index `0`. -/
def rootTree : TreeIndex := ⟨0, Nat.two_pow_pos _⟩

/-- Run the `n` computations from index `0` up, stopping on the first failure. -/
def sequenceDep : {n : Nat} → {α : Fin n → Type} →
    ((i : Fin n) → m (Option (α i))) → m (Option ((i : Fin n) → α i))
  | 0, _, _ => pure (some fun i => Fin.elim0 i)
  | _ + 1, α, computation => do
      let some head ← computation 0 | return none
      let some tail ← sequenceDep (α := fun i => α i.succ) fun i => computation i.succ | return none
      return some (Fin.cases head tail)

/-- Run the layers from the top down, stopping on failure. -/
def sequenceLayers {α : Layer → Type}
    (computation : (lay : Layer) → m (Option (α lay))) : m (Option ((lay : Layer) → α lay)) :=
  sequenceDep computation

attribute [irreducible] verify

end Concrete

/-! ### Pruning -/

section Pruning

/-- The kept instances are the first `2^b`, `idx < 2^b`: the instance's leaf of the top layer
(`idx >> heightBelow topLayer`) is among the first `2^(b - heightBelow topLayer)`, the kept subtree of
the top layer (`XmssTree::contains`). -/
def Landed (index : Index) : Prop :=
  index.val / 2 ^ subtreeHeight = 0

instance (index : Index) : Decidable (Landed index) :=
  inferInstanceAs (Decidable (index.val / 2 ^ subtreeHeight = 0))

/-- The height of the kept part of a layer's tree: `b - heightBelow topLayer` at the top layer, the
whole tree below it. The kept part is the first subtree of that height: node `0` of level
`keptHeight`. -/
def keptHeight (lay : Layer) : Nat := if lay.val = 0 then subtreeHeight - heightBelow lay else layerHeight lay

end Pruning

/-- One derivation of secrets: SHAKE256 over `P || ADRS || S`, read to `read.bytes` bytes. The starts
of the `v` chains of a one-time key, the secrets of the `2^a` leaves of a FORS tree, or the
surrogates of the top layer, are its parts of `n` bytes, in order (`secretOf`). -/
def deriveSecrets {m : Type → Type} [HasQuery ShakeCallSpec m] (read : ShakeRead)
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) : m ShakeOutput :=
  HasQuery.query (spec := ShakeCallSpec) (m := m) (keygenHashInput parameter domain seed, read)

/-- `T`, in the place of `P` in the key derivation, binds the pruning profile of the key. Its `n = 18`
bytes, little-endian as `P`'s, are the tag `leanSPHINCS` (bytes 0 to 10), six zero bytes (bytes 11 to
16), then one byte, the height of the kept subtree of the top layer (byte 17: `keptHeight topLayer`,
at most 32; 9 for the standard users, 22 for the automated users). Two keys that keep subtrees of different
heights have different `T`: one seed gives them different `P`, `SK.prf` and secrets. -/
def keyTag : PublicParameter :=
  BitVec.ofNat publicParameterBits (0x53434e494850536e61656c + 2 ^ 136 * keptHeight topLayer)

/-- The key derivation: SHAKE256 over `T || ADRS || S` (`T = keyTag`, with the kept height of the top
layer as its last byte; `ADRS` of type `KEYS = 9`, every other field 0), `n + 54` bytes, read to
`n + 32` bytes (50). -/
def deriveKeys {m : Type → Type} [HasQuery ShakeCallSpec m] (seed : MasterSeed) : m ShakeOutput :=
  deriveSecrets .keys keyTag .keys seed

/-- `P`, the first `n` bytes of the key derivation: the public parameter (FIPS 205's `PK.seed`). -/
def keyParameter (keys : ShakeOutput) : PublicParameter := keys.extractLsb' 0 publicParameterBits

/-- `SK.prf`, the 32 bytes after `P` of the key derivation (bytes 18 to 49): the secret key of the
randomizer. -/
def keyPrf (keys : ShakeOutput) : HashOutput := keys.extractLsb' digestBits hashOutputBits

/-- The first `n` bytes of a hash output read as a big-endian integer (FIPS 205's `toInt`): the top
`8 n` bits of the number of the output (`TargetSum.outputValue`), byte `j` of the output with the
weight `256^(n - 1 - j)`. Its `n` bytes, most significant first (`bytesBE`), are the first `n` bytes
of the output. -/
def truncateHashBE (output : HashOutput) : Digest :=
  BitVec.ofNat digestBits (TargetSum.outputValue output / 2 ^ (hashOutputBits - digestBits))

/-- One hash per message, `PRF_msg(SK.prf, P, M')`, its first `n` bytes read as a big-endian integer
(FIPS 205's deterministic `PRF_msg`, the output truncated as the tweakable hash's): the base
randomizer `R0`. The other `32 - n` bytes of the output are not read. -/
def deriveRandomizer {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) : m Randomness := do
  return truncateHashBE (← Concrete.oracleHash (randomizerHashInput prf parameter message))

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

namespace Seeded

open Concrete

/-- The seed `S` (FIPS 205's `SK.seed`), with what key generation derives from it: the public
parameter, the root and `SK.prf`. -/
structure SecretKey where
  seed : MasterSeed
  parameter : PublicParameter
  root : Digest
  prf : HashOutput

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- `wots_secrets`: the starts of the `v` chains of the one-time key at a leaf, from one SHAKE256
call read to `n v` bytes: chain `c` starts at its bytes `n c .. n c + n - 1`. -/
def otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) : m (ChainIndex → Digest) := do
  let output ← deriveSecrets .chains parameter (.ots lay tree leaf) seed
  return fun chainIdx => secretOf chainIdx.val output

def oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) : m (ChainIndex → Digest) := do
  let secrets ← otsSecrets parameter lay tree leaf seed
  sequenceFin fun chainIdx =>
    chainWalk parameter lay tree leaf chainIdx 0 (chainLength - 1) (secrets chainIdx)

def otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (message : HashInput) :
    Nat → Nat → m (Option (Counter × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, counter => do
      match ← encode parameter lay tree leaf message (BitVec.ofNat counterBits counter) with
      | some encoding => do
          let secrets ← otsSecrets parameter lay tree leaf seed
          let values ← sequenceFin fun chainIdx =>
            chainWalk parameter lay tree leaf chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
          return some (BitVec.ofNat counterBits counter, values)
      | none => otsSignFrom parameter lay tree leaf seed message attempts (counter + 1)

/-- `wots_sign`: the least admissible counter, then the opened chain values. -/
def otsSign (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (message : HashInput) :
    m (Option (Counter × (ChainIndex → Digest))) :=
  otsSignFrom parameter lay tree leaf seed message encodingAttemptLimit 0

/-- A node of the tree, computed from the one-time keys below it. -/
def treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Nat → Nat → m Digest
  | 0, nodeIdx => do
      let leaf := leafOfNat nodeIdx
      let endpoints ← oneTimePublicKey parameter lay tree leaf seed
      leafHash parameter lay tree leaf endpoints
  | level + 1, nodeIdx => do
      let left ← treeNode parameter lay tree seed level (2 * nodeIdx)
      let right ← treeNode parameter lay tree seed level (2 * nodeIdx + 1)
      tweakableHash parameter (.node lay tree (level + 1) nodeIdx) (nodePayload left right)

/-- The surrogate siblings of a layer's tree above its kept part, by level: one SHAKE256 call
(`SURROGATE`), read to `n (t - k)` bytes, `t` the height of the top layer and `k = keptHeight` that
of its kept part, whose bytes `n j .. n j + n - 1` are the surrogate at level `k + j`.
A layer that is whole (every layer below the top one, and the top layer of a key that keeps all its
leaves) has no surrogate and makes no call. -/
def surrogates (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) : m (Nat → Digest) :=
  if keptHeight lay < layerHeight lay then do
    let output ← deriveSecrets .surrogates parameter .surrogates seed
    return fun level => secretOf (level - keptHeight lay) output
  else
    pure fun _ => 0

omit [HasQuery ShakeCallSpec m] in
/-- The node at level `k + steps` above the kept part (`k = keptHeight lay`), node `0` of its level:
the kept part's root folded with the first `steps` surrogates (`sibling`, by level), each the right
sibling (`XmssTree::from_leaves`). -/
def spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (sibling : Nat → Digest) (keptRoot : Digest) : Nat → m Digest
  | 0 => pure keptRoot
  | steps + 1 => do
      let below ← spineNode parameter lay tree sibling keptRoot steps
      tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) 0)
        (nodePayload below (sibling (keptHeight lay + steps)))

/-- The root of a layer's tree: its surrogates (one SHAKE256 call, at the pruned top layer only),
the root of its kept part, then the spine's top (the whole tree's root below the top layer). -/
def treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : m Digest := do
  let sibling ← surrogates parameter seed lay
  let keptRoot ← treeNode parameter lay tree seed (keptHeight lay) 0
  spineNode parameter lay tree sibling keptRoot (layerHeight lay - keptHeight lay)

/-- The authentication path of a kept leaf (`XmssTree::path`): nodes of the kept part below level
`keptHeight`, surrogates from that level on (one SHAKE256 call, at the pruned top layer only). -/
def treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) : m (Fin (layerHeight lay) → Digest) := do
  let sibling ← surrogates parameter seed lay
  sequenceFin fun level =>
    if level.val < keptHeight lay then
      treeNode parameter lay tree seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
    else
      pure (sibling level.val)

end Seeded

namespace Seeded

open Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- The secrets of the `2^a` leaves of one FORS tree (FIPS 205's `fors_skGen`), from one SHAKE256
call read to `n 2^a` bytes: the secret of leaf `j` is its bytes `n j .. n j + n - 1`. -/
def forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree)
    (seed : MasterSeed) : m (FLeaf → Digest) := do
  let output ← deriveSecrets .leaves parameter (.fors index κ) seed
  return fun leaf => secretOf leaf.val output

omit [HasQuery ShakeCallSpec m] in
/-- A node of a FORS tree at tree level `level` over the secrets of its leaves (FIPS 205's
`fors_node`): a leaf hashes its secret, a node its two children. -/
def forsNode (parameter : PublicParameter) (index : Index) (κ : FTree) (secrets : FLeaf → Digest) :
    Nat → Nat → m Digest
  | 0, node =>
      let leaf : FLeaf := ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      forsLeafHash parameter index κ leaf (secrets leaf)
  | level + 1, node => do
      let left ← forsNode parameter index κ secrets level (2 * node)
      let right ← forsNode parameter index κ secrets level (2 * node + 1)
      if hlevel : level < forsHeight then
        tweakableHash parameter (.forsNode index κ ⟨level, hlevel⟩
          ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) (nodePayload left right)
      else
        pure 0

/-- The root of one FORS tree: its secrets, then its nodes up to the root. -/
def forsRoot (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    m Digest := do
  let secrets ← forsSecrets parameter index κ seed
  forsNode parameter index κ secrets forsHeight 0

/-- The FORS key of instance `idx` (FIPS 205's `fors_pkGen`): the root of every tree, then `T_k`. -/
def forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) : m ForsKey := do
  let roots ← sequenceFin fun κ => forsRoot parameter index κ seed
  forsRootsHash parameter index roots

/-- The opening of one tree at a leaf (FIPS 205's `fors_sign`): the secrets of the tree, then the
secret of the leaf and the sibling at every height `0 .. a - 1`, the last one the other child of the
root. -/
def treeOpen (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) : m TreeOpening := do
  let secrets ← forsSecrets parameter index κ seed
  let path ← sequenceFin fun level : Fin forsHeight =>
    forsNode parameter index κ secrets level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
  return ⟨secrets leaf, path⟩

/-- `Fts.sign`: the opening of every tree. -/
def forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) : m (FTree → TreeOpening) :=
  sequenceFin fun κ => treeOpen parameter index κ (leaves κ) seed

/-- `Gen` from the seed `S`: derive the public parameter and `SK.prf` (one SHAKE256 call), then build
the root of the top layer. -/
def keygenFromSeed (seed : MasterSeed) : m (PublicKey × SecretKey) := do
  let keys ← deriveKeys seed
  let parameter := keyParameter keys
  let prf := keyPrf keys
  let root ← treeRoot parameter topLayer rootTree seed
  return (⟨root, parameter⟩, ⟨seed, parameter, root, prf⟩)

/-- One grinding attempt: the digest call of the randomizer, which holds the index, and the index if it
lands. -/
def signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    m (Option Index) := do
  let first ← messageDigestCall secretKey.parameter secretKey.root message randomness
  if Landed (blockIndex first) then
    return some (blockIndex first)
  else
    return none

/-- What the WOTS+C key at leaf `leaf` of tree `tree` of layer `lay` signs: the root of the tree
below it, or the FORS key of its instance at the bottom layer. -/
def keyMessage (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) : m HashInput :=
  if hbelow : lay.val + 1 < numLayers then do
    let root ← treeRoot parameter ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf) seed
    return rootPayload root
  else do
    let key ← forsKey parameter (childTree lay tree leaf) seed
    return rootPayload key

/-- What the WOTS+C key of layer `lay` on the path of `idx` signs. -/
def layerMessage (secretKey : SecretKey) (index : Index) (lay : Layer) : m HashInput :=
  keyMessage secretKey.parameter secretKey.seed lay (treeIndexAt index lay)
    (leafIndexAt index lay)

def signLayer (secretKey : SecretKey) (index : Index) (lay : Layer) : m (Option (LayerSignature lay)) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let message ← layerMessage secretKey index lay
  let some (counter, values) ← otsSign secretKey.parameter lay tree leaf secretKey.seed message
    | return none
  let path ← treePath secretKey.parameter lay tree secretKey.seed leaf
  return some ⟨counter, values, path⟩

/-- Try `randomness, randomness + 1, randomness + 2, ...` (the `n` bytes of a randomizer read as a
big-endian integer, the sum taken modulo `2^(8 n)`: adding one carries from the last byte towards
the first), stopping at the first that lands in the kept subtree. -/
def signDigestLoop (secretKey : SecretKey) (message : Message) : Nat → Randomness →
    m (Option (Randomness × Index))
  | 0, _ => pure none
  | attempts + 1, randomness => do
      match ← signAttempt secretKey message randomness with
      | some index => return some (randomness, index)
      | none => signDigestLoop secretKey message attempts (randomness + 1)

/-- `Sign`: derive the randomizer base `R0` of the message (one hash of `SK.prf`, its first `n` bytes
as a big-endian integer), scan `R0, R0 + 1, R0 + 2, ...` into the kept subtree (a key that keeps every
index signs with `R0`),
compute the digest, open FORS, and at every layer sign the message of the layer below (the FORS key at
the bottom) with WOTS+C and attach the path. -/
def sign (secretKey : SecretKey) (message : Message) : m (Option Signature) := do
  let base ← deriveRandomizer secretKey.prf secretKey.parameter message
  let some (randomness, _) ← signDigestLoop secretKey message digestAttemptLimit base
    | return none
  let digest ← messageDigest secretKey.parameter secretKey.root message randomness
  let index := digestIndex digest
  let opening ← forsOpen secretKey.parameter index (digestLeaves digest) secretKey.seed
  let some layers ← sequenceLayers (fun lay => signLayer secretKey index lay) | return none
  return some ⟨randomness, opening, layers⟩

end Seeded

/-! ### The key

The constructor accepts the key of `Statements/Security.lean` with each of its kept subtrees. -/

example : Params := Params.hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 1)
example : Params := Params.hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1)

end leanSphincs
