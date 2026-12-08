import Tests.Vectors
import Proof.Generic.OverPermutation

/-!
# The hash calls of the scheme, on fixed inputs

Every hash of the scheme for the standard users' key, on `P = 00 01 … 11` and `S = 80 81 … 9f`: the
four SHAKE256 derivations (72-byte inputs `P ‖ ADRS ‖ S`, `T` in the place of `P` for the key
derivation), the tweakable hashes of every address type, the two Keccak-256 inputs without an address
and the fields of the digest. `ADRS` is
`layer (1) ‖ tree (8) ‖ type (1) ‖ key pair (4) ‖ word2 (4) ‖ word3 (4)`, big-endian, written
`A(layer, tree, type, key pair, word2, word3)`. The expected values are computed outside Lean:
SHAKE256 by Python's `hashlib.shake_256`, Keccak-256 by a second implementation.
-/

namespace Tests.Derivations

open leanSphincs leanSphincs.Keccak

/-- The standard users' key (its signature limit plays no part here). -/
local instance : Params :=
  .hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)

/-- `P`, bytes `00 01 … 11`. -/
def parameter : PublicParameter :=
  BitVec.ofNat _ ((ramp 18).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- `S`, bytes `80 81 … 9f`. -/
def seed : MasterSeed :=
  BitVec.ofNat 256 (((ramp 32).map (· + 0x80)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The middle layer: layer 1 in an address. -/
def middle : Layer := ⟨1, by decide⟩

def tree : TreeIndex := ⟨0x123456, by decide⟩

def keypair : LeafIndex := ⟨5, by decide⟩

/-- The instance of key pair 5 of tree `0x123456` of the bottom layer. -/
def index : Index := ⟨0x123456 * 64 + 5, by decide⟩

def forsTree : FTree := ⟨3, by decide⟩

/-! ## A WOTS+C key: `P ‖ A(1, 0x123456, 5, 5, 0, 0) ‖ S`, read to 648 bytes -/

def otsInput : HashInput := keygenHashInput parameter (.ots middle tree keypair) seed

#guard otsInput = hex (
    "000102030405060708090a0b0c0d0e0f1011010000000000123456050000000500000000000000008081828384858687" ++
    "88898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .chains = 648 ∧ ShakeRead.blocks .chains = 5

def otsOutput : List UInt8 := (shake256 otsInput 648).toList

#guard otsOutput.take 40 = hex (
    "801eb8ebd5ba20f916ef0e3970955260d46bb5f042a78aed7d73b11b771d1fee95e88d7966443ee7")

-- The start of chain `c` is bytes `18 c … 18 c + 17`: chains 0, 3 and 35.
#guard [0, 3, 35].all fun c ↦
  bytesLE hashBytes (secretOf c (Rpm.shakeReading otsOutput)) = (otsOutput.drop (18 * c)).take 18

#guard (otsOutput.drop 54).take 18 = hex "72a628094ceab9587fbe9a902fbce5ee7cbf"

#guard (otsOutput.drop 630).take 18 = hex "39764ca1caca8f0bf59ecf6e6962f46fdc78"

/-! ## A FORS tree: `P ‖ A(0, 0x123456, 6, 5, 0, 3 · 512) ‖ S`, read to 9,216 bytes -/

def forsInput : HashInput := keygenHashInput parameter (.fors index forsTree) seed

#guard forsInput = hex (
    "000102030405060708090a0b0c0d0e0f1011000000000000123456060000000500000000000006008081828384858687" ++
    "88898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .leaves = 9216 ∧ ShakeRead.blocks .leaves = 68

def forsOutput : List UInt8 := (shake256 forsInput 9216).toList

#guard forsOutput.take 40 = hex (
    "2be22f41eca5f1e3473c5f7e75e98e2d233def5345ea8ece45632ab249cc727c5b3d74050256db78")

-- The secret of leaf `j` is bytes `18 j … 18 j + 17`: leaves 0, 7 and 511.
#guard [0, 7, 511].all fun j ↦
  bytesLE hashBytes (secretOf j (Rpm.shakeReading forsOutput)) = (forsOutput.drop (18 * j)).take 18

#guard (forsOutput.drop 9198).take 18 = hex "4ef9135f28118da0e4adfe8a55ba559dca01"

/-! ## The key derivation: `T ‖ A(0, 0, 9, 0, 0, 0) ‖ S`, read to 50 bytes -/

def keysInput : HashInput := keygenHashInput keyTag .keys seed

#guard keysInput = hex (
    "6c65616e535048494e435300000000000009000000000000000000090000000000000000000000008081828384858687" ++
    "88898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .keys = 50 ∧ ShakeRead.blocks .keys = 1

def keysOutput : List UInt8 := (shake256 keysInput 50).toList

#guard keysOutput = hex (
    "919b70fa3cc550a57cd5eacd2ba856f2a7e9dd8a23772ecfcada33e3c1cdb28adb781998222fcd3b402b27d0bd6071be" ++
    "06f2")

-- `P` is bytes 0 to 17 and `SK.prf` bytes 18 to 49.
#guard bytesLE hashBytes (keyParameter (Rpm.shakeReading keysOutput)) = keysOutput.take 18

#guard bytesLE 32 (keyPrf (Rpm.shakeReading keysOutput)) = keysOutput.drop 18

/-! ## The surrogates: `P ‖ A(2, 0, 8, 0, 0, 0) ‖ S`, read to 234 bytes -/

def surrogatesInput : HashInput := keygenHashInput parameter .surrogates seed

#guard surrogatesInput = hex (
    "000102030405060708090a0b0c0d0e0f1011020000000000000000080000000000000000000000008081828384858687" ++
    "88898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .surrogates = 234 ∧ ShakeRead.blocks .surrogates = 2

def surrogatesOutput : List UInt8 := (shake256 surrogatesInput 234).toList

#guard surrogatesOutput.take 40 = hex (
    "e08b2a124115c3dac0f85c65bcb5f6e116a1a534de8e965d068954075b54054de19fac735196abf0")

-- The surrogate at level `9 + j` is bytes `18 j … 18 j + 17`: levels 9 and 21.
#guard (surrogatesOutput.take 18) = hex "e08b2a124115c3dac0f85c65bcb5f6e116a1"

#guard (surrogatesOutput.drop 216).take 18 = hex "31894a248aabe0b9e0430814e2749138c426"

/-! ## A chain step: `Keccak256(P ‖ A(1, 0x123456, 0, 5, 3, 7) ‖ x)`, 58 bytes -/

/-- The value the step hashes, bytes `20 21 … 31`. -/
def stepValue : Digest :=
  BitVec.ofNat _ (((ramp 18).map (· + 0x20)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- Step 7 (`WOTS_HASH = 0`, `word3 = 7`) of chain 3 (`word2 = 3`) of the WOTS+C key above. -/
def stepInput : HashInput :=
  tweakableHashInput parameter (.chain middle tree keypair ⟨3, by decide⟩ ⟨7, by decide⟩)
    (bytesLE hashBytes stepValue)

#guard stepInput = hex (
    "000102030405060708090a0b0c0d0e0f1011010000000000123456000000000500000003000000072021222324252627" ++
    "28292a2b2c2d2e2f3031")

#guard stepInput.length = 58

-- The step's result is the first 18 bytes of the digest.
#guard digestBytes (keccak256 stepInput) =
  hex "f6481e231ce955fcef8bd1a82f90eb9f217445a71351ecb84d1e4a38288bf50d"

#guard (digestBytes (keccak256 stepInput)).take 18 =
  hex "f6481e231ce955fcef8bd1a82f90eb9f2174"

/-! ## The message's context and the two inputs without an address -/

#guard messageContext = "leanSPHINCS:n18:h6.6.22:k18a9:w16v36T340".toUTF8.toList

#guard messageContext = hex
    "6c65616e535048494e43533a6e31383a68362e362e32323a6b313861393a77313676333654333430"

#guard messageContext.length = 40 ∧ messageContext.take 11 = seedTag

/-- The root, bytes `20 21 … 31`. -/
def root : Digest :=
  BitVec.ofNat _ (((ramp 18).map (· + 0x20)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The randomizer `R`, bytes `40 41 … 51` (the most significant first). -/
def randomness : Randomness :=
  BitVec.ofNat _ (((ramp 18).map (· + 0x40)).foldl (fun acc b ↦ 256 * acc + b.toNat) 0)

/-- `SK.prf`, bytes `60 61 … 7f`. -/
def prf : HashOutput :=
  BitVec.ofNat _ (((ramp 32).map (· + 0x60)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The message, bytes `a0 a1 … c3`. -/
def message : Message :=
  BitVec.ofNat _ (((ramp 36).map (· + 0xa0)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

-- `M′ = 00 ‖ 28 ‖ ctx ‖ m`, 78 bytes.
#guard framedMessage message = hex (
    "00286c65616e535048494e43533a6e31383a68362e362e32323a6b313861393a77313676333654333430" ++
    "a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3")

-- The digest's input `R ‖ P ‖ root ‖ M′`: 132 bytes, one block, the message from byte 96.
def digestInput : HashInput := messageDigestInput parameter root message randomness

#guard digestInput = hex (
    "404142434445464748494a4b4c4d4e4f5051000102030405060708090a0b0c0d0e0f1011202122232425262728292a2b" ++
    "2c2d2e2f303100286c65616e535048494e43533a6e31383a68362e362e32323a6b313861393a77313676333654333430" ++
    "a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3")

#guard digestInput.length = 132 ∧ digestInput.drop 96 = bytesLE 36 message

-- The randomizer's input `SK.prf ‖ P ‖ M′`: 128 bytes, one block.
def randomizerInput : HashInput := randomizerHashInput prf parameter message

#guard randomizerInput = hex (
    "606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f000102030405060708090a0b0c0d0e0f" ++
    "101100286c65616e535048494e43533a6e31383a68362e362e32323a6b313861393a77313676333654333430" ++
    "a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3")

#guard randomizerInput.length = 128

-- Their Keccak-256 digests; `R0` is the first 18 bytes of the second.
#guard digestBytes (keccak256 digestInput) =
  hex "7313ab045bd14b3aa2d20dba49c65d11fd11601f5f44778727e5b8ab2967a786"

#guard digestBytes (keccak256 randomizerInput) =
  hex "45524b167f7fab13617c9772cf3cbc7cebd8d6f3956c40f1620c2fc9095d84ce"

/-! ## The other tweakable hashes

The result of each is the first 18 bytes of the Keccak-256 digest of its input. -/

/-- The result of a tweakable hash on an input. -/
def th (input : HashInput) : List UInt8 := (digestBytes (keccak256 input)).take 18

/-- The hash value whose 18 bytes all equal `i`. -/
def constant (i : ℕ) : Digest :=
  BitVec.ofNat _ ((List.replicate 18 i).foldr (fun b acc ↦ b + 256 * acc) 0)

/-- The hash value with bytes `40 41 … 51`. -/
def right : Digest :=
  BitVec.ofNat _ (((ramp 18).map (· + 0x40)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

-- `WOTS_PK = 1`, the WOTS+C public key: `P ‖ A(1, 0x123456, 1, 5, 0, 0) ‖ 00^18 ‖ 01^18 ‖ … ‖ 23^18`,
-- 688 bytes (chain end `i` is 18 bytes equal to `i`).
def leafInput : HashInput :=
  tweakableHashInput parameter (.leaf middle tree keypair)
    (Concrete.leafPayload fun c ↦ constant c.val)

#guard leafInput =
  hex "000102030405060708090a0b0c0d0e0f101101000000000012345601000000050000000000000000" ++
    (List.range 36).flatMap fun i ↦ List.replicate 18 i.toUInt8

#guard leafInput.length = 688

#guard th leafInput = hex "85950c2ca5fd340063e15254b9ed3198cc38"

-- `TREE = 2`, the node of level 3 and index 5: `P ‖ A(1, 0x123456, 2, 0, 3, 5) ‖ left ‖ right`,
-- 76 bytes, with `left = 20 21 … 31` and `right = 40 41 … 51`.
def nodeInput : HashInput :=
  tweakableHashInput parameter (.node middle tree 3 5) (Concrete.nodePayload stepValue right)

#guard nodeInput = hex (
    "000102030405060708090a0b0c0d0e0f101101000000000012345602000000000000000300000005" ++
    "202122232425262728292a2b2c2d2e2f3031404142434445464748494a4b4c4d4e4f5051")

#guard th nodeInput = hex "7c3f144df7c87c0c60793ec79c4330f1b3d4"

-- `FORS_TREE = 3`, leaf 7 of FORS tree 3: `P ‖ A(0, 0x123456, 3, 5, 0, 512 · 3 + 7) ‖ secret`,
-- 58 bytes, with `secret = 20 21 … 31`.
def forsLeafInput : HashInput :=
  tweakableHashInput parameter (.forsLeaf index forsTree ⟨7, by decide⟩)
    (bytesLE hashBytes stepValue)

#guard forsLeafInput = hex (
    "000102030405060708090a0b0c0d0e0f101100000000000012345603000000050000000000000607" ++
    "202122232425262728292a2b2c2d2e2f3031")

#guard th forsLeafInput = hex "89db2bdea2f27aa22c8a2e8b1c219d548ac1"

-- `FORS_TREE = 3`, node 1 at height 2 of FORS tree 3:
-- `P ‖ A(0, 0x123456, 3, 5, 2, 2^7 · 3 + 1) ‖ left ‖ right`, 76 bytes.
def forsNodeInput : HashInput :=
  tweakableHashInput parameter (.forsNode index forsTree ⟨1, by decide⟩ ⟨1, by decide⟩)
    (Concrete.nodePayload stepValue right)

#guard forsNodeInput = hex (
    "000102030405060708090a0b0c0d0e0f101100000000000012345603000000050000000200000181" ++
    "202122232425262728292a2b2c2d2e2f3031404142434445464748494a4b4c4d4e4f5051")

#guard th forsNodeInput = hex "7dd444db1c66156826c99bdfe2d43edfd82a"

-- `FORS_ROOTS = 4`, the FORS key: `P ‖ A(0, 0x123456, 4, 5, 0, 0) ‖ 00^18 ‖ 01^18 ‖ … ‖ 11^18`,
-- 364 bytes (root `i` is 18 bytes equal to `i`).
def forsKeyInput : HashInput :=
  tweakableHashInput parameter (.forsRoots index) (Concrete.rootsPayload fun κ ↦ constant κ.val)

#guard forsKeyInput =
  hex "000102030405060708090a0b0c0d0e0f101100000000000012345604000000050000000000000000" ++
    (List.range 18).flatMap fun i ↦ List.replicate 18 i.toUInt8

#guard forsKeyInput.length = 364

#guard th forsKeyInput = hex "2d2c3768cdc24692849ec4bf6d4237b6669c"

/-! ## The WOTS+C digits -/

/-- A Keccak-256 digest as the scheme reads it. -/
def reading (input : HashInput) : HashOutput :=
  Rpm.keccakReading (Digest256.toBytes (keccak256 input))

-- `WOTS_ENC = 7`: `P ‖ A(1, 0x123456, 7, 5, 0, 0) ‖ M ‖ 01020304`, 62 bytes, with `M = 20 21 … 31`
-- and the counter `0x01020304`.
def encodingInput : HashInput :=
  tweakableHashInput parameter (.encoding middle tree keypair)
    (bytesLE hashBytes stepValue ++ bytesBE 4 (0x01020304 : Counter))

#guard encodingInput = hex (
    "000102030405060708090a0b0c0d0e0f101101000000000012345607000000050000000000000000" ++
    "202122232425262728292a2b2c2d2e2f303101020304")

#guard digestBytes (keccak256 encodingInput) =
  hex "18d72b7a6bcc7797deb9e424fb62aacba5d1880b468f23b0df57aa6cddae72ef"

-- The 36 digits are the first 36 hexadecimal digits of the digest. Their sum is 307, not the target
-- 340: this counter does not encode `M`.
def encodingDigits : List ℕ :=
  (List.ofFn (TargetSum.outputEncoding (reading encodingInput))).map (·.val)

#guard encodingDigits =
  [1, 8, 13, 7, 2, 11, 7, 10, 6, 11, 12, 12, 7, 7, 9, 7, 13, 14,
   11, 9, 14, 4, 2, 4, 15, 11, 6, 2, 10, 10, 12, 11, 10, 5, 13, 1]

#guard encodingDigits.sum = 307

/-! ## The fields of the digest -/

/-- The digest of `digestInput`: the first 26 bytes of its Keccak-256 digest,
`7313ab045bd14b3aa2d20dba49c65d11fd11601f5f 44778727 e5`. -/
def digest : MessageDigest := truncateMessageDigest fun _ ↦ reading digestInput

-- The 18 FORS leaf indices: 9 bits each of the first 21 bytes, most significant bit first.
#guard (List.ofFn (Concrete.digestLeaves digest)).map (·.val) =
  [230, 78, 344, 69, 378, 82, 413, 162, 420, 54, 466, 156, 203, 324, 254, 273, 192, 125]

-- The tree of the bottom layer is bytes 21 to 24, `0x44778727 mod 2^28`; its leaf is byte 25,
-- `0xe5 mod 2^6`.
#guard Concrete.digestTree digest = 0x4778727

#guard Concrete.digestKeypair digest = 37

#guard (Concrete.digestIndex digest).val = 0x4778727 * 64 + 37

end Tests.Derivations
