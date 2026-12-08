import Tests.Vectors
import leanSphincs.Scheme.OverPermutation

/-!
# The SHAKE256 calls of the scheme, on an example

The byte layout of the signer's derivations for the key that keeps `2^9` leaves of its top layer,
on fixed inputs: the public parameter `P` with bytes `00 01 … 11`, the seed `S` with bytes
`80 81 … 9f`. Each call is SHAKE256 of `P ‖ ADRS ‖ S` (`T` in the place of `P` for the key
derivation), read to the length of its kind (`ShakeRead`), with the output's bytes `18 i … 18 i + 17`
its part `i` (`secretOf` of the bytes read as `Rpm.shakeReading` reads them). The expected inputs
and outputs are computed outside Lean, the inputs by the layout written in the comments and the
outputs by Python's `hashlib.shake_256(input).digest(L)`.

* a WOTS+C key (`WOTS_PRF = 5`): layer 1 (the middle layer), tree `0x123456`, key pair 5, read to
  `36 · 18 = 648` bytes;
* a FORS tree (`FORS_PRF = 6`): the instance of tree `0x123456` and key pair 5 of the bottom layer
  (index `0x123456 · 64 + 5`), FORS tree 3 (`word3 = 3 · 512`), read to `512 · 18 = 9,216` bytes;
* the key derivation (`KEYS = 9`): `T = "leanSPHINCS" ‖ 0^6 ‖ 09`, read to 50 bytes;
* the surrogates (`SURROGATE = 8`): the top layer (address layer 2), tree 0, read to
  `13 · 18 = 234` bytes.
-/

namespace Tests.Derivations

open leanSphincs leanSphincs.Keccak

/-- The key that keeps `2^9` leaves of its top layer (its signature limit plays no part here). -/
local instance : Params :=
  .hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)

/-- `P`, bytes `00 01 … 11`. -/
def parameter : PublicParameter :=
  BitVec.ofNat _ ((ramp 18).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- `S`, bytes `80 81 … 9f`. -/
def seed : MasterSeed :=
  BitVec.ofNat 256 (((ramp 32).map (· + 0x80)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The middle layer: layer 1 on the wire. -/
def middle : Layer := ⟨1, by decide⟩

def tree : TreeIndex := ⟨0x123456, by decide⟩

def keypair : LeafIndex := ⟨5, by decide⟩

/-- The instance of key pair 5 of tree `0x123456` of the bottom layer. -/
def index : Index := ⟨0x123456 * 64 + 5, by decide⟩

def forsTree : FTree := ⟨3, by decide⟩

/-! ## A WOTS+C key: `P ‖ A(1, 0x123456, 5, 5, 0, 0) ‖ S`, read to 648 bytes -/

def otsInput : HashInput := keygenHashInput parameter (.ots middle tree keypair) seed

#guard otsInput = hex (
    "000102030405060708090a0b0c0d0e0f1011000000010000000000000000001234560000000500000005000000000000" ++
    "0000808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .chains = 648 ∧ ShakeRead.blocks .chains = 5

def otsOutput : List UInt8 := (shake256 otsInput 648).toList

#guard otsOutput.take 40 = hex (
    "67cd9bd893410aacf6e5221cf5a55127cd77d2833aac8b8a37bd20140a0e0b26e7516f8d3380c8fb")

-- The start of chain `c` is bytes `18 c … 18 c + 17`: chains 0, 3 and 35.
#guard [0, 3, 35].all fun c ↦
  bytesLE hashBytes (secretOf c (Rpm.shakeReading otsOutput)) = (otsOutput.drop (18 * c)).take 18

#guard (otsOutput.drop 54).take 18 = hex "250cf6a11e4847990db9f59818fca7800e2d"

#guard (otsOutput.drop 630).take 18 = hex "e3aaafb82f249905b426b5cda13b5c13a717"

/-! ## A FORS tree: `P ‖ A(0, 0x123456, 6, 5, 0, 3 · 512) ‖ S`, read to 9,216 bytes -/

def forsInput : HashInput := keygenHashInput parameter (.fors index forsTree) seed

#guard forsInput = hex (
    "000102030405060708090a0b0c0d0e0f1011000000000000000000000000001234560000000600000005000000000000" ++
    "0600808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .leaves = 9216 ∧ ShakeRead.blocks .leaves = 68

def forsOutput : List UInt8 := (shake256 forsInput 9216).toList

#guard forsOutput.take 40 = hex (
    "c9ce866f02950a3a35f435f7dc67000d007bbb768c3f913f05ecd2ced7101d5427255f7058d92edf")

-- The secret of leaf `j` is bytes `18 j … 18 j + 17`: leaves 0, 7 and 511.
#guard [0, 7, 511].all fun j ↦
  bytesLE hashBytes (secretOf j (Rpm.shakeReading forsOutput)) = (forsOutput.drop (18 * j)).take 18

#guard (forsOutput.drop 9198).take 18 = hex "a9d43912628a33e61a4052564ceb51a0422d"

/-! ## The key derivation: `T ‖ A(0, 0, 9, 0, 0, 0) ‖ S`, read to 50 bytes -/

def keysInput : HashInput := keygenHashInput keyTag .keys seed

#guard keysInput = hex (
    "6c65616e535048494e435300000000000009000000000000000000000000000000000000000900000000000000000000" ++
    "0000808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .keys = 50 ∧ ShakeRead.blocks .keys = 1

def keysOutput : List UInt8 := (shake256 keysInput 50).toList

#guard keysOutput = hex (
    "1d48a3e7645a55d618da7dc3634fbfd72ee86b940be5fb24217cd450ad0cda68c6f782e71c71453077bfa1f2adc5e4a6" ++
    "a018")

-- `P` is bytes 0 to 17 and `SK.prf` bytes 18 to 49.
#guard bytesLE hashBytes (keyParameter (Rpm.shakeReading keysOutput)) = keysOutput.take 18

#guard bytesLE 32 (keyPrf (Rpm.shakeReading keysOutput)) = keysOutput.drop 18

/-! ## The surrogates: `P ‖ A(2, 0, 8, 0, 0, 0) ‖ S`, read to 234 bytes -/

def surrogatesInput : HashInput := keygenHashInput parameter .surrogates seed

#guard surrogatesInput = hex (
    "000102030405060708090a0b0c0d0e0f1011000000020000000000000000000000000000000800000000000000000000" ++
    "0000808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .surrogates = 234 ∧ ShakeRead.blocks .surrogates = 2

def surrogatesOutput : List UInt8 := (shake256 surrogatesInput 234).toList

#guard surrogatesOutput.take 40 = hex (
    "9cd1ccc6877d948f6128ad616200472e3b0bc4e23503d8082bffb6112bfd5a114dc51c921f680b15")

-- The surrogate at level `9 + j` is bytes `18 j … 18 j + 17`: the first (level 9) and the last
-- (level 21).
#guard (surrogatesOutput.take 18) = hex "9cd1ccc6877d948f6128ad616200472e3b0b"

#guard (surrogatesOutput.drop 216).take 18 = hex "db56bc710efe4f22220a9017420716e22a81"

end Tests.Derivations
