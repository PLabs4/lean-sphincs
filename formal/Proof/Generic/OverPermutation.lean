module

public import Model.SignatureScheme
public import Proof.Generic.SignedMessage
public import Proof.Generic.DigestBytes
@[expose] public section

/-!
# The scheme over the random permutation

`rpmScheme`: the algorithms of `Proof/Generic/Definitions.lean` run over the model's oracles, every
Keccak-256 call computed as Keccak-256 over `π` and every SHAKE256 call as SHAKE256 over `π` read to
the length of the call, the bytes read as little-endian numbers.
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-- How a Keccak-256 digest is read: as a little-endian number, so that its first `n` bytes are the
low `8 n` bits. -/
def keccakReading : DigestBytes ≃ HashOutput := digestBytesEquivBitVec

/-- How the bytes read from SHAKE256 are read: as a little-endian number, byte `i` in bits
`8 i … 8 i + 7`. -/
def shakeReading (bytes : List UInt8) : ShakeOutput :=
  BitVec.ofNat shakeOutputBits (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- A Keccak-256 call `x` of the algorithms, in the model: Keccak-256 over `π`
(`⌊|x| / 136⌋ + 1` calls of `π`). -/
instance keccakOverPermutation : HasQuery HashSpec (OracleComp RandomPermutationOracles) where
  query x := keccakReading <$> keccak256OverPermutation x

/-- A SHAKE256 call `(x, read)` of the algorithms, in the model: SHAKE256 over `π` read to
`read.bytes` bytes (`⌊(read.bytes - 1) / 136⌋` more calls). -/
instance shakeOverPermutation : HasQuery ShakeCallSpec (OracleComp RandomPermutationOracles) where
  query := fun (x, read) ↦
    (fun bytes ↦ shakeReading bytes.toList) <$> shake256OverPermutation x read.bytes

/-- leanSphincs over the random permutation: the uniform seed, key generation, the deterministic
signer and the verifier with their hash calls computed over `π`, and the winning condition: at most
`signatureLimit` requests, and a forgery that the signer did not return. -/
noncomputable def rpmScheme :
    SignatureScheme MasterSeed PublicKey Seeded.SecretKey Message (Option Signature) SignedMessage where
  sampleSeed := sampleMasterSeed
  generateKeys seed := Seeded.keygenFromSeed seed
  sign secretKey message := Seeded.sign secretKey message
  verify publicKey signed := Concrete.verify publicKey signed.message signed.signature
  winningCondition log forgery :=
    decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery)

end leanSphincs.Rpm
