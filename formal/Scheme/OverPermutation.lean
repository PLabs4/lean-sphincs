module

public import Scheme.Forgery
public import Scheme.TwoHashes
@[expose] public section

/-!
# The scheme with its two hashes, and over the random permutation

`scheme`: key generation and the signer over Keccak-256 and SHAKE256 (`TwoHash`), the verifier over
Keccak-256 alone. `rpmScheme`: the same algorithms with every Keccak-256 call computed as Keccak-256
over `π` and every SHAKE256 call as SHAKE256 over `π` read to the length of the call, the bytes read
as little-endian numbers.
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-- The two hashes: `.inl x` is Keccak-256 of `x`, `.inr (x, read)` is SHAKE256 of `x` read to
`read.bytes` bytes. -/
abbrev TwoHash := TwoHashSpec HashOutput ShakeOutput ShakeRead

/-- They are the hash calls of the scheme's algorithms. -/
example : TwoHash = SchemeHashSpec := rfl

/-- How a Keccak-256 digest is read: as a little-endian number, so that its first `n` bytes are the
low `8 n` bits. -/
def keccakReading : DigestBytes ≃ HashOutput := digestBytesEquivBitVec

/-- How the bytes read from SHAKE256 are read: as a little-endian number, byte `i` in bits
`8 i … 8 i + 7`. -/
def shakeReading (bytes : List UInt8) : ShakeOutput :=
  BitVec.ofNat shakeOutputBits (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- A computation over Keccak-256 alone, as one over the two hashes. -/
def keccakOnly : QueryImpl HashSpec (OracleComp TwoHash) :=
  fun x ↦ liftM (TwoHash.query (.inl x))

/-- leanSphincs with the two hashes: the uniform seed, key generation, the deterministic signer, the
verifier, and the winning condition: at most `signatureLimit` requests, and a forgery that the signer
did not return. -/
noncomputable def scheme : SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead MasterSeed PublicKey
    Seeded.SecretKey Message (Option Signature) Forgery where
  sample := sampleMasterSeed
  keygen seed := (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _)
  sign sk message := (Seeded.sign sk message : OracleComp SchemeHashSpec _)
  verify pk forgery := simulateQ keccakOnly
    (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  win log forgery :=
    decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery)

/-- leanSphincs over the random permutation: `scheme` with every Keccak-256 call `x` computed as
Keccak-256 over `π` (`⌊|x| / 136⌋ + 1` calls of `π`) and every SHAKE256 call `(x, read)` as SHAKE256
over `π` read to `read.bytes` bytes (`⌊(read.bytes - 1) / 136⌋` more calls). -/
noncomputable def rpmScheme :
    SignatureScheme MasterSeed PublicKey Seeded.SecretKey Message (Option Signature) Forgery :=
  scheme.overPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)

end leanSphincs.Rpm
