module

public import leanSphincs.Scheme.Forgery
public import leanSphincs.Scheme.TwoHashes
@[expose] public section

/-!
# The scheme with its two hashes, and over the random permutation

The transfer to the random-permutation model (`Proof/Transfer/`) is stated for a scheme
whose algorithms query two hashes (`Transfer.SchemeWithTwoHashes`): Keccak-256, answered in
`HashOutput = BitVec 256`, and SHAKE256, each call read to a length (`ShakeRead`: 50 bytes for the
key derivation, 648 for the chain starts of a WOTS+C key, 9,216 for the secrets of a FORS tree, 234
for the surrogates of the standard key) and answered in `ShakeOutput` with the bytes read. These are
the hash calls of the library's algorithms (`SchemeHashSpec = HashSpec + ShakeCallSpec`): key
generation and the signer are the library's over both (`Seeded.keygenFromSeed`, `Seeded.sign`: the
secrets derived with SHAKE256, everything else Keccak-256), the verifier the library's over
Keccak-256 alone (`keccakOnly`).

Over the permutation `π` (`rpmScheme`) each Keccak-256 query is Keccak-256 over `π`, its 32 bytes
read as a little-endian number (`keccakReading = digestBytesEquivBitVec`, the reading of
`truncateHash`: a hash value is the first `n` bytes), and each SHAKE256 query is SHAKE256 over `π`
read to the length of the call (`shake256With`: one more call of `π` per block of 136 bytes after
the first), its bytes read as a little-endian number (`shakeReading`, the reading of `secretOf`:
secret `j` is bytes `18 j … 18 j + 17`).
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-- **The two hashes**: `.inl x` is Keccak-256 of `x` (the library's `HashSpec`), `.inr (x, read)`
SHAKE256 of `x` read to `read.bytes` bytes (`ShakeCallSpec`). -/
abbrev TwoHash := TwoHashSpec HashOutput ShakeOutput ShakeRead

/-- The two hashes are the hash calls of the library's algorithms. -/
example : TwoHash = SchemeHashSpec := rfl

/-- **How Keccak-256's bytes are read**: as a little-endian number of 256 bits, so that the first
`n` bytes of a digest are the low `8 n` bits (`truncateHash`). -/
def keccakReading : DigestBytes ≃ HashOutput := digestBytesEquivBitVec

/-- **How the bytes read from SHAKE256 are read**: as a little-endian number (byte `i` is bits
`8 i … 8 i + 7`), in the bits of a SHAKE256 answer: secret `j` of a call is its bytes
`n j … n j + n - 1` (`secretOf`), the low bits first, as `truncateHash` reads a Keccak-256 digest. -/
def shakeReading (bytes : List UInt8) : ShakeOutput :=
  BitVec.ofNat shakeOutputBits (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- A computation of the library's Keccak-256 oracle alone, as one of the two hashes: query `x` is `.inl x`. -/
def keccakOnly : QueryImpl HashSpec (OracleComp TwoHash) :=
  fun x ↦ liftM (TwoHash.query (.inl x))

/-- **leanSphincs with the two hashes**: the uniform seed, key generation from the seed and the
deterministic signer over both hashes, the verifier over Keccak-256 (`keccakOnly`), and the winning
condition of the library's game: at most `signatureLimit` requests, and a forgery the signer did not
return. -/
noncomputable def scheme : SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead MasterSeed PublicKey
    Seeded.SecretKey Message (Option Signature) Forgery where
  sample := sampleMasterSeed
  keygen seed := (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _)
  sign sk message := (Seeded.sign sk message : OracleComp SchemeHashSpec _)
  verify pk forgery := simulateQ keccakOnly
    (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  win log forgery :=
    decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery)

/-- **leanSphincs over the random permutation**: the statement's scheme (`Model.SignatureScheme`),
whose key generation, signer and verifier run over the model's oracles, every Keccak-256 query
`x` answered by Keccak-256 over `π` (`keccak256With queryPermutation x`, `⌊|x| / 136⌋ + 1` calls of
`π`), its digest read by `keccakReading`, and every SHAKE256 query `(x, read)` by SHAKE256 over `π`
read to `read.bytes` bytes (`shake256With queryPermutation x read.bytes`: `⌊|x| / 136⌋ + 1` calls of
`π` and `⌊(read.bytes - 1) / 136⌋` more), read by `shakeReading`
(`Transfer.twoHashOverPermutation`). -/
noncomputable def rpmScheme :
    SignatureScheme MasterSeed PublicKey Seeded.SecretKey Message (Option Signature) Forgery :=
  scheme.overPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)

end leanSphincs.Rpm
