module

public import leanSphincs.Model.Game
public import leanSphincs.Model.TwoHashes
@[expose] public section

/-!
# The scheme with its two hashes, and over the random permutation

The transfer to the random-permutation model (`Proof/Transfer/`) is stated for a scheme
whose algorithms query two hashes (`Common.SufCma.SchemeWithTwoHashes`): Keccak-256, answered in
`HashOutput = BitVec 256`, and SHAKE256 read to 126 bytes, answered in `ShakeOutput = BitVec 1008`
for the key (`shakeOutputBits = secretsPerHash · digestBits`: seven 18-byte secrets). These are the two
oracles of the library (`HashesSpec = HashSpec + ShakeSpec`): key generation and the signer are the
library's over both (`Seeded.keygenFromSeed`, `Seeded.sign`: the secrets derived with SHAKE256,
everything else Keccak-256), the verifier the library's over Keccak-256 alone (`keccakOnly`).

Over the permutation `π` (`rpmScheme`) each Keccak-256 query is Keccak-256 over `π`, its 32 bytes
read as a little-endian number (`keccakReading = digestBytesEquivBitVec`, the reading of
`truncateHash`: a hash value is the first `n` bytes), and each SHAKE256 query is SHAKE256 over `π`
read to 126 bytes, its bytes read as a little-endian number of 1008 bits (`shakeReading`, the reading
of `secretOf`: secret `j` is bytes `18 j … 18 j + 17`). The SHAKE256 reading needs the output to be
126 bytes (`shakeOutputBits = 8 · 126`), which the key's parameters give.
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace leanSphincs.Rpm

variable [Params]

/-- **The two hashes**: `.inl x` is Keccak-256 of `x` (the library's `HashSpec`), `.inr x` SHAKE256
of `x` (`ShakeSpec`). -/
abbrev TwoHash := TwoHashSpec HashOutput ShakeOutput

/-- The two hashes are the library's two oracles. -/
example : TwoHash = HashesSpec := rfl

/-- **How Keccak-256's bytes are read**: as a little-endian number of 256 bits, so that the first
`n` bytes of a digest are the low `8 n` bits (`truncateHash`). -/
def keccakReading : DigestBytes ≃ HashOutput := digestBytesEquivBitVec

/-- **`n` bytes as a little-endian number** of `8 n` bits: byte `i` is bits `8 i … 8 i + 7`. At `n = 32` the construction is `digestBytesEquivBitVec`'s; at
`n = 126` it is the reading of SHAKE256's output, seven 18-byte secrets per call, secret `j` its bytes `n j … n j + n - 1` (the low bits first, as `truncateHash` reads a
Keccak-256 digest). -/
def bytesEquivBitVec (n : ℕ) : Vector UInt8 n ≃ BitVec (8 * n) :=
  (arrayVectorEquivFin UInt8 n).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <|
        (finCongr (show 256 ^ n = 2 ^ (8 * n) by rw [pow_mul]; norm_num)).trans
          ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **How SHAKE256's 126 bytes are read**: as a little-endian number of 1008 bits, when the output
is 126 bytes. -/
def shakeReading (hshake : shakeOutputBits = 8 * 126) : WideBytes ≃ ShakeOutput :=
  (bytesEquivBitVec 126).trans (Equiv.cast (congrArg BitVec hshake.symm))

/-- A computation of the library's Keccak-256 oracle alone, as one of the two hashes: query `x` is `.inl x`. -/
def keccakOnly : QueryImpl HashSpec (OracleComp TwoHash) :=
  fun x ↦ liftM (TwoHash.query (.inl x))

/-- **leanSphincs with the two hashes**: the uniform seed, key generation from the seed and the
deterministic signer over both hashes, the verifier over Keccak-256 (`keccakOnly`), and the winning
condition of the library's game: at most `signatureLimit` requests, and a forgery the signer did not
return. -/
noncomputable def scheme : SchemeWithTwoHashes HashOutput ShakeOutput MasterSeed PublicKey
    Seeded.SecretKey Message (Option Signature) Forgery where
  sample := sampleMasterSeed
  keygen seed := (Seeded.keygenFromSeed seed : OracleComp HashesSpec _)
  sign sk message := (Seeded.sign sk message : OracleComp HashesSpec _)
  verify pk forgery := simulateQ keccakOnly
    (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  win log forgery :=
    decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery)

/-- **leanSphincs over the random permutation**: the statement's scheme (`Common.SufCma.Scheme`),
whose key generation, signer and verifier run over the model's oracles, every Keccak-256 query
`x` answered by Keccak-256 over `π` (`keccak256With queryPermutation x`, `⌊|x| / 136⌋ + 1` calls of
`π`), its digest read by `keccakReading`, and every SHAKE256 query `x` by SHAKE256 over `π` read to
126 bytes (`shake256With queryPermutation x`, `⌊|x| / 136⌋ + 1` calls of `π`), read by
`shakeReading` (`Common.SufCma.twoHashOverPermutation`). -/
noncomputable def rpmScheme (hshake : shakeOutputBits = 8 * 126) :
    Scheme MasterSeed PublicKey Seeded.SecretKey Message (Option Signature) Forgery :=
  scheme.overPermutation keccakReading (shakeReading hshake)

end leanSphincs.Rpm
