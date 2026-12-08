module

public import leanSphincs.Model.SignatureScheme
public import leanSphincs.Scheme.Shake
public import leanSphincs.Scheme.DigestBytes
/-!
# A signature scheme with two hashes, over the permutation

The statement's SUF-CMA game is over the permutation `π` alone
(`Model/RandomPermutation.lean`, `Model/SufCma.lean`): every hash is Keccak-256 or SHAKE256
over `π`. The proofs reason with the two hashes as two queries of their own
(`TwoHashSpec`), which two independent random oracles answer in the random-oracle steps and
Keccak-256 and SHAKE256 over `π` in the random-permutation model (`twoHashOverPermutation`).
This is that form of the game (`SchemeWithTwoHashes`, `forgeryGameWithHash`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model Keccak

/-- **Keccak-256 in the model**: the sponge over `π` (`keccak256With`), one call of `π` per block
of the padded message (`⌊n / 136⌋ + 1` for `n` bytes), its digest's 32 bytes. -/
def keccak256OverPermutation (m : List UInt8) : OracleComp RandomPermutationOracles DigestBytes :=
  Digest256.toBytes <$> keccak256With queryPermutation m

/-- **SHAKE256 in the model**, read to `outputBytes` bytes: the sponge over `π` (`shake256With`),
one call of `π` per block of the padded message (`⌊n / 136⌋ + 1` for `n` bytes) and one more per
block of 136 bytes read after the first (`⌊(outputBytes - 1) / 136⌋`). -/
def shake256OverPermutation (m : List UInt8) (outputBytes : ℕ) :
    OracleComp RandomPermutationOracles (Vector UInt8 outputBytes) :=
  shake256With queryPermutation m outputBytes

/-- A byte as its residue modulo `256`. -/
def uInt8EquivFin : UInt8 ≃ Fin 256 where
  toFun b := b.toFin
  invFun f := UInt8.ofFin f
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The digest bytes as a bit vector**, little endian: byte `i` is bits `8 i … 8 i + 7`. -/
def digestBytesEquivBitVec : DigestBytes ≃ BitVec 256 :=
  (arrayVectorEquivFin UInt8 32).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <| (finCongr (show 256 ^ 32 = 2 ^ 256 by norm_num)).trans
        ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **The two hashes of a signature scheme**: `.inl msg` is Keccak-256 of `msg`, with answers in
`R₁`, and `.inr (msg, k)` is SHAKE256 of `msg` read as a call of kind `k` reads it (to `len k`
bytes), with answers in `R₂`. In the random-permutation model they are the two sponges over `π`,
the 32 bytes of the one read through `e₁ : DigestBytes ≃ R₁` and the `len k` bytes of the other
through `rd k` (`twoHashOverPermutation`). In the random-oracle model Keccak-256 is a random oracle
and SHAKE256 another, with long answers of which a call gets the bytes it reads
(`Proof/Transfer/Signature.lean`). -/
abbrev TwoHashSpec (R₁ R₂ K : Type) := (List UInt8 →ₒ R₁) + ((List UInt8 × K) →ₒ R₂)

/-- **A signature scheme** with the two hashes (`TwoHashSpec`): a seed sampler, key generation from
a seed, the signer answering a request `Req` with `Resp`, the verifier of a claimed forgery `F`, and
the winning condition on the signing transcript and the forgery. -/
structure SchemeWithTwoHashes (R₁ R₂ K Seed PK SK Req Resp F : Type) where
  /-- Sample the secret seed. -/
  sample : ProbComp Seed
  /-- Generate the keys from the seed. -/
  keygen : Seed → OracleComp (TwoHashSpec R₁ R₂ K) (PK × SK)
  /-- Answer a signing request. -/
  sign : SK → Req → OracleComp (TwoHashSpec R₁ R₂ K) Resp
  /-- Verify a claimed forgery. -/
  verify : PK → F → OracleComp (TwoHashSpec R₁ R₂ K) Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  win : QueryLog (Req →ₒ Resp) → F → Bool

variable {R₁ R₂ K Seed PK SK Req Resp F : Type}

/-- **The two hashes in the random-permutation model**: Keccak-256 over `π`
(`keccak256OverPermutation`), its digest read through `e₁`, and SHAKE256 over `π` read to the
`len k` bytes of the call's kind `k` (`shake256OverPermutation`), these bytes read through `rd k`. -/
def twoHashOverPermutation (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂) :
    QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp RandomPermutationOracles)
  | .inl m => e₁ <$> keccak256OverPermutation m
  | .inr (m, k) => (fun bytes ↦ rd k bytes.toList) <$> shake256OverPermutation m (len k)

variable (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂)

/-- **A two-hash scheme over `π`**: its algorithms with each Keccak-256 query answered by
Keccak-256 over `π`, read through `e₁`, and each SHAKE256 query by SHAKE256 over `π` read to the
length of its kind, through `rd` (`twoHashOverPermutation`). -/
def SchemeWithTwoHashes.overPermutation (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) :
    SignatureScheme Seed PK SK Req Resp F where
  sampleSeed := S.sample
  generateKeys seed := simulateQ (twoHashOverPermutation e₁ len rd) (S.keygen seed)
  sign sk r := simulateQ (twoHashOverPermutation e₁ len rd) (S.sign sk r)
  verify pk f := simulateQ (twoHashOverPermutation e₁ len rd) (S.verify pk f)
  winningCondition := S.win

end leanSphincs.Transfer

end
