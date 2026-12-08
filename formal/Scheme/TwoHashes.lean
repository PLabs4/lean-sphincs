module

public import Model.SignatureScheme
public import Scheme.Shake
public import Scheme.DigestBytes
/-!
# A signature scheme with two hashes, over the permutation

A scheme whose algorithms query Keccak-256 and SHAKE256 as two hash oracles (`TwoHashSpec`,
`SchemeWithTwoHashes`), and the same scheme in the random permutation model
(`Model/RandomPermutationModel.lean`), where both are sponges over `π`
(`SchemeWithTwoHashes.overPermutation`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model Keccak

/-- Keccak-256 over `π`: `⌊n / 136⌋ + 1` calls of `π` for `n` bytes. -/
def keccak256OverPermutation (m : List UInt8) : OracleComp RandomPermutationOracles DigestBytes :=
  Digest256.toBytes <$> keccak256With queryPermutation m

/-- SHAKE256 over `π`, read to `outputBytes` bytes: `⌊n / 136⌋ + 1` calls of `π` for `n` bytes and
`⌊(outputBytes - 1) / 136⌋` more. -/
def shake256OverPermutation (m : List UInt8) (outputBytes : ℕ) :
    OracleComp RandomPermutationOracles (Vector UInt8 outputBytes) :=
  shake256With queryPermutation m outputBytes

/-- A byte as its residue modulo `256`. -/
def uInt8EquivFin : UInt8 ≃ Fin 256 where
  toFun b := b.toFin
  invFun f := UInt8.ofFin f
  left_inv _ := rfl
  right_inv _ := rfl

/-- The digest bytes as a bit vector, little-endian: byte `i` is bits `8 i … 8 i + 7`. -/
def digestBytesEquivBitVec : DigestBytes ≃ BitVec 256 :=
  (arrayVectorEquivFin UInt8 32).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <| (finCongr (show 256 ^ 32 = 2 ^ 256 by norm_num)).trans
        ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The two hashes of a signature scheme: `.inl msg` is Keccak-256 of `msg`, answered in `R₁`;
`.inr (msg, k)` is SHAKE256 of `msg` read as a call of kind `k` reads it, answered in `R₂`. -/
abbrev TwoHashSpec (R₁ R₂ K : Type) := (List UInt8 →ₒ R₁) + ((List UInt8 × K) →ₒ R₂)

/-- A signature scheme with the two hashes: a seed sampler, key generation, the signer, the verifier
of a claimed forgery, and the winning condition on the signing transcript and the forgery. -/
structure SchemeWithTwoHashes (R₁ R₂ K Seed PK SK Req Resp F : Type) where
  sample : ProbComp Seed
  keygen : Seed → OracleComp (TwoHashSpec R₁ R₂ K) (PK × SK)
  sign : SK → Req → OracleComp (TwoHashSpec R₁ R₂ K) Resp
  verify : PK → F → OracleComp (TwoHashSpec R₁ R₂ K) Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  win : QueryLog (Req →ₒ Resp) → F → Bool

variable {R₁ R₂ K Seed PK SK Req Resp F : Type}

/-- The two hashes over `π`: the Keccak-256 digest read through `e₁`; SHAKE256 read to the `len k`
bytes of the call's kind `k`, these bytes read through `rd k`. -/
def twoHashOverPermutation (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂) :
    QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp RandomPermutationOracles)
  | .inl m => e₁ <$> keccak256OverPermutation m
  | .inr (m, k) => (fun bytes ↦ rd k bytes.toList) <$> shake256OverPermutation m (len k)

variable (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂)

/-- A two-hash scheme over `π`: its algorithms with the two hashes computed over `π`. -/
def SchemeWithTwoHashes.overPermutation (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) :
    SignatureScheme Seed PK SK Req Resp F where
  sampleSeed := S.sample
  generateKeys seed := simulateQ (twoHashOverPermutation e₁ len rd) (S.keygen seed)
  sign sk r := simulateQ (twoHashOverPermutation e₁ len rd) (S.sign sk r)
  verify pk f := simulateQ (twoHashOverPermutation e₁ len rd) (S.verify pk f)
  winningCondition := S.win

end leanSphincs.Transfer

end
