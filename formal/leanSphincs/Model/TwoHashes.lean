module

public import leanSphincs.Model.SufCma
public import leanSphincs.Model.Shake
public import leanSphincs.Model.DigestBytes
/-!
# The SUF-CMA game with two hash oracles

The statement's SUF-CMA game is over the permutation `π` alone
(`Model/RandomPermutation.lean`, `Model/SufCma.lean`): every hash is Keccak-256 or SHAKE256
over `π`. The proofs reason with the two hashes as two queries of their own
(`SufCma.TwoHashSpec`), which two independent random oracles answer in the random-oracle steps and
Keccak-256 and SHAKE256 over `π` in the random-permutation model (`SufCma.twoHashOverPermutation`).
This is that form of the game (`SufCma.SchemeWithTwoHashes`, `forgeryGameWithHash`).

Changed from leanVM's `formal/common/Model/TwoHashes.lean`, whose scheme has one hash oracle,
Keccak-256 (`SchemeHashSpec`, `SchemeWithHash`): here the scheme has two, Keccak-256 and SHAKE256
read to 126 bytes, each read through a bijection chosen by the scheme (`e₁`, `e₂`; leanVM's reading
of Keccak-256 is `e₁ = digestBytesEquivBitVec`). leanVM's kept-key form is left out.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **Keccak-256 in the model**: the sponge over `π` (`keccak256With`), one call of `π` per block
of the padded message (`⌊n / 136⌋ + 1` for `n` bytes), its digest's 32 bytes. -/
def keccak256OverPermutation (m : List UInt8) : OracleComp RandomPermutationOracles DigestBytes :=
  Digest256.toBytes <$> keccak256With queryPermutation m

/-- **SHAKE256 in the model**, read to 126 bytes: the sponge over `π` (`shake256With`), one call of
`π` per block of the padded message (`⌊n / 136⌋ + 1` for `n` bytes). -/
def shake256OverPermutation (m : List UInt8) : OracleComp RandomPermutationOracles WideBytes :=
  shake256With queryPermutation m

/-- A byte as its residue modulo `256`. -/
def uInt8EquivFin : UInt8 ≃ Fin 256 where
  toFun b := b.toFin
  invFun f := UInt8.ofFin f
  left_inv _ := rfl
  right_inv _ := rfl

namespace SufCma

/-- **The digest bytes as a bit vector**, little endian: byte `i` is bits `8 i … 8 i + 7`. -/
def digestBytesEquivBitVec : DigestBytes ≃ BitVec 256 :=
  (arrayVectorEquivFin UInt8 32).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <| (finCongr (show 256 ^ 32 = 2 ^ 256 by norm_num)).trans
        ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **The two hashes of a signature scheme**: `.inl msg` is Keccak-256 of `msg`, with answers in
`R₁`, and `.inr msg` is SHAKE256 of `msg`, with answers in `R₂`. In the random-oracle model they are
two independent random oracles; in the random-permutation model they are the two sponges over `π`,
the 32 bytes of the one read through `e₁ : DigestBytes ≃ R₁` and the 126 bytes of the other through
`e₂ : WideBytes ≃ R₂` (`twoHashOverPermutation`). -/
abbrev TwoHashSpec (R₁ R₂ : Type) := (List UInt8 →ₒ R₁) + (List UInt8 →ₒ R₂)

/-- **A signature scheme** with the two hashes (`TwoHashSpec`): a seed sampler, key generation from
a seed, the signer answering a request `Req` with `Resp`, the verifier of a claimed forgery `F`, and
the winning condition on the signing transcript and the forgery. -/
structure SchemeWithTwoHashes (R₁ R₂ Seed PK SK Req Resp F : Type) where
  /-- Sample the secret seed. -/
  sample : ProbComp Seed
  /-- Generate the keys from the seed. -/
  keygen : Seed → OracleComp (TwoHashSpec R₁ R₂) (PK × SK)
  /-- Answer a signing request. -/
  sign : SK → Req → OracleComp (TwoHashSpec R₁ R₂) Resp
  /-- Verify a claimed forgery. -/
  verify : PK → F → OracleComp (TwoHashSpec R₁ R₂) Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  win : QueryLog (Req →ₒ Resp) → F → Bool

variable {R₁ R₂ Seed PK SK Req Resp F : Type}

/-- **The two hashes in the random-permutation model**: Keccak-256 over `π`
(`keccak256OverPermutation`), its digest read through `e₁`, and SHAKE256 over `π`
(`shake256OverPermutation`), its 126 bytes read through `e₂`. -/
def twoHashOverPermutation (e₁ : DigestBytes ≃ R₁) (e₂ : WideBytes ≃ R₂) :
    QueryImpl (TwoHashSpec R₁ R₂) (OracleComp RandomPermutationOracles)
  | .inl m => e₁ <$> keccak256OverPermutation m
  | .inr m => e₂ <$> shake256OverPermutation m

variable (e₁ : DigestBytes ≃ R₁) (e₂ : WideBytes ≃ R₂)

/-- The signing oracle in the random-permutation model. -/
def loggedSigningOracleWithHash (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) :=
  QueryImpl.withLogging fun r ↦ simulateQ (twoHashOverPermutation e₁ e₂) (S.sign sk r)

/-- **The RPM game**: the game with the two hashes Keccak-256 and SHAKE256 over the permutation,
and an adversary that queries `π` and `π⁻¹`. -/
noncomputable def forgeryGameWithHash (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ (twoHashOverPermutation e₁ e₂) (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
      loggedSigningOracleWithHash e₁ e₂ S sk) (main pk)).run
  let verified ← simulateQ (twoHashOverPermutation e₁ e₂) (S.verify pk forgery)
  return S.win log forgery && verified

/-- **A two-hash scheme over `π`**: its algorithms with each Keccak-256 query answered by
Keccak-256 over `π`, read through `e₁`, and each SHAKE256 query by SHAKE256 over `π`, read to 126
bytes through `e₂` (`twoHashOverPermutation`). -/
def SchemeWithTwoHashes.overPermutation (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) :
    Scheme Seed PK SK Req Resp F where
  sampleSeed := S.sample
  generateKeys seed := simulateQ (twoHashOverPermutation e₁ e₂) (S.keygen seed)
  sign sk r := simulateQ (twoHashOverPermutation e₁ e₂) (S.sign sk r)
  verify pk f := simulateQ (twoHashOverPermutation e₁ e₂) (S.verify pk f)
  winningCondition := S.win

end SufCma

end Common

end
