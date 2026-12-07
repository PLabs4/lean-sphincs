module

public import leanSphincs.Model.TwoHashes
public import leanSphincs.Proof.Transfer.PiOnly
public import leanSphincs.Proof.Transfer.Linear

-- Common/WithHashBridge.lean
section

@[expose] public section

/-!
# The statement's SUF-CMA game is the two-hash form, the hashes over `π`

The statement's game (`Model/SufCma.lean`) is of a scheme whose algorithms run over the model's
oracles, coins, `π` and `π⁻¹`; the proofs' form queries two hashes (`Model/TwoHashes.lean`). A two-hash
scheme with each query answered by Keccak-256 or SHAKE256 over `π`
(`SufCma.twoHashOverPermutation`) is a scheme of the statement's game
(`SufCma.SchemeWithTwoHashes.overPermutation`), whose game is the two-hash one
(`SufCma.forgeryGame_overPermutation`).

Changed from leanVM's `formal/common/Common/AdvBudget.lean` (its first part): two hashes instead of
one; its leanXMSS part is left out.
-/

open OracleComp OracleSpec

namespace Common.SufCma

variable {R₁ R₂ Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (e₂ : WideBytes ≃ R₂)

/-- The statement's game of a two-hash scheme over `π` is its two-hash game. -/
theorem forgeryGame_overPermutation (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    forgeryGame (S.overPermutation e₁ e₂) main = forgeryGameWithHash e₁ e₂ S main := rfl

/-- The permutation calls of a hash query over `π`: `⌊n / 136⌋ + 1` for an input of `n` bytes, of
either hash. -/
def hashPermutationCost : List UInt8 ⊕ List UInt8 → ℕ
  | .inl m => m.length / 136 + 1
  | .inr m => m.length / 136 + 1

/-- A hash query over `π` makes its `⌊n / 136⌋ + 1` permutation calls. -/
theorem twoHashOverPermutation_cost (t : List UInt8 ⊕ List UInt8) :
    QueryCostAtMost (twoHashOverPermutation e₁ e₂ t) permutationCallCost
      (hashPermutationCost t) := by
  rcases t with m | m
  · exact isWeightBound_map _ (isWeightBound_map _ (keccak256With_cost m))
  · exact isWeightBound_map _ (shake256With_cost m)

/-- **The permutation calls of a two-hash computation over `π`** are at most its hash queries'
(`hashPermutationCost`): a bound for the hypotheses `hK`, `hs`, `hV` of
`stronglyUnforgeable_of_romBoundAdv` and `forgeryGame_cost` from a bound on the hash queries of the
scheme's algorithms. -/
theorem simulateQ_twoHashOverPermutation_cost {β : Type} {X : OracleComp (TwoHashSpec R₁ R₂) β}
    {Q : ℕ} (h : QueryCostAtMost X hashPermutationCost Q) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation e₁ e₂) X) permutationCallCost Q :=
  isWeightBound_simulateQ _ _ _ (twoHashOverPermutation_cost e₁ e₂) h

end Common.SufCma

end

end

-- Common/AdvBudget.lean
section

@[expose] public section

/-!
# SUF-CMA security at the adversary's own count, with two hash functions

The statement's `StronglyUnforgeable` charges an adversary for its own calls of `π` and `π⁻¹`
only: key generation, the signer's answers and the forgery's verification are the game's. This
file moves a random-oracle bound of the same shape (`RomBoundAdv`: at most `q` hash calls of the
adversary itself, of either hash, and at most `maxRequests` signing requests, success at most
`(q + slack) / 2^bits`) to the statement's model:

* `forgeryGame_le_rom`, `rpm_bound`: the statement's game against the ROM game, at the game's total
  of permutation calls `Q`, the cost `Q² / 2^509` of the sponge's indifferentiability explicit;
* `stronglyUnforgeable_of_romBoundAdv`: the statement's adversary, read with the hash oracle
  (`embedS`), on bytes (`relabelS`) and with its permutation queries answered by the
  indifferentiability simulator (`romAdv`), is a ROM adversary with the same own calls and the
  same requests (`romAdvOf_advHashCalls`, `romAdvOf_requestCalls`); worst-case bounds on key
  generation, the signer and the verifier (`forgeryGame_cost`) keep the game's total `Q` below
  `2^(k + 1)`, so that `Q² / 2^509` is less than one unit `2^-bits`.

Changed from leanVM's `formal/common/Common/AdvBudget.lean`: the scheme has two hashes
(`SchemeWithTwoHashes`), the random-oracle bound is for two independent random oracles, and the ROM
adversary is `Common.SufCma.romAdv` of `Proof/Transfer/Signature.lean`; the end theorem's cap `2^128` is a
parameter `2^k` (leanVM's is `k = 128`), and `forgeryGame_le_rom` and `rpm_bound` are added;
leanVM's kept-key and static-swap forms are left out.
-/

open OracleComp OracleSpec MeasureTheory
open LeanVM.Rpm
open scoped ENNReal

namespace Common

section Weight

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {α : Type}

/-- **A weight's bound scales.** -/
theorem QueryCostAtMost.mul_weight {oa : OracleComp spec α} {w : ι → ℕ} {a : ℕ} (k : ℕ)
    (h : QueryCostAtMost oa w a) : QueryCostAtMost oa (fun t ↦ k * w t) (k * a) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x => trivial
  | query_bind t k' ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    refine ⟨Nat.mul_le_mul_left k h.1, fun u ↦ ?_⟩
    rw [← Nat.mul_sub]
    exact ih u (h.2 u)

/-- **Weight bounds through a writer simulation.** -/
theorem isWeightBound_run_simulateQ_writer {L : Type} [EmptyCollection L] [Append L]
    [LawfulAppend L] (impl : QueryImpl spec (WriterT L (OracleComp spec'))) (w : ι → ℕ)
    (w' : ι' → ℕ) (hstep : ∀ t, QueryCostAtMost (impl t).run w' (w t))
    {oa : OracleComp spec α} {Q : ℕ} (h : QueryCostAtMost oa w Q) :
    QueryCostAtMost (simulateQ impl oa).run w' Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, WriterT.run_bind']
    exact ((hstep t).bind fun z ↦ isWeightBound_map _ (ih z.1 (h.2 z.1))).mono (by omega)

end Weight

namespace SufCma

variable {R₁ R₂ Seed PK SK Req Resp F : Type} [SampleableType R₁] [SampleableType R₂]

/-! ## The bound at the adversary's own count, in the random-oracle model -/

/-- An adversary's own hash calls: a call of either hash one; a coin and a signing request
nothing. -/
def advHashCalls : (ℕ ⊕ (List UInt8 ⊕ List UInt8)) ⊕ Req → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- An adversary's signing requests: one each. -/
def requestCalls : (ℕ ⊕ (List UInt8 ⊕ List UInt8)) ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- **A random-oracle bound at the adversary's own count**, the two hashes two independent random
oracles: every ROM adversary that itself makes at most `q` hash calls, of either hash, and at most
`maxRequests` signing requests on every path, whatever the answers, wins with probability at most
`(q + slack) / 2^bits`. Key generation, the signer's answers and the forgery's verification are not
charged to `q`. -/
def RomBoundAdv (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (bits slack maxRequests : ℕ) : Prop :=
  ∀ q (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F),
    (∀ pk, QueryCostAtMost (main pk) advHashCalls q) →
    (∀ pk, QueryCostAtMost (main pk) requestCalls maxRequests) →
      Pr{let r ← romExperiment S main}[r.1 = true] ≤
        ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞)

/-! ## The adversary's calls through its readings -/

/-- The adversary's own calls with the hash oracle: the hash, `π` and `π⁻¹` one each. -/
def advCallsH : KSpecH.Domain ⊕ Req → ℕ
  | .inl t => oracleCalls t
  | .inr _ => 0

/-- Its signing requests with the hash oracle. -/
def requestCallsH : KSpecH.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The adversary's own calls on bytes. -/
def advCallsB : KSpecB.Domain ⊕ Req → ℕ
  | .inl t => oracleCallsB t
  | .inr _ => 0

/-- Its signing requests on bytes. -/
def requestCallsB : KSpecB.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The adversary's own calls among the mixed oracles: the two hashes and the transfer's oracle,
one each. -/
def advCallsM : (ℕ ⊕ ((List UInt8 ⊕ List UInt8) ⊕ HashInput)) ⊕ Req → ℕ
  | .inl t => mixedCalls t
  | .inr _ => 0

/-- Its signing requests among the mixed oracles. -/
def requestCallsM : (ℕ ⊕ ((List UInt8 ⊕ List UInt8) ⊕ HashInput)) ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

omit [SampleableType R₁] [SampleableType R₂] in
theorem embedS_advCalls (t : RandomPermutationOracles.Domain ⊕ Req) :
    QueryCostAtMost (embedS (Resp := Resp) t) advCallsH (adversaryPermutationCost t) := by
  rcases t with (n | q) | r <;> simp only [embedS, embed, simulateQ_spec_query] <;>
    exact (isWeightBound_query _ _).mono (by
      simp [advCallsH, oracleCalls, adversaryPermutationCost, permutationCallCost])

omit [SampleableType R₁] [SampleableType R₂] in
theorem embedS_requests (t : RandomPermutationOracles.Domain ⊕ Req) :
    QueryCostAtMost (embedS (Resp := Resp) t) requestCallsH (signingRequestCost t) := by
  rcases t with (n | q) | r <;> simp only [embedS, embed, simulateQ_spec_query] <;>
    exact (isWeightBound_query _ _).mono (by simp [requestCallsH, signingRequestCost])

omit [SampleableType R₁] [SampleableType R₂] in
theorem relabelS_advCalls (t : KSpecH.Domain ⊕ Req) :
    QueryCostAtMost (relabelS (Resp := Resp) t) advCallsB (advCallsH t) := by
  rcases t with (n | m | q) | r
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, oracleCallsB, advCallsH, oracleCalls])
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, oracleCallsB, advCallsH, oracleCalls])
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [advCallsB, oracleCallsB, advCallsH, oracleCalls]))
  · simp only [relabelS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, advCallsH])

omit [SampleableType R₁] [SampleableType R₂] in
theorem relabelS_requests (t : KSpecH.Domain ⊕ Req) :
    QueryCostAtMost (relabelS (Resp := Resp) t) requestCallsB (requestCallsH t) := by
  rcases t with (n | m | q) | r
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsB, requestCallsH]))
  · simp only [relabelS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])

variable (e₁ : DigestBytes ≃ R₁) (e₂ : WideBytes ≃ R₂)

omit [SampleableType R₁] [SampleableType R₂] in
/-- The transfer's oracles among the mixed ones: a hash call is an own call. -/
theorem ofKS_advCallsM (t : KRom.Domain) :
    QueryCostAtMost (ofKS (R₁ := R₁) (R₂ := R₂) (Req := Req) (Resp := Resp) t) advCallsM
      (romCalls t) := by
  rcases t with n | m
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsM, mixedCalls, romCalls])
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsM, mixedCalls, romCalls])

omit [SampleableType R₁] [SampleableType R₂] in
/-- The transfer's oracles make no signing request. -/
theorem ofKS_requestCallsM (t : KRom.Domain) :
    QueryCostAtMost (ofKS (R₁ := R₁) (R₂ := R₂) (Req := Req) (Resp := Resp) t) requestCallsM 0 := by
  rcases t with n | m
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsM])
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsM])

omit [SampleableType R₁] [SampleableType R₂] in
theorem simAdvM_advCallsM (t : KSpecB.Domain ⊕ Req) (s : SimState WideBytes KRest KCap) :
    QueryCostAtMost ((simAdvM (R₁ := R₁) (R₂ := R₂) (Req := Req) (Resp := Resp) t).run s)
      advCallsM (advCallsB t) := by
  rcases t with t | r
  · exact isWeightBound_simulateQ _ _ _ ofKS_advCallsM (isWeightBound_idealImpl t s)
  · show QueryCostAtMost ((fun a ↦ (a, s)) <$>
      (liftM ((Mixed R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [advCallsM, advCallsB]))

omit [SampleableType R₁] [SampleableType R₂] in
theorem simAdvM_requestCallsM (t : KSpecB.Domain ⊕ Req) (s : SimState WideBytes KRest KCap) :
    QueryCostAtMost ((simAdvM (R₁ := R₁) (R₂ := R₂) (Req := Req) (Resp := Resp) t).run s)
      requestCallsM (requestCallsB t) := by
  rcases t with t | r
  · exact isWeightBound_simulateQ _ (fun _ ↦ 0) _ ofKS_requestCallsM
      (QueryCostAtMost.zero_weight _)
  · show QueryCostAtMost ((fun a ↦ (a, s)) <$>
      (liftM ((Mixed R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsM, requestCallsB]))

/-- A mixed query read in the two-oracle model makes its own hash calls. -/
theorem toNS_advHashCalls (t : (Mixed R₁ R₂).Domain ⊕ Req)
    (c : (List UInt8 →ₒ ExtBytes).QueryCache) :
    QueryCostAtMost ((toNS (Req := Req) (Resp := Resp) e₁ e₂ t).run c) advHashCalls
      (advCallsM t) := by
  rcases t with t | r
  · show QueryCostAtMost (simulateQ (fun u ↦
        liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
        QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
          ((toN e₁ e₂ t).run c)) advHashCalls (mixedCalls t)
    exact isWeightBound_simulateQ _ hashCalls advHashCalls
      (fun u ↦ (isWeightBound_query advHashCalls (.inl u)).mono (by
        rcases u with n | m <;> simp [advHashCalls, hashCalls])) (isWeightBound_toN e₁ e₂ t c)
  · show QueryCostAtMost ((fun a ↦ (a, c)) <$>
      (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [advHashCalls, advCallsM]))

/-- A mixed query read in the two-oracle model makes its own signing requests. -/
theorem toNS_requestCalls (t : (Mixed R₁ R₂).Domain ⊕ Req)
    (c : (List UInt8 →ₒ ExtBytes).QueryCache) :
    QueryCostAtMost ((toNS (Req := Req) (Resp := Resp) e₁ e₂ t).run c) requestCalls
      (requestCallsM t) := by
  rcases t with t | r
  · show QueryCostAtMost (simulateQ (fun u ↦
        liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
        QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
          ((toN e₁ e₂ t).run c)) requestCalls 0
    exact isWeightBound_simulateQ _ (fun _ ↦ 0) requestCalls
      (fun u ↦ (isWeightBound_query requestCalls (.inl u)).mono (by simp [requestCalls]))
      (QueryCostAtMost.zero_weight _)
  · show QueryCostAtMost ((fun a ↦ (a, c)) <$>
      (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCalls, requestCallsM]))

/-- The statement's adversary read as a ROM adversary of the two random oracles. -/
noncomputable def romAdvOf (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F :=
  romAdv e₁ e₂ fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))

/-- **The ROM adversary makes the statement adversary's own calls.** -/
theorem romAdvOf_advHashCalls
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (q : ℕ) (pk : PK)
    (h : QueryCostAtMost (main pk) adversaryPermutationCost q) :
    QueryCostAtMost (romAdvOf e₁ e₂ main pk) advHashCalls q := by
  have h1 := isWeightBound_simulateQ _ _ _ embedS_advCalls h
  have h2 := isWeightBound_simulateQ _ _ _ relabelS_advCalls h1
  have h3 : QueryCostAtMost (mixedAdv (R₁ := R₁) (R₂ := R₂)
      (fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))) pk) advCallsM q :=
    isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ simAdvM_advCallsM h2 _)
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ (toNS_advHashCalls e₁ e₂) h3 _)

/-- **The ROM adversary makes the statement adversary's signing requests.** -/
theorem romAdvOf_requestCalls
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (n : ℕ) (pk : PK)
    (h : QueryCostAtMost (main pk) signingRequestCost n) :
    QueryCostAtMost (romAdvOf e₁ e₂ main pk) requestCalls n := by
  have h1 := isWeightBound_simulateQ _ _ _ embedS_requests h
  have h2 := isWeightBound_simulateQ _ _ _ relabelS_requests h1
  have h3 : QueryCostAtMost (mixedAdv (R₁ := R₁) (R₂ := R₂)
      (fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))) pk) requestCallsM n :=
    isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ simAdvM_requestCallsM h2 _)
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ (toNS_requestCalls e₁ e₂) h3 _)

/-! ## The game's total permutation calls -/

/-- **The game's permutation calls**: key generation's, the adversary's own, its requests' and the
verification's, from worst-case bounds on each. -/
theorem forgeryGame_cost (scheme : Scheme Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) {K s V q n : ℕ}
    (hK : ∀ seed, QueryCostAtMost (scheme.generateKeys seed) permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost (scheme.sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost (scheme.verify pk f) permutationCallCost V)
    (hq : ∀ pk, QueryCostAtMost (main pk) adversaryPermutationCost q)
    (hn : ∀ pk, QueryCostAtMost (main pk) signingRequestCost n) :
    QueryCostAtMost (forgeryGame scheme main) permutationCallCost (K + (q + s * n) + V) := by
  unfold forgeryGame
  have h0 := isWeightBound_liftM_probComp permutationCallCost (fun _ ↦ rfl) scheme.sampleSeed
  have hrest : ∀ keys : PK × SK, QueryCostAtMost (do
      let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
        (simulateQ
          (QueryImpl.ofLift RandomPermutationOracles
            (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign keys.2)) (main keys.1)).run
      let verified ← scheme.verify keys.1 forgery
      return scheme.winningCondition log forgery && verified) permutationCallCost
        ((q + s * n) + V) := by
    rintro ⟨pk, sk⟩
    have hw : QueryCostAtMost (main pk)
        (fun t ↦ adversaryPermutationCost t + s * signingRequestCost t) (q + s * n) :=
      (hq pk).add_weight ((hn pk).mul_weight s)
    have hphase := isWeightBound_run_simulateQ_writer
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
        QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign sk))
      (fun t ↦ adversaryPermutationCost t + s * signingRequestCost t) permutationCallCost
      (fun t ↦ by
        rcases t with t | r
        · show QueryCostAtMost ((fun u ↦ (u, (∅ : QueryLog (Req →ₒ Resp)))) <$>
            (liftM (RandomPermutationOracles.query t) : OracleComp _ _)) _ _
          exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
            simp [adversaryPermutationCost, signingRequestCost]))
        · have h := isWeightBound_map (fun u ↦ (u, [(⟨r, u⟩ : (_ : Req) × Resp)])) (hs sk r)
          simpa [adversaryPermutationCost, signingRequestCost] using h) hw
    exact hphase.bind fun z ↦ (hV pk z.1).bind fun _ ↦ isWeightBound_pure _ _ 0
  have := h0.bind fun seed ↦ (hK seed).bind hrest
  refine this.mono (by omega)

/-! ## The end theorem -/

/-- `(q + slack) / 2^bits + Q² / 2^509 ≤ (q + slack + 1) · 2^-bits` for `Q ≤ 2^(k + 1)` and
`2k + 2 + bits ≤ 509` (leanVM's lemma is the case `k = 128`, `bits ≤ 128`). -/
theorem add_sq_le_succ {q slack Q bits k : ℕ} (hQ : Q ≤ 2 ^ (k + 1))
    (hk : 2 * k + 2 + bits ≤ 509) :
    ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤
      ((q : ℝ≥0∞) + ((slack + 1 : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  have h1 : ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞) =
      ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  have he : k + 1 + (508 - k) = 509 := by omega
  have he' : k + 1 + (507 - 2 * k) = 508 - k := by omega
  have h2 : (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (2 : ℝ≥0∞)⁻¹ ^ bits :=
    calc (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 = (Q : ℝ≥0∞) ^ 2 / 2 ^ (k + 1 + (508 - k)) := by rw [he]
      _ ≤ (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (508 - k) :=
          sq_div_le_mul_inv_pow (k := k + 1) (508 - k) hQ
      _ ≤ (2 : ℝ≥0∞) ^ (k + 1) * (2 : ℝ≥0∞)⁻¹ ^ (508 - k) := by
          gcongr
          exact_mod_cast hQ
      _ = (2 : ℝ≥0∞)⁻¹ ^ (507 - 2 * k) := by
          rw [← he']
          exact two_pow_mul_inv_pow (k + 1) (507 - 2 * k)
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ bits := inv_two_pow_le_of_le (by omega)
  rw [h1]
  calc ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509
      ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits + (2 : ℝ≥0∞)⁻¹ ^ bits := by gcongr
    _ = ((q : ℝ≥0∞) + ((slack + 1 : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
        push_cast
        ring

/-- The bound `(Q + 1) · 2^-bits` past `Q = 2^k`, for `bits ≤ k`: it is at least one, so every
probability `p` meets it (leanVM's `le_succ_mul_inv_two_pow_of_lt` is the case `k = 128`). -/
theorem le_succ_mul_inv_two_pow_of_pow_lt {p : ℝ≥0∞} (hp : p ≤ 1) {Q bits k : ℕ} (hb : bits ≤ k)
    (hQ : 2 ^ k < Q) : p ≤ ((Q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  refine hp.trans (one_le_mul_inv_two_pow ?_)
  calc (2 : ℝ≥0∞) ^ bits ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hb
    _ ≤ (Q : ℝ≥0∞) := by exact_mod_cast hQ.le
    _ ≤ (Q : ℝ≥0∞) + 1 := le_self_add

/-- **The random-permutation model against the random-oracle model, in the statement's model**
(`rpm_le_romH` for an adversary that queries `π` and `π⁻¹` alone). For an adversary of the
statement's game whose game makes at most `Q` calls of `π` and `π⁻¹` on every path, the honest
parties' included (a hash of `n` bytes is `⌊n / 136⌋ + 1` of them, for either function), the ROM
adversary `romAdvOf e₁ e₂ main` wins the ROM game, whose two hashes are two independent random
oracles, with probability at least the statement's minus `Q² / 2^509`, and its ROM experiment makes
at most `Q` hash calls on every outcome. -/
theorem forgeryGame_le_rom (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (forgeryGame (S.overPermutation e₁ e₂) main) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGame (S.overPermutation e₁ e₂) main)}[b = true] ≤
        Pr{let r ← romExperiment S (romAdvOf e₁ e₂ main)}[r.1 = true] +
          (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      ∀ r ∈ support (romExperiment S (romAdvOf e₁ e₂ main)), r.2 ≤ Q := by
  have hQH : QueryCostAtMost (rpmGameH e₁ e₂ S fun pk ↦ simulateQ embedS (main pk))
      permCallsH Q := by
    have h := hQ
    rw [forgeryGame_overPermutation, rpmGame_eq_expand, isWeightBound_expand_iff] at h
    exact h
  have hprob :
      Pr{let b ← runWithRandomPermutation (forgeryGame (S.overPermutation e₁ e₂) main)}[b = true] =
        Pr{let b ← rpmExperimentH e₁ e₂ S fun pk ↦ simulateQ embedS (main pk)}[b = true] := by
    rw [forgeryGame_overPermutation, rpmGame_eq_expand, runK_expand]
    rfl
  rw [hprob]
  exact rpm_le_romH e₁ e₂ S _ Q Q (hQH.mono_weight oracleCalls_le_permCallsH) hQH

/-- **A random-oracle bound in the total number of hash calls, in the random-permutation model.**
If every ROM adversary whose experiment makes at most `q` hash calls on every outcome (the honest
parties' included, of either hash, the two hashes two independent random oracles) wins with
probability at most `ε q`, then every adversary of the statement's game (it queries `π` and `π⁻¹`;
Keccak-256 and SHAKE256 are the sponges over `π`) whose game makes at most `Q` calls of `π` and
`π⁻¹` on every path, the honest parties' included, wins with probability at most
`ε Q + Q² / 2^509`. -/
theorem rpm_bound (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (ε : ℕ → ℝ≥0∞)
    (hrom : ∀ (q : ℕ) (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F),
      (∀ r ∈ support (romExperiment S main), r.2 ≤ q) →
        Pr{let r ← romExperiment S main}[r.1 = true] ≤ ε q)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (forgeryGame (S.overPermutation e₁ e₂) main) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGame (S.overPermutation e₁ e₂) main)}[b = true] ≤
      ε Q + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  obtain ⟨h1, h2⟩ := forgeryGame_le_rom e₁ e₂ S main Q hQ
  exact h1.trans (add_le_add (hrom Q _ h2) le_rfl)

/-- **SUF-CMA security at the adversary's own count, from the random-oracle bound.** A scheme with
two hashes whose ROM experiment, the hashes two independent random oracles, is won with probability
at most `(q + slack) / 2^bits` by every adversary making `q` hash calls itself and `maxRequests`
signing requests, and whose key generation, signer and verifier over `π` (Keccak-256 and SHAKE256
the sponges over `π`) make at most `K`, `s` per request and `V` permutation calls on every path,
with `K + maxRequests · s + V ≤ 2^k` for some `k` with `bits ≤ k` and `2k + 2 + bits ≤ 509`, is
strongly unforgeable over `π` at `bits` bits with the constant `slack + 1`: the adversary itself
makes `q` calls of `π` and `π⁻¹`. (leanVM's theorem is the case `k = 128`; such a `k` exists for
`bits ≤ 169`.) -/
theorem stronglyUnforgeable_of_romBoundAdv (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    {bits slack maxRequests K s V k : ℕ} (hbits : bits ≤ k) (hk : 2 * k + 2 + bits ≤ 509)
    (hrom : RomBoundAdv S bits slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost ((S.overPermutation e₁ e₂).generateKeys seed)
      permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost ((S.overPermutation e₁ e₂).sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost ((S.overPermutation e₁ e₂).verify pk f) permutationCallCost V)
    (hsmall : K + maxRequests * s + V ≤ 2 ^ k) :
    StronglyUnforgeable (S.overPermutation e₁ e₂) maxRequests (slack + 1) bits := by
  intro q main hq hn
  rcases le_or_gt q (2 ^ k) with hcap | hcap
  · set Q := K + (q + s * maxRequests) + V with hQdef
    have hQ : QueryCostAtMost (forgeryGame (S.overPermutation e₁ e₂) main) permutationCallCost Q :=
      forgeryGame_cost _ main hK hs hV hq hn
    have hQle : Q ≤ 2 ^ (k + 1) := by
      have h1 : s * maxRequests = maxRequests * s := Nat.mul_comm _ _
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    obtain ⟨h1, -⟩ := forgeryGame_le_rom e₁ e₂ S main Q hQ
    have hrom' := hrom q (romAdvOf e₁ e₂ main)
      (fun pk ↦ romAdvOf_advHashCalls e₁ e₂ main q pk (hq pk))
      (fun pk ↦ romAdvOf_requestCalls e₁ e₂ main maxRequests pk (hn pk))
    refine (h1.trans (add_le_add hrom' le_rfl)).trans ?_
    exact add_sq_le_succ hQle hk
  · have := le_succ_mul_inv_two_pow_of_pow_lt
      (p := Pr{let b ← runWithRandomPermutation (forgeryGame (S.overPermutation e₁ e₂) main)}[
        b = true])
      (prEvent_le_one _) hbits (Q := q + slack) (by omega)
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end SufCma

end Common
end

end
