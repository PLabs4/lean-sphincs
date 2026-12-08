module

public import Proof.Correctness.Transfer
public import Proof.Transfer.AdvBudget

@[expose] public section

/-!
# Runs that make few hash queries, or end in a marked cache

`CountOrBad Bad B X`: every run of `X` with the lazy random oracles, from every cache, makes at most
`B` hash queries or ends in a cache that `Bad` marks. A cache that holds more than a marked cache is
marked, so the bounds add along a computation (`CountOrBad.bind`). A computation that makes at most
`B` hash queries on every path has the property for every `Bad` (`CountOrBad.of_cost`). The ROM game
has it with the bounds of its parts (`countOrBad_romGame`), and then a win is a win within the
budget `B` or a run that ends in a marked cache (`prEvent_win_le_budget_add_bad`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.ShortSearches

open Model Transfer Correctness

section Generic

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)] {α β : Type}

/-- The counted run of a computation and then another. -/
theorem crun_bind (X : OracleComp (unifSpec + hs) α) (f : α → OracleComp (unifSpec + hs) β)
    (c : hs.QueryCache) :
    crun (X >>= f) c = crun X c >>= fun o ↦
      (fun o' : (β × ℕ) × hs.QueryCache ↦ ((o'.1.1, o.1.2 + o'.1.2), o'.2)) <$>
        crun (f o.1.1) o.2 := by
  unfold crun
  rw [QueryCap.counted_bind]
  simp only [simulateQ_bind, StateT.run_bind, bind_pure_comp, simulateQ_map, StateT.run_map]

/-- The cache of a counted run holds what the cache it started from holds. -/
theorem crun_le (X : OracleComp (unifSpec + hs) α) (c : hs.QueryCache)
    {o : (α × ℕ) × hs.QueryCache} (ho : o ∈ support (crun X c)) : c ≤ o.2 :=
  le_of_mem_support_run _ c ho

/-- From every cache, a run makes at most `B` hash queries or ends in a cache marked `Bad`. -/
def CountOrBad (Bad : hs.QueryCache → Prop) (B : ℕ) (X : OracleComp (unifSpec + hs) α) : Prop :=
  ∀ c : hs.QueryCache, ∀ o ∈ support (crun X c), o.1.2 ≤ B ∨ Bad o.2

variable {Bad : hs.QueryCache → Prop}

theorem CountOrBad.pure (a : α) (B : ℕ) :
    CountOrBad Bad B (pure a : OracleComp (unifSpec + hs) α) := by
  intro c o ho
  rw [crun_pure, support_pure, Set.mem_singleton_iff] at ho
  subst ho
  exact Or.inl (Nat.zero_le _)

theorem CountOrBad.mono {X : OracleComp (unifSpec + hs) α} {B B' : ℕ} (h : CountOrBad Bad B X)
    (hB : B ≤ B') : CountOrBad Bad B' X :=
  fun c o ho ↦ (h c o ho).imp (fun h ↦ h.trans hB) id

theorem CountOrBad.bind (hBad : ∀ c c' : hs.QueryCache, c ≤ c' → Bad c → Bad c')
    {X : OracleComp (unifSpec + hs) α} {f : α → OracleComp (unifSpec + hs) β} {B₁ B₂ : ℕ}
    (h₁ : CountOrBad Bad B₁ X) (h₂ : ∀ a, CountOrBad Bad B₂ (f a)) :
    CountOrBad Bad (B₁ + B₂) (X >>= f) := by
  intro c o ho
  rw [crun_bind, mem_support_bind_iff] at ho
  obtain ⟨w, hw, ho⟩ := ho
  rw [support_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rcases h₁ c w hw with h | h
  · rcases h₂ w.1.1 w.2 o' ho' with h' | h'
    · exact Or.inl (Nat.add_le_add h h')
    · exact Or.inr h'
  · exact Or.inr (hBad w.2 o'.2 (crun_le (f w.1.1) w.2 ho') h)

theorem CountOrBad.map {X : OracleComp (unifSpec + hs) α} {B : ℕ} (f : α → β)
    (h : CountOrBad Bad B X) : CountOrBad Bad B (f <$> X) := by
  intro c o ho
  rw [← bind_pure_comp, crun_bind, mem_support_bind_iff] at ho
  obtain ⟨w, hw, ho⟩ := ho
  rw [crun_pure, map_pure, support_pure, Set.mem_singleton_iff] at ho
  subst ho
  exact h c w hw

/-- A computation that makes at most `B` hash queries on every path. -/
theorem CountOrBad.of_cost (X : OracleComp (unifSpec + hs) α) :
    ∀ B : ℕ, QueryCostAtMost X (hashWeight (hs := hs)) B → CountOrBad Bad B X := by
  induction X using OracleComp.inductionOn with
  | pure a => exact fun B _ ↦ CountOrBad.pure a B
  | query_bind t k ih =>
    intro B h c o ho
    rw [isWeightBound_query_bind_iff] at h
    rw [crun_query_bind, mem_support_bind_iff] at ho
    obtain ⟨w, -, ho⟩ := ho
    rw [support_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    rcases ih w.1 _ (h.2 w.1) w.2 o' ho' with h' | h'
    · left
      have := h.1
      show hashWeight t + o'.1.2 ≤ B
      omega
    · exact Or.inr h'

/-- With no cache marked, the bound holds on every run. -/
theorem CountOrBad.count_le {X : OracleComp (unifSpec + hs) α} {B : ℕ}
    (h : CountOrBad (fun _ : hs.QueryCache ↦ False) B X) (c : hs.QueryCache)
    {o : (α × ℕ) × hs.QueryCache} (ho : o ∈ support (crun X c)) : o.1.2 ≤ B :=
  (h c o ho).resolve_right id

/-- The steps of a simulation into a logging computation, each within its weight. -/
theorem CountOrBad.run_simulateQ_writer (hBad : ∀ c c' : hs.QueryCache, c ≤ c' → Bad c → Bad c')
    {ι' : Type} {spec : OracleSpec.{0, 0} ι'} {L : Type} [EmptyCollection L] [Append L]
    [LawfulAppend L] (impl : QueryImpl spec (WriterT L (OracleComp (unifSpec + hs)))) (w : ι' → ℕ)
    (hstep : ∀ t, CountOrBad Bad (w t) (impl t).run)
    {oa : OracleComp spec α} {Q : ℕ} (h : QueryCostAtMost oa w Q) :
    CountOrBad Bad Q (simulateQ impl oa).run := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a =>
    simp only [simulateQ_pure, WriterT.run_pure]
    exact CountOrBad.pure _ Q
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, WriterT.run_bind']
    exact ((hstep t).bind hBad fun z ↦ (ih z.1 (h.2 z.1)).map _).mono (by omega)

end Generic

section TwoHash

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} [SampleableType R₁] [SampleableType R₂]
  {α β : Type} {Bad : (RoSpec R₁ R₂).QueryCache → Prop}

omit [SampleableType R₁] [SampleableType R₂] in
/-- A hash call of the scheme is one query of the random oracles, at most its permutation calls. -/
theorem hashW_cost (cut : K → R₂ → R₂) (len : K → ℕ) (t : (TwoHashSpec R₁ R₂ K).Domain) :
    QueryCostAtMost (hashW cut t) (hashWeight (hs := RoSpec R₁ R₂)) (hashPermutationCost len t) := by
  rcases t with m | ⟨m, k⟩
  · exact (isWeightBound_query _ _).mono (by simp [hashWeight, IsHash, hashPermutationCost])
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp only [hashWeight, IsHash, hashPermutationCost]
      simp
      omega))

/-- A computation of the scheme with the random oracles makes at most its permutation calls. -/
theorem CountOrBad.of_twoHash (cut : K → R₂ → R₂) (len : K → ℕ)
    {oa : OracleComp (TwoHashSpec R₁ R₂ K) α} {B : ℕ}
    (h : QueryCostAtMost oa (hashPermutationCost len) B) :
    CountOrBad Bad B (simulateQ (hashW cut) oa) :=
  CountOrBad.of_cost _ B (isWeightBound_simulateQ _ _ _ (hashW_cost cut len) h)

/-- The ROM game: key generation within `Kg`, each signature within `X`, the verification within
`V`, and an adversary of at most `q` hash calls and `n` requests. -/
theorem countOrBad_romGame
    (hBad : ∀ c c' : (RoSpec R₁ R₂).QueryCache, c ≤ c' → Bad c → Bad c')
    (cut : K → R₂ → R₂) (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) {Kg X V q n : ℕ}
    (hK : ∀ seed, CountOrBad Bad Kg (simulateQ (hashW cut) (S.keygen seed)))
    (hX : ∀ sk r, CountOrBad Bad X (simulateQ (hashW cut) (S.sign sk r)))
    (hV : ∀ pk f, CountOrBad Bad V (simulateQ (hashW cut) (S.verify pk f)))
    (hq : ∀ pk, QueryCostAtMost (main pk) advHashCalls q)
    (hn : ∀ pk, QueryCostAtMost (main pk) requestCalls n) :
    CountOrBad Bad (Kg + (q + X * n) + V) (romGame cut S main) := by
  unfold romGame
  have h0 : CountOrBad Bad 0 (liftM S.sample : OracleComp (World R₁ R₂) Seed) :=
    CountOrBad.of_cost _ 0 (isWeightBound_liftM_probComp _ (fun _ ↦ rfl) S.sample)
  have hrest : ∀ keys : PK × SK, CountOrBad Bad ((q + X * n) + (V + 0)) (do
      let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
        (simulateQ (QueryImpl.ofLift (World R₁ R₂)
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle cut S keys.2)
          (main keys.1)).run
      let verified ← simulateQ (hashW cut) (S.verify keys.1 forgery)
      return S.win log forgery && verified) := by
    rintro ⟨pk, sk⟩
    have hw : QueryCostAtMost (main pk) (fun t ↦ advHashCalls t + X * requestCalls t)
        (q + X * n) := (hq pk).add_weight ((hn pk).mul_weight X)
    have hphase := CountOrBad.run_simulateQ_writer hBad
      (QueryImpl.ofLift (World R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle cut S sk)
      (fun t ↦ advHashCalls t + X * requestCalls t)
      (fun t ↦ by
        rcases t with t | r
        · show CountOrBad Bad _ ((fun u ↦ (u, (∅ : QueryLog (Req →ₒ Resp)))) <$>
            (liftM ((World R₁ R₂).query t) : OracleComp _ _))
          refine CountOrBad.map _ (CountOrBad.of_cost _ _ ((isWeightBound_query _ _).mono ?_))
          rcases t with n | s <;> simp [hashWeight, IsHash, advHashCalls, requestCalls]
        · have h := CountOrBad.map (fun u ↦ (u, [(⟨r, u⟩ : (_ : Req) × Resp)])) (hX sk r)
          simpa [advHashCalls, requestCalls, signingOracle] using h) hw
    exact hphase.bind hBad fun z ↦ (hV pk z.1).bind hBad fun _ ↦ CountOrBad.pure _ 0
  have := h0.bind hBad fun seed ↦ (hK seed).bind hBad hrest
  exact this.mono (by omega)

/-- The ROM experiment is the counted run of the ROM game from the empty cache. -/
theorem romExperiment_eq_crun (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) :
    romExperiment cut S main = Prod.fst <$> crun (romGame cut S main) ∅ :=
  congrArg (fun x ↦ Prod.fst <$> x)
    (countedImpl_run_eq (romGame cut S main) (∅ : (RoSpec R₁ R₂).QueryCache))

/-- A win is a win within the budget `B`, or a run that ends in a marked cache. -/
theorem prEvent_win_le_budget_add_bad (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) {B : ℕ}
    (h : CountOrBad Bad B (romGame cut S main)) :
    Pr{let r ← romExperiment cut S main}[r.1 = true] ≤
      Pr{let r ← romExperiment cut S main}[r.1 = true ∧ r.2 ≤ B] +
        Pr{let o ← crun (romGame cut S main) (∅ : (RoSpec R₁ R₂).QueryCache)}[Bad o.2] := by
  rw [romExperiment_eq_crun, prEvent_map, prEvent_map]
  set Y := crun (romGame cut S main) (∅ : (RoSpec R₁ R₂).QueryCache) with hY
  have h1 : Pr{let o ← Y}[o.1.1 = true] ≤
      Pr{let o ← Y}[(o.1.1 = true ∧ o.1.2 ≤ B) ∨ Bad o.2] := by
    refine prEvent_mono_of_support Y _ _ fun o ho hwin ↦ ?_
    rcases h ∅ o ho with hc | hb
    · exact Or.inl ⟨hwin, hc⟩
    · exact Or.inr hb
  have h2 : Pr{let o ← Y}[(o.1.1 = true ∧ o.1.2 ≤ B) ∨ Bad o.2] ≤
      Pr{let o ← Y}[o.1.1 = true ∧ o.1.2 ≤ B] + Pr{let o ← Y}[Bad o.2] :=
    prEvent_or_le Y (fun o ↦ o.1.1 = true ∧ o.1.2 ≤ B) (fun o ↦ Bad o.2)
  exact h1.trans h2

end TwoHash

end leanSphincs.ShortSearches

end
