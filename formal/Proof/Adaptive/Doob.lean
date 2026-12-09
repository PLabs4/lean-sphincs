module

public import Proof.Adaptive.Interface

@[expose] public section

/-! Two facts of the lazy random oracles. A run's mean does not move, on average, when the answer at
an uncached point is drawn first (`tsum_roMean_cacheQuery`): the mean of a run is a martingale of the
cache. A potential that does not grow on average at a fresh query, on caches that stay good, does not
grow along a run whose end caches are good (`tsum_supermartingale`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

section Generic

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)]

/-- Drawing the answer at an uncached point first does not change the mean of the output of a run. -/
theorem tsum_run_presample {β : Type} (X : OracleComp (unifSpec + hs) β) (f : β → ℝ≥0∞)
    (c : hs.QueryCache) (t : ι) (h : c t = none) :
    ∑' u, Pr{let v ← ($ᵗ hs.Range t : ProbComp (hs.Range t))}[v = u] *
      ∑' o, Pr{let y ← (simulateQ hs.romImpl X).run (c.cacheQuery t u)}[y = o] * f o.1 =
    ∑' o, Pr{let y ← (simulateQ hs.romImpl X).run c}[y = o] * f o.1 := by
  have hmean : ∀ {A B : ProbComp (β × hs.QueryCache)}, A =ᵈ B →
      ∑' o, Pr{let y ← A}[y = o] * f o.1 = ∑' o, Pr{let y ← B}[y = o] * f o.1 :=
    fun hAB ↦ tsum_congr fun o ↦ by rw [hAB.prEvent_eq]
  have e := hmean (run_query_bind_evalDistEq t X c)
  simp only [simulateQ_bind, StateT.run_bind, run_hq, roStep_of_none h, bind_assoc, pure_bind,
    simulateQ_pure, StateT.run_pure, tsum_prEvent_bind_mul, tsum_prEvent_pure_mul] at e
  rw [e]
  refine tsum_congr fun z ↦ ?_
  simp only [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- A potential that does not grow on average at a fresh query, on caches that stay good, does not grow
along a run whose end caches are all good. -/
theorem tsum_run_supermartingale {α : Type} (Φ : hs.QueryCache → ℝ≥0∞)
    (Good : hs.QueryCache → Prop) (hmono : ∀ c c', c ≤ c' → Good c' → Good c)
    (hstep : ∀ (t : ι) (c : hs.QueryCache), c t = none → (∀ u, Good (c.cacheQuery t u)) →
      ∑' u, Pr{let v ← ($ᵗ hs.Range t : ProbComp (hs.Range t))}[v = u] * Φ (c.cacheQuery t u) ≤
        Φ c)
    (X : OracleComp (unifSpec + hs) α) (c : hs.QueryCache)
    (hgood : ∀ o ∈ support ((simulateQ hs.romImpl X).run c), Good o.2) :
    ∑' o, Pr{let y ← (simulateQ hs.romImpl X).run c}[y = o] * Φ o.2 ≤ Φ c := by
  induction X using OracleComp.inductionOn generalizing c with
  | pure a => rw [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul]
  | query_bind t k ih =>
    have hrun : (simulateQ hs.romImpl (liftM ((unifSpec + hs).query t) >>= k)).run c =
        (hs.romImpl t).run c >>= fun w ↦ (simulateQ hs.romImpl (k w.1)).run w.2 := by
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hsub : ∀ w ∈ support ((hs.romImpl t).run c),
        ∀ o ∈ support ((simulateQ hs.romImpl (k w.1)).run w.2), Good o.2 :=
      fun w hw o ho ↦ hgood o (by rw [hrun, mem_support_bind_iff]; exact ⟨w, hw, ho⟩)
    rw [hrun, tsum_prEvent_bind_mul]
    calc _ ≤ ∑' w, Pr{let y ← (hs.romImpl t).run c}[y = w] * Φ w.2 := by
          refine tsum_le_tsum fun w ↦ ?_
          by_cases hw : w ∈ support ((hs.romImpl t).run c)
          · exact mul_le_mul' le_rfl (ih w.1 w.2 (hsub w hw))
          · rw [prEvent_eq_zero_of_not_mem_support _ hw, zero_mul, zero_mul]
      _ ≤ Φ c := by
          rcases t with n | s
          · rw [roSim.run_apply_inl, tsum_prEvent_map_mul]
            simp only [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, le_rfl]
          · rw [romImpl_inr_run]
            rcases h : c s with _ | u
            · rw [roStep_of_none h, tsum_prEvent_bind_mul]
              simp only [tsum_prEvent_pure_mul]
              refine hstep s c h fun u ↦ ?_
              have hw : ((u, c.cacheQuery s u) : hs.Range s × hs.QueryCache) ∈
                  support ((hs.romImpl (.inr s)).run c) := by
                rw [romImpl_inr_run, roStep_of_none h, mem_support_bind_iff]
                exact ⟨u, mem_support_uniformSample _, by simp⟩
              obtain ⟨o, ho⟩ := support_nonempty
                ((simulateQ hs.romImpl (k u)).run (c.cacheQuery s u))
              exact hmono _ _ (le_of_mem_support_run _ _ ho) (hsub _ hw o ho)
            · rw [roStep_of_some h, tsum_prEvent_pure_mul]

end Generic

variable [Params]

/-- One cache extends another: every answer of the first is in the second. -/
def CacheLE (c c' : Cache) : Prop :=
  ∀ t v, c t = some v → c' t = some v

/-- The mean of `f` over the output of a run of `X` with the two random oracles from the cache `c`. -/
noncomputable def roMean {β : Type} (X : OracleComp (World HashOutput ShakeOutput) β)
    (f : β → ℝ≥0∞) (c : Cache) : ℝ≥0∞ :=
  ∑' o, Pr{let y ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl X).run c}[y = o] * f o.1

/-- Drawing the answer at an uncached point first does not change the mean of a run. -/
theorem tsum_roMean_cacheQuery {β : Type} (X : OracleComp (World HashOutput ShakeOutput) β)
    (f : β → ℝ≥0∞) (c : Cache) (t : (RoSpec HashOutput ShakeOutput).Domain) (h : c t = none) :
    ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range t :
        ProbComp ((RoSpec HashOutput ShakeOutput).Range t))}[v = u] *
      roMean X f (c.cacheQuery t u) = roMean X f c :=
  tsum_run_presample X f c t h

/-- A potential that does not grow on average at a fresh query, on caches that stay good, does not grow
along a run whose end caches are all good. -/
theorem tsum_supermartingale {α : Type} (Φ : Cache → ℝ≥0∞) (Good : Cache → Prop)
    (hmono : ∀ c c', CacheLE c c' → Good c' → Good c)
    (hstep : ∀ (t : (RoSpec HashOutput ShakeOutput).Domain) (c : Cache), c t = none →
      (∀ u, Good (c.cacheQuery t u)) →
      ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range t :
          ProbComp ((RoSpec HashOutput ShakeOutput).Range t))}[v = u] *
        Φ (c.cacheQuery t u) ≤ Φ c)
    (X : OracleComp (World HashOutput ShakeOutput) α) (c : Cache)
    (hgood : ∀ o ∈ support ((simulateQ (RoSpec HashOutput ShakeOutput).romImpl X).run c), Good o.2) :
    ∑' o, Pr{let y ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl X).run c}[y = o] * Φ o.2 ≤
      Φ c :=
  tsum_run_supermartingale Φ Good (fun c c' h ↦ hmono c c' fun _ _ hv ↦ h hv) hstep X c hgood

end leanSphincs.Signing

end
