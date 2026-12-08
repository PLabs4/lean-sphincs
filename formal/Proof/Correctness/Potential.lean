module

public import Proof.Signing.Sign
public import Proof.Base.Prelude

@[expose] public section

/-! A potential along a run with the lazy random oracle: a potential of the cache that grows by at
most `δ` in the mean at a fresh hash query grows by at most `q * δ` in the mean along a run of at most
`q` hash queries. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Correctness

open Model Transfer

section Generic

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)] {α : Type}

/-- A hash query, not a coin. -/
def IsHash (t : (unifSpec + hs).Domain) : Prop := t.isRight = true

instance : DecidablePred (IsHash (hs := hs)) := fun t ↦ by unfold IsHash; infer_instance

/-- One for a hash query, none for a coin. -/
def hashWeight (t : (unifSpec + hs).Domain) : ℕ := if IsHash t then 1 else 0

/-- A run with the lazy random oracle from a cache, with the number of its hash queries (`.1.2`),
cached ones included. -/
noncomputable def crun (X : OracleComp (unifSpec + hs) α) (c : hs.QueryCache) :
    ProbComp ((α × ℕ) × hs.QueryCache) :=
  (simulateQ hs.romImpl
    (QueryCap.counted (IsHash (hs := hs)) X)).run c

theorem crun_pure (a : α) (c : hs.QueryCache) :
    crun (pure a : OracleComp (unifSpec + hs) α) c = pure ((a, 0), c) := by
  simp [crun, QueryCap.counted_pure]

theorem crun_query_bind (t : (unifSpec + hs).Domain)
    (k : (unifSpec + hs).Range t → OracleComp (unifSpec + hs) α) (c : hs.QueryCache) :
    crun (liftM ((unifSpec + hs).query t) >>= k) c = (hs.romImpl t).run c >>= fun w ↦
      (fun o : (α × ℕ) × hs.QueryCache ↦
        ((o.1.1, hashWeight t + o.1.2), o.2)) <$> crun (k w.1) w.2 := by
  unfold crun
  rw [QueryCap.counted_query_bind]
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    bind_pure_comp, simulateQ_map, StateT.run_map]
  rfl

/-- The mean of the potential after one query of the run. -/
theorem tsum_step_le (Φ : hs.QueryCache → ℝ≥0∞) (δ : ℝ≥0∞)
    (hstep : ∀ (t : ι) (c : hs.QueryCache), c t = none →
      ∑' u, Pr{let v ← ($ᵗ hs.Range t : ProbComp (hs.Range t))}[v = u] * Φ (c.cacheQuery t u) ≤
        Φ c + δ)
    (t : (unifSpec + hs).Domain) (c : hs.QueryCache) :
    ∑' w, Pr{let y ← (hs.romImpl t).run c}[y = w] * Φ w.2 ≤
      Φ c + (hashWeight t : ℝ≥0∞) * δ := by
  rcases t with n | s
  · rw [roSim.run_apply_inl, tsum_prEvent_map_mul]
    simp only [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    simp [hashWeight, IsHash]
  · rw [romImpl_inr_run]
    rcases h : c s with _ | u
    · rw [roStep_of_none h, tsum_prEvent_bind_mul]
      simp only [tsum_prEvent_pure_mul]
      simpa [hashWeight, IsHash] using hstep s c h
    · rw [roStep_of_some h, tsum_prEvent_pure_mul]
      exact le_self_add

/-- A potential that grows by at most `δ` in the mean at a fresh hash query grows by at most
`q * δ` in the mean along a run of at most `q` hash queries. -/
theorem tsum_potential_crun (Φ : hs.QueryCache → ℝ≥0∞) (δ : ℝ≥0∞)
    (hstep : ∀ (t : ι) (c : hs.QueryCache), c t = none →
      ∑' u, Pr{let v ← ($ᵗ hs.Range t : ProbComp (hs.Range t))}[v = u] * Φ (c.cacheQuery t u) ≤
        Φ c + δ)
    (X : OracleComp (unifSpec + hs) α) :
    ∀ (q : ℕ) (c : hs.QueryCache), (∀ o ∈ support (crun X c), o.1.2 ≤ q) →
      ∑' o, Pr{let y ← crun X c}[y = o] * Φ o.2 ≤ Φ c + q * δ := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro q c _
    rw [crun_pure, tsum_prEvent_pure_mul]
    exact le_self_add
  | query_bind t k ih =>
    intro q c hq
    set wt : ℕ := hashWeight t with hwt
    have hsupp : ∀ w ∈ support ((hs.romImpl t).run c), ∀ o ∈ support (crun (k w.1) w.2),
        wt + o.1.2 ≤ q := by
      intro w hw o ho
      refine hq ((o.1.1, wt + o.1.2), o.2) ?_
      rw [crun_query_bind, mem_support_bind_iff]
      exact ⟨w, hw, by rw [support_map]; exact ⟨o, ho, rfl⟩⟩
    have hwq : wt ≤ q := by
      obtain ⟨w, hw⟩ := support_nonempty ((hs.romImpl t).run c)
      obtain ⟨o, ho⟩ := support_nonempty (crun (k w.1) w.2)
      have := hsupp w hw o ho
      omega
    rw [crun_query_bind, tsum_prEvent_bind_mul]
    calc ∑' w, Pr{let y ← (hs.romImpl t).run c}[y = w] *
          ∑' z, Pr{let y ← (fun o : (α × ℕ) × hs.QueryCache ↦
            ((o.1.1, wt + o.1.2), o.2)) <$> crun (k w.1) w.2}[y = z] * Φ z.2
        ≤ ∑' w, Pr{let y ← (hs.romImpl t).run c}[y = w] * (Φ w.2 + ((q - wt : ℕ) : ℝ≥0∞) * δ) := by
          refine tsum_le_tsum fun w ↦ ?_
          by_cases hw : w ∈ support ((hs.romImpl t).run c)
          · refine mul_le_mul' le_rfl ?_
            rw [tsum_prEvent_map_mul]
            exact ih w.1 (q - wt) w.2 fun o ho ↦ by have := hsupp w hw o ho; omega
          · rw [prEvent_eq_zero_of_not_mem_support _ hw, zero_mul, zero_mul]
      _ = (∑' w, Pr{let y ← (hs.romImpl t).run c}[y = w] * Φ w.2) + ((q - wt : ℕ) : ℝ≥0∞) * δ := by
          simp only [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      _ ≤ (Φ c + (wt : ℝ≥0∞) * δ) + ((q - wt : ℕ) : ℝ≥0∞) * δ :=
          add_le_add (tsum_step_le Φ δ hstep t c) le_rfl
      _ = Φ c + q * δ := by
          rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hwq]

end Generic

end leanSphincs.Correctness
