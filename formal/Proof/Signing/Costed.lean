module

public import Proof.Signing.Defs

@[expose] public section

/-! `withQueryCost`: its equations, and the query cost of a computation through it. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

theorem withQueryCost_pure (cost : ι → ℕ) (a : α) :
    withQueryCost cost (pure a : OracleComp spec α) = pure (a, 0) := rfl

theorem withQueryCost_query_bind (cost : ι → ℕ) (t : ι) (f : spec.Range t → OracleComp spec α) :
    withQueryCost cost (liftM (spec.query t) >>= f) = (do
      let u ← liftM (spec.query t)
      let r ← withQueryCost cost (f u)
      pure (r.1, cost t + r.2)) := rfl

theorem withQueryCost_bind (cost : ι → ℕ) (oa : OracleComp spec α) (f : α → OracleComp spec β) :
    withQueryCost cost (oa >>= f) = (do
      let r ← withQueryCost cost oa
      let s ← withQueryCost cost (f r.1)
      pure (s.1, r.2 + s.2)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [pure_bind, withQueryCost_pure, zero_add, Prod.mk.eta, bind_pure]
  | query_bind t k ih =>
      simp only [bind_assoc, withQueryCost_query_bind, ih, pure_bind, Nat.add_assoc]

theorem withQueryCost_map (cost : ι → ℕ) (oa : OracleComp spec α) (f : α → β) :
    withQueryCost cost (f <$> oa) = (fun r ↦ (f r.1, r.2)) <$> withQueryCost cost oa := by
  rw [show f <$> oa = oa >>= fun a ↦ pure (f a) from (bind_pure_comp f oa).symm,
    withQueryCost_bind]
  simp only [withQueryCost_pure, Nat.add_zero, bind_pure_comp, map_pure]

theorem fst_map_withQueryCost (cost : ι → ℕ) (oa : OracleComp spec α) :
    Prod.fst <$> withQueryCost cost oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [withQueryCost_pure, map_pure]
  | query_bind t k ih =>
      simp only [withQueryCost_query_bind, map_bind, map_pure]
      refine bind_congr fun u ↦ ?_
      rw [bind_pure_comp]
      exact ih u

/-- Counting does not change the cost. -/
theorem queryCostAtMost_withQueryCost (cost w : ι → ℕ) {oa : OracleComp spec α} {Q : ℕ}
    (h : QueryCostAtMost oa w Q) : QueryCostAtMost (withQueryCost cost oa) w Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
      rw [isWeightBound_query_bind_iff] at h
      rw [withQueryCost_query_bind, isWeightBound_query_bind_iff]
      refine ⟨h.1, fun u ↦ ?_⟩
      rw [bind_pure_comp]
      exact isWeightBound_map _ (ih u (h.2 u))

end leanSphincs.Signing
