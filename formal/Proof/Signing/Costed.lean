module

public import Proof.Signing.Defs

@[expose] public section

/-! `withQueryCost`: its equations, and the permutation calls of a computation over hashes against the
weights of its hash calls. -/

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

/-- Counting twice and forgetting the inner count is counting once. -/
theorem map_withQueryCost_withQueryCost (cost cost' : ι → ℕ) (oa : OracleComp spec α) :
    (fun r : (α × ℕ) × ℕ ↦ (r.1.1, r.2)) <$> withQueryCost cost (withQueryCost cost' oa) =
      withQueryCost cost oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [withQueryCost_pure, map_pure]
  | query_bind t k ih =>
      rw [withQueryCost_query_bind cost', withQueryCost_query_bind cost,
        withQueryCost_query_bind cost]
      simp only [bind_pure_comp, withQueryCost_map, map_bind, Functor.map_map]
      refine bind_congr (m := OracleComp spec) fun u ↦ ?_
      rw [← ih u, Functor.map_map]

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

/-- The count of a run is at most a cost bound of the computation. -/
theorem count_le_of_queryCostAtMost {σ : Type} (so : QueryImpl spec (StateT σ ProbComp))
    (cost : ι → ℕ) {X : OracleComp spec α} {Q : ℕ} (h : QueryCostAtMost X cost Q) (s : σ) :
    ∀ z ∈ support ((simulateQ so (withQueryCost cost X)).run s), z.1.2 ≤ Q := by
  induction X using OracleComp.inductionOn generalizing Q s with
  | pure a =>
      intro z hz
      simp [withQueryCost_pure] at hz
      subst hz
      exact Nat.zero_le _
  | query_bind t k ih =>
      rw [isWeightBound_query_bind_iff] at h
      intro z hz
      rw [withQueryCost_query_bind] at hz
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨x, -, y, hy, rfl⟩ := hz
      have := ih x.1 (h.2 x.1) x.2 y hy
      have := h.1
      change cost t + y.1.2 ≤ Q
      omega

/-- The permutation calls and the weights counted in one run: the first are at most the second. -/
theorem count_le_weight {ι₁ σ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    (so : QueryImpl RandomPermutationOracles (StateT σ ProbComp))
    (impl : QueryImpl spec₁ (OracleComp RandomPermutationOracles)) (w : ι₁ → ℕ)
    (himpl : ∀ t, QueryCostAtMost (impl t) permutationCallCost (w t))
    (oa : OracleComp spec₁ α) (s : σ) :
    ∀ z ∈ support ((simulateQ so
        (withQueryCost permutationCallCost (simulateQ impl (withQueryCost w oa)))).run s),
      z.1.2 ≤ z.1.1.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
      intro z hz
      simp [withQueryCost_pure] at hz
      subst hz
      exact Nat.zero_le _
  | query_bind t k ih =>
      intro z hz
      rw [withQueryCost_query_bind] at hz
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, bind_pure_comp, withQueryCost_bind,
        withQueryCost_map, simulateQ_map, StateT.run_bind, StateT.run_map,
        support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨x, hx, y, ⟨y', hy', rfl⟩, rfl⟩ := hz
      have h1 := count_le_of_queryCostAtMost so permutationCallCost (himpl t) s x hx
      have h2 := ih x.1.1 x.2 y' hy'
      change x.1.2 + y'.1.2 ≤ w t + y'.1.1.2
      omega

/-- The permutation calls of a computation over hashes are at most the weights of its hash calls:
an event that grows with the count is no likelier for the first than for the second. -/
theorem prEvent_withQueryCost_simulateQ_le {ι₁ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    (impl : QueryImpl spec₁ (OracleComp RandomPermutationOracles)) (w : ι₁ → ℕ)
    (himpl : ∀ t, QueryCostAtMost (impl t) permutationCallCost (w t))
    (oa : OracleComp spec₁ α) (p : α → ℕ → Prop) (hp : ∀ a n n', n ≤ n' → p a n → p a n')
    (E : PermutationEdges KeccakState) :
    Pr{let o ← (simulateQ lazyRandomPermutationOracles
        (withQueryCost permutationCallCost (simulateQ impl oa))).run E}[p o.1.1 o.1.2] ≤
      Pr{let o ← (simulateQ lazyRandomPermutationOracles
        (simulateQ impl (withQueryCost w oa))).run E}[p o.1.1 o.1.2] := by
  have hL : (simulateQ lazyRandomPermutationOracles
      (withQueryCost permutationCallCost (simulateQ impl oa))).run E =
      (fun z : (((α × ℕ) × ℕ) × PermutationEdges KeccakState) ↦ ((z.1.1.1, z.1.2), z.2)) <$>
        (simulateQ lazyRandomPermutationOracles (withQueryCost permutationCallCost
          (simulateQ impl (withQueryCost w oa)))).run E := by
    conv_lhs => rw [← fst_map_withQueryCost w oa]
    rw [simulateQ_map, withQueryCost_map, simulateQ_map, StateT.run_map]
  have hR : (simulateQ lazyRandomPermutationOracles
      (simulateQ impl (withQueryCost w oa))).run E =
      (fun z : (((α × ℕ) × ℕ) × PermutationEdges KeccakState) ↦ (z.1.1, z.2)) <$>
        (simulateQ lazyRandomPermutationOracles (withQueryCost permutationCallCost
          (simulateQ impl (withQueryCost w oa)))).run E := by
    conv_lhs => rw [← fst_map_withQueryCost permutationCallCost
      (simulateQ impl (withQueryCost w oa))]
    rw [simulateQ_map, StateT.run_map]
  rw [hL, hR, prEvent_map, prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun z hz h ↦
    hp _ _ _ (count_le_weight lazyRandomPermutationOracles impl w himpl oa E z hz) h

end leanSphincs.Signing
