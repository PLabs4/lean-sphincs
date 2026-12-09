module

public import Proof.CoverBound.PerIndex

@[expose] public section

/-! The near moment. A target is near covered at the free tree `κ` when every other tree is covered and the
sibling of the leaf it selects in tree `κ` is disclosed. The sibling of a uniform leaf is a uniform leaf, so the
factor of the free tree is the cover fraction too: the near value of the marks at an index, summed over the free
tree, has per-index mean `Σ_κ Ψ1(n)^k`. -/

open ENNReal

namespace leanSphincs.Security.H0

variable [Params]

open Concrete H0Avg leanSphincs.Base.Domination

set_option linter.unusedSectionVars false

open Classical in
/-- The per-tree factor of the near value (at the free tree `κ` the chance that the sibling of a uniform leaf is
disclosed, the cover fraction elsewhere) is the cover fraction: the sibling of a uniform leaf is a uniform leaf. -/
theorem freshAvg_nearTree (κ κ' : FTree) (Xs : Multiset FLeaf) :
    (freshAvg Finset.univ fun t : FLeaf => if (if κ' = κ then CoverF (sib t) Xs else CoverF t Xs) then 1 else 0) =
      φF Xs := by
  unfold φF
  by_cases h : κ' = κ
  · simp only [ite_eq_left h]
    unfold freshAvg
    congr 1
    exact Equiv.sum_comp (Function.Involutive.toPerm sib sib_sib) fun u : FLeaf => if CoverF u Xs then (1 : ℝ≥0∞) else 0
  · simp only [ite_eq_right h]

/-- The near value of the marks at an index, summed over the free tree. -/
noncomputable def yN (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ := forsTrees * yM Ms

theorem avgN_yN (n : ℕ) : avgN yN n 0 = ∑ _κ : FTree, ENNReal.ofReal (Ψ1R n) ^ forsTrees := by
  unfold yN
  rw [avgN_const_mul, avgN_yM, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul]

theorem yN_le (Ms : Multiset (FTree → FLeaf)) : yN Ms ≤ forsTrees := mul_le_of_le_one_right' (yM_le_one Ms)

end leanSphincs.Security.H0
