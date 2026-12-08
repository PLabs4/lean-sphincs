module

public import Proof.SmallBudget.Closing
public import Proof.SmallBudget.SampleBoundL
public import Proof.SmallBudget.SegmentCheck

@[expose] public section

/-! Two facts for the small route at graded rates (`Proof/Own/ClosingSmall.lean`): the mean rate `avgR ρ y` lies
between bounds of the rates, and a difference of `ENNReal.ofReal`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  leanSphincs.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

omit [Params] in
theorem avgR_between {ρ : ℕ → ℝ} {lo hi : ℝ} (hl : ∀ j, lo ≤ ρ j) (hh : ∀ j, ρ j ≤ hi) (y : ℕ) :
    lo ≤ avgR ρ y ∧ avgR ρ y ≤ hi := by
  unfold avgR
  split_ifs with h
  · exact ⟨hl 0, hh 0⟩
  · have hy : (0 : ℝ) < y := by exact_mod_cast Nat.pos_of_ne_zero h
    constructor
    · rw [le_div_iff₀ hy]
      calc lo * y = ∑ _j ∈ Finset.range y, lo := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hl j
    · rw [div_le_iff₀ hy]
      calc ∑ j ∈ Finset.range y, ρ j ≤ ∑ _j ∈ Finset.range y, hi := Finset.sum_le_sum fun j _ => hh j
        _ = hi * y := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

omit [Params] in
theorem ofReal_sub_le_ofReal (a b : ℝ) : ENNReal.ofReal a - ENNReal.ofReal b ≤ ENNReal.ofReal (a - b) := by
  rw [tsub_le_iff_right]
  calc ENNReal.ofReal a = ENNReal.ofReal ((a - b) + b) := by rw [sub_add_cancel]
    _ ≤ _ := ENNReal.ofReal_add_le

end leanSphincs.Security.ForsPotential
