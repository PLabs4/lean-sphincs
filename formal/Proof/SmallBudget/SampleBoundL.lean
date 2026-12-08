module

public import Proof.SmallBudget.SampleEvents
public import Proof.CoverPotential.StartValue
public import Proof.Reduction.Memo
public import Proof.SmallBudget.Linear.Level

@[expose] public section

/-! The capped near terms of one sample of the small-budget route: the start values of the near potential are
replaced by one bound `c`, and the failing shares are taken out of the caps (`start_sum_leW`). The sample bound
is in `Proof/Own/RouteSmall.lean` (`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  leanSphincs.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

theorem start_sum_leW {wbar : ℝ≥0∞} (hw : wbar ≤ 1) (y : ℕ) (φ c : ℝ≥0∞) (hh : startNearF wbar y ≤ c)
    (κE : ℕ → ℝ≥0∞) (hκ : ∀ j, κE j ≤ 1) :
    ∑ j ∈ Finset.range y, κE j * min 1 ((j : ℝ≥0∞) * rateS +
        ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) + (j : ℝ≥0∞) * ν) ≤
      ∑ j ∈ Finset.range y, κE j * min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + y * (y * φ + signatureLimit * φ) := by
  calc ∑ j ∈ Finset.range y, κE j * min 1 ((j : ℝ≥0∞) * rateS +
        ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) + (j : ℝ≥0∞) * ν)
      ≤ ∑ j ∈ Finset.range y, (κE j * min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + ((y : ℝ≥0∞) * φ + signatureLimit * φ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hc : startNearF wbar j ≤ c := le_trans (startNearF_mono hw (Finset.mem_range.1 hj).le) hh
        have hjy : (j : ℝ≥0∞) ≤ (y : ℝ≥0∞) := by exact_mod_cast (Finset.mem_range.1 hj).le
        have h1 : min 1 ((j : ℝ≥0∞) * rateS + ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) +
            (j : ℝ≥0∞) * ν) ≤
            min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + ((y : ℝ≥0∞) * φ + signatureLimit * φ) := by
          refine le_trans (min_le_min le_rfl ?_) (min_one_add_leF _ _)
          calc (j : ℝ≥0∞) * rateS + ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) + (j : ℝ≥0∞) * ν
              = (j : ℝ≥0∞) * (startNearF wbar j + rateS + ν) + ((j : ℝ≥0∞) * φ + signatureLimit * φ) := by ring
            _ ≤ (j : ℝ≥0∞) * (c + rateS + ν) + ((y : ℝ≥0∞) * φ + signatureLimit * φ) := by gcongr
        calc κE j * min 1 _ ≤ κE j * (min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + ((y : ℝ≥0∞) * φ + signatureLimit * φ)) :=
              mul_le_mul_right h1 _
          _ = κE j * min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + κE j * ((y : ℝ≥0∞) * φ + signatureLimit * φ) := mul_add _ _ _
          _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' (hκ j))
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end leanSphincs.Security.ForsPotential
