module

public import leanSphincs.Proof.SmallBudget.Closing
public import leanSphincs.Proof.SmallBudget.SampleBoundL

@[expose] public section

/-! **The small route at graded rates, closed.** `det_smallL` is `det_smallF` with the sample bound at graded
rates (`sample_boundL`): the advantage of a budget `q` is at most
`Σ_{j < q'} ρ_j / 2^D + q' B + 2^-D Σ_{j < q'} κ_j min(1, j (cN + creation rate))` (`smallMainL`, `q' = q - K`)
with the failing shares, the cap terms and the guesses of the seed. `small_closeL` compares this with
`W q / 2^D` from a bound of the costs of the levels, `Σ_{j < q'} (ρ_j + 2^D B + κ_j m_j) + q' 2^-60 ≤ W q'`
for any `m_j ≥ min(1, j (cN + creation rate))`.

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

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

/-- The sample-independent part of the small-budget bound at graded rates. -/
noncomputable def smallMainL (ρ κ : ℕ → ℝ) (q : ℕ) (B cN : ℚ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ j ∈ Finset.range (q - keygenCost), ρ j) / 2 ^ digestBits) +
    ((q - keygenCost : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B : ℝ) +
    ν * ∑ j ∈ Finset.range (q - keygenCost), ENNReal.ofReal (κ j) *
      min 1 ((j : ℝ≥0∞) * (ENNReal.ofReal (cN : ℝ) + rateS + ν))

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

section Close

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option maxRecDepth 100000 in
/-- **Small budgets at graded rates, seed-free win.** -/
theorem small_seedFree_boundL (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat)
    (q : ℕ) (steps : Message → Randomness) (hq : q < 2 ^ 256)
    (ρ : ℕ → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j)
    (hN : ∀ y < q - keygenCost, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
    (ρc : ℝ) (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j) (hκ1 : ∀ j, κ j ≤ 1)
    (hκ : ∀ y ≤ q - keygenCost, 2 - ρ y +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ κ y)
    (hdrop : ∀ y ≤ q - keygenCost, dropK (fun j => ENNReal.ofReal (κ j)) y + ENNReal.ofReal ρc ≤ ENNReal.ofReal (ρ y))
    (B cN : ℚ)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : startExcessO (H0.wbarOf (q - keygenCost)) (ENNReal.ofReal (ρc / 2 ^ digestBits)) (q - keygenCost) ≤
      ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ)) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q steps}[Win x] ≤
      (smallMainL ρ κ q B cN + 2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost)) +
        smallFailF q * expectedFail := by
  refine le_trans (seedFree_le_exposeP adversary q steps) ?_
  set A := smallMainL ρ κ q B cN + 2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) with hA
  set C := smallFailF q with hC
  have hsample : ∀ keyOutput fixed highs remaining prepared,
      prepared ∈ support (preparation keyOutput fixed highs remaining) →
      ∀ known ∈ support (exposeR (aboveList prepared.1)
        (knownOf fixed)),
      Pr{let x ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs)
          (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining steps)))) known prepared.2}[(HiddenReveal.StopOr RichWin) x] ≤
        A + C * failMass (failSet prepared.1) := by
    intro keyOutput fixed highs remaining prepared hprepared known hk
    refine le_trans (sample_boundL hb adversary hnr q hq keyOutput fixed highs remaining steps
      prepared hprepared known hk ρ hρ0 hN ρc κ hκ0 hκ1 hκ hdrop B cN hfair hval hnear) (le_of_eq ?_)
    rw [hA, hC]
    unfold smallMainL smallFailF
    ring
  simp only [OracleComp.prEvent_bind_eq_tsum]
  refine le_trans (tsum_bound_le _ _ A C (fun keyOutput => ∑' fixed, Pr{let x ← ($ᵗ HiddenGraph.Table :
    ProbComp HiddenGraph.Table)}[x = fixed] *
    ∑' highs, Pr{let x ← ($ᵗ CoordinateHighs : ProbComp CoordinateHighs)}[x = highs] *
    ∑' remaining, Pr{let x ← ($ᵗ RemainingOutputs : ProbComp RemainingOutputs)}[x = remaining] *
    ∑' prepared, Pr{let x ← preparation keyOutput fixed highs remaining}[x = prepared] *
      failMass (failSet prepared.1)) fun keyOutput _ => ?_) le_rfl
  refine tsum_bound_le _ _ A C _ fun fixed _ => ?_
  refine tsum_bound_le _ _ A C _ fun highs _ => ?_
  refine tsum_bound_le _ _ A C _ fun remaining _ => ?_
  refine tsum_bound_le _ _ A C _ fun prepared hprepared => ?_
  refine le_trans (tsum_bound_le _ _ A C (fun _ => failMass (failSet prepared.1))
    fun known hk => hsample keyOutput fixed highs remaining prepared hprepared known hk) ?_
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

/-- **Small budgets at graded rates, deterministic signer**, with the expected share of failing indices
below `2^-n`. -/
theorem det_smallL (hb : 0 < keptHeight topLayer) (adversary : Game.Adversary) (q : ℕ)
    (hbound : Game.HasHashQueryBound adversary q) (hq : q < 2 ^ 256)
    (ρ : ℕ → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j)
    (hN : ∀ y < q - keygenCost, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
    (ρc : ℝ) (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j) (hκ1 : ∀ j, κ j ≤ 1)
    (hκ : ∀ y ≤ q - keygenCost, 2 - ρ y +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ κ y)
    (hdrop : ∀ y ≤ q - keygenCost, dropK (fun j => ENNReal.ofReal (κ j)) y + ENNReal.ofReal ρc ≤ ENNReal.ofReal (ρ y))
    (B cN : ℚ)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : startExcessO (H0.wbarOf (q - keygenCost)) (ENNReal.ofReal (ρc / 2 ^ digestBits)) (q - keygenCost) ≤
      ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ))
    (n : ℕ) (hn : n ≤ 512) :
    Game.forgeAdvantage adversary ≤
      smallMainL ρ κ q B cN + smallFailF q * (2 : ℝ≥0∞)⁻¹ ^ n +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) + 2 * ((q : ℝ≥0∞) / 2 ^ 256) := by
  refine le_trans (Det.forgeAdvantage_le_seedFree adversary q hbound _ fun (gs : Absorb.STab) steps =>
    small_seedFree_boundL hb (Memo.memoAdv (Absorb.absorb gs adversary)) (Memo.memoAdv_noRepeat _) q steps hq
      ρ hρ0 hN ρc κ hκ0 hκ1 hκ hdrop B cN hfair hval hnear)
    (add_le_add ?_ le_rfl)
  rw [add_right_comm]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_right (expectedFail_le_pow n hn) _)) le_rfl

end Close

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The small-budget bound in closed form against `W q / 2^D`**, with a real near term, with the two cap terms of the scan
signer and the slack exponent `slackOf D` of the digest size. -/
theorem small_closeWR (q qh : ℕ) (hq1 : 1 ≤ q) (hq' : q - keygenCost ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hN : signatureLimit ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (ρ : ℝ) (hρ : 0 ≤ ρ) (B : ℚ) (c : ℝ)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (W : ℝ) (hW : 2 ≤ W)
    (hcheck : ρ + 2 ^ digestBits * (B : ℝ) + c + 1 / 2 ^ 60 ≤ W) :
    (ENNReal.ofReal (ρ * (q - keygenCost : ℕ) / 2 ^ digestBits) + ((q - keygenCost : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B : ℝ) +
      (((q - keygenCost : ℕ) : ℝ≥0∞) * ν) * ENNReal.ofReal c) + smallFailF q * (2 : ℝ≥0∞)⁻¹ ^ (H0.slackOf digestBits + 1) +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) + 2 * ((q : ℝ≥0∞) / 2 ^ 256) ≤
      ENNReal.ofReal ((q : ℝ) * W / 2 ^ digestBits) := by
  set G := H0.slackOf digestBits with hG
  set q' := q - keygenCost with hq'def
  have hK : 1 ≤ keygenCost := one_le_keygenCostF
  have hq'1 : q' + 1 ≤ q := by omega
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have hc' : (0 : ℝ) ≤ c := hc
  have r1 : (q' : ℝ) ≤ qh := Nat.cast_le.mpr hq'
  have r2 : (qh : ℝ) ≤ 2 ^ (digestBits - 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hqh
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have r3 : (q' : ℝ) + 1 ≤ q := by
    have h := (Nat.cast_le (α := ℝ)).mpr hq'1
    rwa [Nat.cast_add, Nat.cast_one] at h
  have r4 : (signatureLimit : ℝ) ≤ 2 ^ (G - digestBits - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hN
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hreal := small_realW (q' : ℝ) qh q signatureLimit ρ B c W (Nat.cast_nonneg _)
    r1 r2 r3 (Nat.cast_nonneg _) r4 hW hcheck
  rw [← hG] at hreal
  have hnat : ∀ n : ℕ, (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := fun n => (ENNReal.ofReal_natCast n).symm
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by rw [ENNReal.ofReal_ofNat]
  have hhalf : (2 : ℝ≥0∞)⁻¹ ^ (G + 1) = ENNReal.ofReal ((1 / 2) ^ (G + 1)) := by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hq256 : (q : ℝ≥0∞) / 2 ^ 256 = ENNReal.ofReal (q / 2 ^ 256) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast]
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_right
    (H0.lam_start_le_pow q' (G + 1) (by have := slackOf_digestBits.2; omega)) 2)) le_rfl) ?_
  unfold smallFailF
  rw [← hq'def]
  rw [hhalf, hq256, ν_eq_ofReal, hnat q', hnat signatureLimit, h2]
  simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The small budgets at graded rates in closed form**: from the costs of the levels below the actual budget
`q' = q - K`, `Σ_{j < q'} (ρ_j + 2^D B + κ_j m_j) + q' 2^-60 ≤ W q'` (and the cost of the level `0` alone, for
`q' = 0`), with `m_j ≥ min(1, j c)` and `c 2^-D` the near term with the creation rate. -/
theorem small_closeL (q qh : ℕ) (hq1 : 1 ≤ q) (hq' : q - keygenCost ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hN : signatureLimit ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (ρ κ m : ℕ → ℝ)
    (hρ0 : ∀ j, 0 ≤ ρ j) (hκ0 : ∀ j, 0 ≤ κ j) (B cN : ℚ) (c : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hrate : ENNReal.ofReal (cN : ℝ) + rateS + ν = ENNReal.ofReal c)
    (hm : ∀ j : ℕ, min 1 ((j : ℝ) * c) ≤ m j) (W : ℝ) (hW : 2 ≤ W)
    (hcost0 : ρ 0 + 2 ^ digestBits * (B : ℝ) + κ 0 * m 0 + 1 / 2 ^ 60 ≤ W)
    (hsum : ∑ j ∈ Finset.range (q - keygenCost), (ρ j + 2 ^ digestBits * (B : ℝ) + κ j * m j) +
      ((q - keygenCost : ℕ) : ℝ) / 2 ^ 60 ≤ W * (q - keygenCost : ℕ)) :
    smallMainL ρ κ q B cN + smallFailF q * (2 : ℝ≥0∞)⁻¹ ^ (H0.slackOf digestBits + 1) +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) + 2 * ((q : ℝ≥0∞) / 2 ^ 256) ≤
      ENNReal.ofReal ((q : ℝ) * W / 2 ^ digestBits) := by
  set q' := q - keygenCost with hq'def
  have hm0 : ∀ j, 0 ≤ m j := fun j => le_trans (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) hc)) (hm j)
  -- the effective uniform rate and near term of the budget
  obtain ⟨ρe, ce, hρe, hce, hce0, hρe0, hcheck⟩ : ∃ ρe ce : ℝ, (q' : ℝ) * ρe = ∑ j ∈ Finset.range q', ρ j ∧
      (q' : ℝ) * ce = ∑ j ∈ Finset.range q', κ j * m j ∧ 0 ≤ ce ∧ 0 ≤ ρe ∧
      ρe + 2 ^ digestBits * (B : ℝ) + ce + 1 / 2 ^ 60 ≤ W := by
    rcases Nat.eq_zero_or_pos q' with h0 | hpos
    · refine ⟨ρ 0, κ 0 * m 0, by rw [h0]; simp, by rw [h0]; simp, mul_nonneg (hκ0 0) (hm0 0), hρ0 0, hcost0⟩
    · have hq0 : (0 : ℝ) < q' := by exact_mod_cast hpos
      refine ⟨(∑ j ∈ Finset.range q', ρ j) / q', (∑ j ∈ Finset.range q', κ j * m j) / q',
        by field_simp, by field_simp, div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hκ0 j) (hm0 j)) hq0.le,
        div_nonneg (Finset.sum_nonneg fun j _ => hρ0 j) hq0.le, ?_⟩
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have h := div_le_div_of_nonneg_right hsum hq0.le
      rw [mul_div_assoc, div_self hq0.ne', mul_one] at h
      calc (∑ j ∈ Finset.range q', ρ j) / q' + 2 ^ digestBits * (B : ℝ) + (∑ j ∈ Finset.range q', κ j * m j) / q' +
            1 / 2 ^ 60
          = ((∑ j ∈ Finset.range q', ρ j) + q' * (2 ^ digestBits * (B : ℝ)) + ∑ j ∈ Finset.range q', κ j * m j +
            q' / 2 ^ 60) / q' := by field_simp
        _ ≤ W := h
  refine le_trans ?_ (small_closeWR q qh hq1 hq' hqh hN ρe hρe0 B ce hB hce0 W hW hcheck)
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  unfold smallMainL
  rw [← hq'def]
  refine add_le_add (add_le_add (le_of_eq ?_) le_rfl) ?_
  · congr 1
    rw [mul_comm, hρe]
  · rw [hrate]
    calc ν * ∑ j ∈ Finset.range q', ENNReal.ofReal (κ j) * min 1 ((j : ℝ≥0∞) * ENNReal.ofReal c)
        ≤ ν * ∑ j ∈ Finset.range q', ENNReal.ofReal (κ j * m j) := by
          gcongr with j
          rw [ENNReal.ofReal_mul (hκ0 j)]
          gcongr
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_min]
          exact ENNReal.ofReal_le_ofReal (hm j)
      _ = ν * ENNReal.ofReal ((q' : ℝ) * ce) := by
          rw [hce, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hκ0 j) (hm0 j)]
      _ = _ := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          ring

end leanSphincs.Security.ForsPotential
