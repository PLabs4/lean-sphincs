module

public import leanSphincs.Proof.SmallBudget.ClosingL
public import leanSphincs.Proof.SmallBudget.SegmentCheck

@[expose] public section

/-! **The small route at graded rates from its rational check.** `det_small_caseLD` is `det_small_caseD` with the
check `checkSmallLD` of segments of graded rates (`Checkers/Levels.lean`): the rates `ρ_j = segRate segs j`, the
contact weights `κ_j = 2 - ρ_j + N rate` of the levels below `qh` (`top_j` the top of the segment of
`j`), the baseline `ρ_0` of the cover potential and the cut forecasts `m_j` (`mcut`). The conditions of
`det_smallL` follow from the segment conditions (`segs_props`), and the costs of the levels, nondecreasing in the
level, average below the budget at most what they average below `qh`, which the check bounds (`sum_fcost`).

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **Small budgets at graded rates at digests of `D` bits and at most `v` chains**, from the check
`checkSmallLD` and the three facts about the scan coin at the budget `q - keygenCost` (as `det_small_caseD`). -/
theorem det_small_caseLD (hb0 : 0 < keptHeight topLayer) (D v H b a N : ℕ)
    (hD : digestBits = D) (hv : numChains ≤ v)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (ha : forsHeight = a) (hN : signatureLimit = N)
    (qh : ℕ) (segs : List (ℕ × ℚ)) (cthr B cN : ℚ) (J : ℕ)
    (hsmall : checkSmallLD D v H b a N qh segs cthr B cN J = true)
    (q : ℕ) (hq1 : 1 ≤ q) (hq : q < 2 ^ 256) (hs : q - keygenCost ≤ qh)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : ∀ β : ℝ≥0∞, ENNReal.ofReal (cthr : ℝ) ≤ β →
      startExcessO (H0.wbarOf (q - keygenCost)) β (q - keygenCost) ≤ ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ))
    (adversary : Game.Adversary) (hbound : Game.HasHashQueryBound adversary q) :
    Game.forgeAdvantage adversary ≤ (q : ℝ≥0∞) / ((2 ^ (D - 1) : ℕ) : ℝ≥0∞) := by
  subst hD
  obtain ⟨⟨top0, r0⟩, rest, rfl⟩ : ∃ s rest, segs = s :: rest := by
    cases segs with
    | nil => simp [checkSmallLD] at hsmall
    | cons s rest => exact ⟨s, rest, rfl⟩
  have hsm := hsmall
  simp only [checkSmallLD, Bool.and_eq_true, decide_eq_true_eq] at hsm
  set segs := (top0, r0) :: rest with hsegs
  set Nr : ℚ := (N : ℚ) / (2 ^ b * 2 ^ a) with hNr
  set cc : ℚ := cN + ((2 * H0.scanMb H b - 1 : ℕ) : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ digestBits) + 1 / 2 ^ digestBits with hcc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr0, hok⟩, hlast⟩, hsmallv⟩, hqh⟩, hNs⟩, hcthr⟩, hB⟩, hc⟩, hqh1⟩, hJ1⟩, hJ⟩, hJc⟩,
    hsumQ⟩ := hsm
  obtain ⟨pA, pM, pT, pE⟩ := segs_props digestBits v Nr segs 0 0 r0 hok (List.cons_ne_nil _ _)
  rw [hlast] at pA pT pE
  have hNr0 : (0 : ℚ) ≤ Nr := by positivity
  have hcc0 : (0 : ℚ) ≤ cc := add_nonneg (add_nonneg hc (by positivity)) (by positivity)
  -- the level functions
  set ρ : ℕ → ℝ := fun j => (segRate segs j : ℝ) with hρdef
  set κh : ℕ → ℚ := fun j => 2 - segRate segs j + Nr with hκhdef
  set κ : ℕ → ℝ := fun j => if j < qh then (κh j : ℝ) else 1 with hκdef
  set m : ℕ → ℝ := fun j => (mcut cc J j : ℝ) with hmdef
  have hρ32 : ∀ j, (3 / 2 : ℝ) ≤ ρ j := fun j => by
    have h := (pA j (Nat.zero_le _)).1
    have h' := (Rat.cast_le (K := ℝ)).mpr (hr0.trans h)
    push_cast at h'
    simp only [hρdef]
    exact h'
  have hρ2 : ∀ j, ρ j ≤ 2 := fun j => by
    have h := (pA j (Nat.zero_le _)).2.1
    simp only [hρdef]
    exact_mod_cast h
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by linarith [hρ32 j]
  have hρmono : Monotone ρ := fun y y' h => by
    have := (pM y y' (Nat.zero_le _) h).1
    simp only [hρdef]
    exact_mod_cast this
  have hτmono : ∀ y y', y ≤ y' → (segTop segs y : ℝ) ≤ segTop segs y' := fun y y' h => by
    exact_mod_cast (pM y y' (Nat.zero_le _) h).2
  have hρ00 : ρ 0 = r0 := by
    simp only [hρdef]
    rw [segRate_head (Or.inl (segsOKD_cons hok).1)]
  -- the per-level conditions
  have hNy : ∀ y < q - keygenCost, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits) := by
    intro y hy
    have hyq : y < qh := lt_of_lt_of_le hy hs
    obtain ⟨-, e2, e3⟩ := pE y (Nat.zero_le _) hyq
    have hav := avgR_between hρ32 hρ2 y
    have hsum : (2 - avgR ρ y) * y = ∑ i ∈ Finset.range y, (2 - ρ i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← avgR_mul]
      ring
    refine NumericS.of_chainBound hv (by positivity) (hρ32 y) (hρ2 y) hav.1 hav.2 ?_ ?_ ?_
    · have e2R : (1 : ℝ) + ((v * (v - 1) : ℕ) : ℝ) * (0 + (∑ i ∈ Finset.range y, (2 - ρ i)) / 2 ^ digestBits) ≤
          ρ y := by
        have := (Rat.cast_le (K := ℝ)).mpr e2
        push_cast at this
        rw [← Finset.range_eq_Ico] at this
        simp only [hρdef]
        push_cast
        exact this
      calc 1 + ((v * (v - 1) : ℕ) : ℝ) * (2 - avgR ρ y) * ((y : ℝ) / 2 ^ digestBits)
          = 1 + ((v * (v - 1) : ℕ) : ℝ) * (0 + ((2 - avgR ρ y) * y) / 2 ^ digestBits) := by ring
        _ ≤ ρ y := by rw [hsum]; exact e2R
    · have := (Rat.cast_le (K := ℝ)).mpr e3
      push_cast at this
      simp only [hρdef]
      push_cast
      exact this
    · have hvq := (Rat.cast_le (K := ℝ)).mpr hsmallv
      push_cast at hvq
      have : (y : ℝ) / 2 ^ digestBits ≤ (qh : ℝ) / 2 ^ digestBits :=
        div_le_div_of_nonneg_right (by exact_mod_cast hyq.le) (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) v]
  -- the contact weights
  have hκh1 : ∀ j, (κh j : ℝ) ≤ 1 := fun j => by
    have := (pA j (Nat.zero_le _)).2.2.1
    simp only [hκhdef]
    exact_mod_cast this
  have hκh0 : ∀ j, (0 : ℝ) ≤ κh j := fun j => by
    simp only [hκhdef]
    push_cast
    have : (0 : ℝ) ≤ (Nr : ℝ) := by exact_mod_cast hNr0
    have := hρ2 j
    have : (0 : ℝ) ≤ (segTop segs j : ℝ) / 2 ^ digestBits := by positivity
    simp only [hρdef] at *
    linarith
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => by
    simp only [hκdef]; split_ifs
    · exact hκh0 j
    · exact zero_le_one
  have hκ1 : ∀ j, κ j ≤ 1 := fun j => by
    simp only [hκdef]; split_ifs
    · exact hκh1 j
    · exact le_rfl
  have hrateR : (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) = (Nr : ℝ) := by
    rw [hb, ha, hN, hNr]
    push_cast
    field_simp
  have hτge : ∀ y ≤ qh, y ≤ segTop segs y := fun y hy => by
    rcases lt_or_eq_of_le hy with hlt | heq
    · exact (pE y (Nat.zero_le _) hlt).1.le
    · rcases (pA y (Nat.zero_le _)).2.2.2 with h | h
      · exact h.le
      · rw [h, heq]
  have hκ : ∀ y ≤ q - keygenCost, 2 - ρ y +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ κ y := by
    intro y hy
    have hyq := hy.trans hs
    rw [hrateR]
    have hle : 2 - ρ y + (Nr : ℝ) ≤ (κh y : ℝ) := by
      simp only [hκhdef, hρdef]; push_cast; linarith
    simp only [hκdef]; split_ifs
    · exact hle
    · exact hle.trans (hκh1 y)
  -- the drops of the weights
  have hdropR : ∀ y ≤ qh, dropK (fun j => ENNReal.ofReal (κ j)) y ≤ ENNReal.ofReal (ρ y - ρ 0) := by
    intro y
    induction y with
    | zero => intro _; simp [dropK]
    | succ y ih =>
        intro hy
        rw [dropK, Finset.sum_range_succ, ← dropK]
        have hstep : ENNReal.ofReal (κ y) - ENNReal.ofReal (κ (y + 1)) ≤ ENNReal.ofReal (ρ (y + 1) - ρ y) := by
          refine (ofReal_sub_le_ofReal _ _).trans (ENNReal.ofReal_le_ofReal ?_)
          have hyq : y < qh := by omega
          simp only [hκdef, ite_eq_left hyq]
          split_ifs with h1
          · simp only [hκhdef, hρdef]
            push_cast
            have := hτmono y (y + 1) (Nat.le_succ y)
            have : (segTop segs y : ℝ) / 2 ^ digestBits ≤ (segTop segs (y + 1) : ℝ) / 2 ^ digestBits :=
              div_le_div_of_nonneg_right this (by positivity)
            linarith
          · have := hκh1 y
            have := hρmono (Nat.le_succ y)
            linarith
        calc dropK (fun j => ENNReal.ofReal (κ j)) y + (ENNReal.ofReal (κ y) - ENNReal.ofReal (κ (y + 1)))
            ≤ ENNReal.ofReal (ρ y - ρ 0) + ENNReal.ofReal (ρ (y + 1) - ρ y) := add_le_add (ih (by omega)) hstep
          _ = ENNReal.ofReal (ρ (y + 1) - ρ 0) := by
              rw [← ENNReal.ofReal_add (by linarith [hρmono (Nat.zero_le y)]) (by linarith [hρmono (Nat.le_succ y)])]
              congr 1
              ring
  have hdrop : ∀ y ≤ q - keygenCost, dropK (fun j => ENNReal.ofReal (κ j)) y + ENNReal.ofReal (r0 : ℝ) ≤
      ENNReal.ofReal (ρ y) := by
    intro y hy
    refine (add_le_add (hdropR y (hy.trans hs)) le_rfl).trans (le_of_eq ?_)
    rw [← hρ00, ← ENNReal.ofReal_add (by linarith [hρmono (Nat.zero_le y)]) (hρ0 0)]
    congr 1
    ring
  -- the cover baseline
  have hval' : startExcessO (H0.wbarOf (q - keygenCost)) (ENNReal.ofReal ((r0 : ℝ) / 2 ^ digestBits))
      (q - keygenCost) ≤ ENNReal.ofReal (B : ℝ) := by
    refine hval _ (ENNReal.ofReal_le_ofReal ?_)
    have := (Rat.cast_le (K := ℝ)).mpr hcthr
    push_cast at this
    exact this
  have hNs' : signatureLimit ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2) := hN ▸ hNs
  have hG := slackOf_digestBits
  refine le_trans (det_smallL hb0 adversary q hbound hq ρ hρ0 hNy (r0 : ℝ) κ hκ0 hκ1 hκ hdrop B cN hfair hval'
    hnear (H0.slackOf digestBits + 1) (by omega)) ?_
  -- the closed form
  have hMb : H0.scanMb H b = H0.scanM := by
    unfold H0.scanMb H0.scanM
    rw [hH, hb]
  have hM1 : (1 : ℝ) ≤ (H0.scanM : ℝ) := by exact_mod_cast H0.scanM_pos
  have hrate : ENNReal.ofReal (cN : ℝ) + rateS + ν = ENNReal.ofReal (cc : ℝ) := by
    have hr0' : (0 : ℝ) ≤ (2 - 1 / (H0.scanM : ℝ)) / 2 ^ digestBits := by
      apply div_nonneg _ (by positivity)
      have : 1 / (H0.scanM : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hM1
      linarith
    rw [rateS_eqF, ν_eq_ofReal, ← ENNReal.ofReal_add (by exact_mod_cast hc) hr0',
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [hcc, hMb]
    have hM0 : (H0.scanM : ℝ) ≠ 0 := by linarith
    push_cast [Nat.cast_sub (show 1 ≤ 2 * H0.scanM by have := H0.scanM_pos; omega)]
    field_simp
  have hm : ∀ j : ℕ, min 1 ((j : ℝ) * (cc : ℝ)) ≤ m j := fun j => by
    simp only [hmdef, mcut]
    split_ifs
    · push_cast; exact min_le_right _ _
    · push_cast; exact min_le_left _ _
  -- the costs of the levels, nondecreasing
  set PB : ℚ := 2 ^ digestBits * B with hPB
  set F : ℕ → ℝ := fun j => (fcost digestBits Nr PB cc J segs j : ℝ) with hFdef
  have hm01 : ∀ j, (0 : ℝ) ≤ m j ∧ m j ≤ 1 := fun j => by
    simp only [hmdef, mcut]
    split_ifs with h
    · have hj : ((j : ℕ) : ℚ) * cc ≤ ((J - 1 : ℕ) : ℚ) * cc :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ J - 1)) hcc0
      constructor
      · push_cast; positivity
      · have := hj.trans hJc
        exact_mod_cast this
    · simp
  have hmmono : Monotone m := fun i j hij => by
    simp only [hmdef, mcut]
    split_ifs with h1 h2 h2
    · push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by exact_mod_cast hcc0)
    · have := (hm01 i).2
      simpa [hmdef, mcut, h1] using this
    · omega
    · exact le_rfl
  have hFmono : Monotone F := fun i j hij => by
    simp only [hFdef, fcost]
    push_cast
    have h1 := hρmono hij
    have h2 := hτmono i j hij
    have h3 := hmmono hij
    have hi := hm01 i
    have hj := hm01 j
    have hρi := hρ2 i
    have hρj := hρ2 j
    have hN0 : (0 : ℝ) ≤ (Nr : ℝ) := by exact_mod_cast hNr0
    have hτ0 : (0 : ℝ) ≤ (segTop segs i : ℝ) / 2 ^ digestBits := by positivity
    have h2' : (segTop segs i : ℝ) / 2 ^ digestBits ≤ (segTop segs j : ℝ) / 2 ^ digestBits :=
      div_le_div_of_nonneg_right h2 (by positivity)
    simp only [hmdef, hρdef] at *
    nlinarith [mul_le_mul h2' h3 hi.1 (by positivity : (0 : ℝ) ≤ (segTop segs j : ℝ) / 2 ^ digestBits),
      mul_le_mul_of_nonneg_left h3 hN0, mul_le_mul (by linarith : (2 : ℝ) - segRate segs j ≤ 2 - segRate segs i)
        (by linarith : 1 - (mcut cc J j : ℝ) ≤ 1 - (mcut cc J i : ℝ)) (by linarith) (by linarith)]
  have hFeq : ∀ j < qh, F j = ρ j + 2 ^ digestBits * (B : ℝ) + κ j * m j := fun j hj => by
    simp only [hFdef, fcost, hκdef, ite_eq_left hj, hκhdef, hρdef, hmdef, hPB]
    push_cast
    ring
  have htot : ∑ j ∈ Finset.range qh, F j + (qh : ℝ) / 2 ^ 60 ≤ 2 * qh := by
    have h := sum_fcost digestBits v Nr PB cc J segs 0 0 r0 hok
    rw [hlast, ← Finset.range_eq_Ico] at h
    have hR : ∑ j ∈ Finset.range qh, F j = ((segsSumD digestBits Nr PB cc J 0 segs : ℚ) : ℝ) := by
      rw [← h]
      push_cast
      rfl
    rw [hR]
    have := (Rat.cast_le (K := ℝ)).mpr hsumQ
    push_cast at this
    exact this
  have hqh0 : (0 : ℝ) < qh := by exact_mod_cast hqh1
  have havg : ∀ y ≤ qh, ∑ j ∈ Finset.range y, F j + (y : ℝ) / 2 ^ 60 ≤ 2 * y := by
    intro y hy
    have h1 := sum_range_mul_le_of_monotone F hFmono hy
    have h2 : ∑ j ∈ Finset.range qh, F j ≤ 2 * qh - (qh : ℝ) / 2 ^ 60 := by linarith
    have h3 : (qh : ℝ) * ∑ j ∈ Finset.range y, F j ≤ (qh : ℝ) * (2 * y - (y : ℝ) / 2 ^ 60) := by
      calc (qh : ℝ) * ∑ j ∈ Finset.range y, F j ≤ (y : ℝ) * ∑ j ∈ Finset.range qh, F j := h1
        _ ≤ (y : ℝ) * (2 * qh - (qh : ℝ) / 2 ^ 60) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = (qh : ℝ) * (2 * y - (y : ℝ) / 2 ^ 60) := by ring
    have := le_of_mul_le_mul_left h3 hqh0
    linarith
  have hsum : ∑ j ∈ Finset.range (q - keygenCost), (ρ j + 2 ^ digestBits * (B : ℝ) + κ j * m j) +
      ((q - keygenCost : ℕ) : ℝ) / 2 ^ 60 ≤ 2 * (q - keygenCost : ℕ) := by
    rw [← Finset.sum_congr rfl fun j hj => hFeq j (lt_of_lt_of_le (Finset.mem_range.1 hj) hs)]
    exact havg _ hs
  have hcost0 : ρ 0 + 2 ^ digestBits * (B : ℝ) + κ 0 * m 0 + 1 / 2 ^ 60 ≤ 2 := by
    have h := havg 1 hqh1
    rw [Finset.sum_range_one, hFeq 0 (by omega)] at h
    push_cast at h
    linarith
  refine le_trans (small_closeL q qh hq1 hs hqh hNs' ρ κ m hρ0 hκ0 B cN (cc : ℝ) (by exact_mod_cast hB)
    (by exact_mod_cast hcc0) hrate hm 2 le_rfl hcost0 hsum) (le_of_eq ?_)
  have h := ofReal_budget_bits q (digestBits - 1) digestBits (Nat.sub_le _ _)
  rw [show digestBits - (digestBits - 1) = 1 by have := digestBits_pos; omega, pow_one] at h
  rw [mul_comm (q : ℝ) 2] at h
  rw [mul_comm (q : ℝ) 2]
  exact h

end leanSphincs.Security.ForsPotential
