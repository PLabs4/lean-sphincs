module

public import leanSphincs.Proof.Checkers.Levels
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! **The segments of the graded rates.** The rate `segRate segs j` and the top `segTop segs j` of the segment
of a level (the last segment for the levels above it), and what `segsOKD` and `segsSumD`
(`Checkers/Levels.lean`) say of them: the rates are nondecreasing and at most two, every level of a segment
meets the arming, contact and weight conditions of its segment's top, and the costs of the levels sum to
`segsSumD`. -/

namespace leanSphincs.Security.ForsPotential

/-- The rate of the segment of a level (the last segment above the last top). -/
def segRate : List (ℕ × ℚ) → ℕ → ℚ
  | [], _ => 2
  | (top, r) :: rest, j => if j < top ∨ rest = [] then r else segRate rest j

/-- The top of the segment of a level (the last top above it). -/
def segTop : List (ℕ × ℚ) → ℕ → ℕ
  | [], _ => 0
  | (top, _) :: rest, j => if j < top ∨ rest = [] then top else segTop rest j

theorem segRate_head {top : ℕ} {r : ℚ} {rest : List (ℕ × ℚ)} {j : ℕ} (h : j < top ∨ rest = []) :
    segRate ((top, r) :: rest) j = r := by simp [segRate, h]

theorem segRate_tail {top : ℕ} {r : ℚ} {rest : List (ℕ × ℚ)} {j : ℕ} (hj : top ≤ j) (hr : rest ≠ []) :
    segRate ((top, r) :: rest) j = segRate rest j := by
  simp [segRate, not_lt.2 hj, hr]

theorem segTop_head {top : ℕ} {r : ℚ} {rest : List (ℕ × ℚ)} {j : ℕ} (h : j < top ∨ rest = []) :
    segTop ((top, r) :: rest) j = top := by simp [segTop, h]

theorem segTop_tail {top : ℕ} {r : ℚ} {rest : List (ℕ × ℚ)} {j : ℕ} (hj : top ≤ j) (hr : rest ≠ []) :
    segTop ((top, r) :: rest) j = segTop rest j := by
  simp [segTop, not_lt.2 hj, hr]

theorem segsOKD_cons {D v : ℕ} {Nr : ℚ} {lo : ℕ} {W prev : ℚ} {top : ℕ} {r : ℚ} {rest : List (ℕ × ℚ)}
    (h : segsOKD D v Nr lo W prev ((top, r) :: rest) = true) :
    lo < top ∧ prev ≤ r ∧ r ≤ 2 ∧
      1 + ((v * (v - 1) : ℕ) : ℚ) * (W + ((top - lo : ℕ) : ℚ) * (2 - r) / 2 ^ D) ≤ r ∧
      1 + ((v + 2 : ℕ) : ℚ) * ((top : ℚ) / 2 ^ D) ≤ r ∧ 2 - r + Nr ≤ 1 ∧
      segsOKD D v Nr top (W + ((top - lo : ℕ) : ℚ) * (2 - r) / 2 ^ D) r rest = true := by
  simp only [segsOKD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem segsLast_ge : ∀ (segs : List (ℕ × ℚ)) (lo : ℕ) {D v : ℕ} {Nr W prev : ℚ},
    segsOKD D v Nr lo W prev segs = true → lo ≤ segsLast lo segs
  | [], lo, _, _, _, _, _, _ => le_rfl
  | (top, r) :: rest, lo, D, v, Nr, W, prev, h => by
      obtain ⟨h1, -, -, -, -, -, h7⟩ := segsOKD_cons h
      exact h1.le.trans (segsLast_ge rest top h7)

/-- **What the segment conditions say of the levels.** -/
theorem segs_props (D v : ℕ) (Nr : ℚ) : ∀ (segs : List (ℕ × ℚ)) (lo : ℕ) (W prev : ℚ),
    segsOKD D v Nr lo W prev segs = true → segs ≠ [] →
    (∀ y, lo ≤ y → prev ≤ segRate segs y ∧ segRate segs y ≤ 2 ∧
        2 - segRate segs y + Nr ≤ 1 ∧ (y < segTop segs y ∨
          segTop segs y = segsLast lo segs)) ∧
    (∀ y y', lo ≤ y → y ≤ y' → segRate segs y ≤ segRate segs y' ∧ segTop segs y ≤ segTop segs y') ∧
    (∀ y, lo ≤ y → segTop segs y ≤ segsLast lo segs) ∧
    (∀ y, lo ≤ y → y < segsLast lo segs → y < segTop segs y ∧
        1 + ((v * (v - 1) : ℕ) : ℚ) * (W + (∑ i ∈ Finset.Ico lo y, (2 - segRate segs i)) / 2 ^ D) ≤ segRate segs y ∧
        1 + ((v + 2 : ℕ) : ℚ) * ((y : ℚ) / 2 ^ D) ≤ segRate segs y)
  | [], _, _, _, _, hne => absurd rfl hne
  | (top, r) :: rest, lo, W, prev, h, _ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := segsOKD_cons h
      have hlast : segsLast lo ((top, r) :: rest) = segsLast top rest := rfl
      rcases eq_or_ne rest [] with hr | hr
      · -- one segment
        subst hr
        have hR : ∀ y, segRate [(top, r)] y = r := fun y => segRate_head (Or.inr rfl)
        have hT : ∀ y, segTop [(top, r)] y = top := fun y => segTop_head (Or.inr rfl)
        have hL : segsLast lo [(top, r)] = top := rfl
        refine ⟨fun y _ => ?_, fun y y' _ _ => ?_, fun y _ => ?_, fun y hy hyt => ?_⟩
        · rw [hR, hT, hL]
          exact ⟨h2, h3, h6, Or.inr rfl⟩
        · rw [hR, hR, hT, hT]
          exact ⟨le_rfl, le_rfl⟩
        · rw [hT, hL]
        · rw [hL] at hyt
          rw [hR, hT]
          refine ⟨hyt, ?_, ?_⟩
          · have hsum : ∑ i ∈ Finset.Ico lo y, (2 - segRate [(top, r)] i) = ((y - lo : ℕ) : ℚ) * (2 - r) := by
              simp only [hR, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            rw [hsum]
            refine le_trans ?_ h4
            have hv : (0 : ℚ) ≤ ((v * (v - 1) : ℕ) : ℚ) := Nat.cast_nonneg _
            have h2r : (0 : ℚ) ≤ 2 - r := by linarith
            have hyl : ((y - lo : ℕ) : ℚ) ≤ ((top - lo : ℕ) : ℚ) := by exact_mod_cast Nat.sub_le_sub_right hyt.le lo
            gcongr
          · refine le_trans ?_ h5
            have hv : (0 : ℚ) ≤ ((v + 2 : ℕ) : ℚ) := Nat.cast_nonneg _
            gcongr
      · obtain ⟨ihA, ihM, ihT, ihE⟩ := segs_props D v Nr rest top (W + ((top - lo : ℕ) : ℚ) * (2 - r) / 2 ^ D) r h7 hr
        have hlt := segsLast_ge rest top h7
        refine ⟨fun y hy => ?_, fun y y' hy hyy => ?_, fun y hy => ?_, fun y hy hyt => ?_⟩
        · by_cases hyt : y < top
          · rw [segRate_head (Or.inl hyt), segTop_head (Or.inl hyt)]
            exact ⟨h2, h3, h6, Or.inl hyt⟩
          · rw [segRate_tail (not_lt.1 hyt) hr, segTop_tail (not_lt.1 hyt) hr, hlast]
            obtain ⟨a1, a2, a3, a4⟩ := ihA y (not_lt.1 hyt)
            exact ⟨h2.trans a1, a2, a3, a4⟩
        · by_cases hyt : y < top
          · rw [segRate_head (Or.inl hyt), segTop_head (Or.inl hyt)]
            by_cases hyt' : y' < top
            · rw [segRate_head (Or.inl hyt'), segTop_head (Or.inl hyt')]
              exact ⟨le_rfl, le_rfl⟩
            · rw [segRate_tail (not_lt.1 hyt') hr, segTop_tail (not_lt.1 hyt') hr]
              obtain ⟨a1, -, -, a4⟩ := ihA y' (not_lt.1 hyt')
              refine ⟨a1, ?_⟩
              rcases a4 with a4 | a4
              · omega
              · rw [a4]; exact hlt
          · rw [segRate_tail (not_lt.1 hyt) hr, segTop_tail (not_lt.1 hyt) hr,
              segRate_tail ((not_lt.1 hyt).trans hyy) hr, segTop_tail ((not_lt.1 hyt).trans hyy) hr]
            exact ihM y y' (not_lt.1 hyt) hyy
        · rw [hlast]
          by_cases hyt : y < top
          · rw [segTop_head (Or.inl hyt)]
            exact hlt
          · rw [segTop_tail (not_lt.1 hyt) hr]
            exact ihT y (not_lt.1 hyt)
        · rw [hlast] at hyt
          have hv : (0 : ℚ) ≤ ((v * (v - 1) : ℕ) : ℚ) := Nat.cast_nonneg _
          by_cases hyt' : y < top
          · rw [segRate_head (Or.inl hyt'), segTop_head (Or.inl hyt')]
            refine ⟨hyt', ?_, ?_⟩
            · have hsum : ∑ i ∈ Finset.Ico lo y, (2 - segRate ((top, r) :: rest) i) = ((y - lo : ℕ) : ℚ) * (2 - r) := by
                rw [Finset.sum_congr rfl fun i hi => by
                  rw [segRate_head (Or.inl ((Finset.mem_Ico.1 hi).2.trans hyt'))]]
                simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              rw [hsum]
              refine le_trans ?_ h4
              have h2r : (0 : ℚ) ≤ 2 - r := by linarith
              have hyl : ((y - lo : ℕ) : ℚ) ≤ ((top - lo : ℕ) : ℚ) := by exact_mod_cast Nat.sub_le_sub_right hyt'.le lo
              gcongr
            · refine le_trans ?_ h5
              have hv2 : (0 : ℚ) ≤ ((v + 2 : ℕ) : ℚ) := Nat.cast_nonneg _
              gcongr
          · have hty : top ≤ y := not_lt.1 hyt'
            obtain ⟨e1, e2, e3⟩ := ihE y hty hyt
            rw [segRate_tail hty hr, segTop_tail hty hr]
            refine ⟨e1, ?_, e3⟩
            have hsplit : ∑ i ∈ Finset.Ico lo y, (2 - segRate ((top, r) :: rest) i) =
                ((top - lo : ℕ) : ℚ) * (2 - r) + ∑ i ∈ Finset.Ico top y, (2 - segRate rest i) := by
              rw [← Finset.sum_Ico_consecutive _ h1.le hty]
              congr 1
              · rw [Finset.sum_congr rfl fun i hi => by rw [segRate_head (Or.inl (Finset.mem_Ico.1 hi).2)]]
                simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              · exact Finset.sum_congr rfl fun i hi => by rw [segRate_tail (Finset.mem_Ico.1 hi).1 hr]
            rw [hsplit]
            refine le_of_eq_of_le ?_ e2
            ring

theorem sum_Ico_id_cast (a b : ℕ) (hab : a ≤ b) : ∑ i ∈ Finset.Ico a b, (i : ℚ) = (sumIco a b : ℚ) := by
  rw [← Nat.cast_sum]
  congr 1
  have h := Finset.sum_range_add_sum_Ico (fun i => i) hab
  rw [Finset.sum_range_id, Finset.sum_range_id] at h
  rw [sumIco]
  omega

/-- The cut forecast of a level: `j c` below the cut `J`, one above it. -/
def mcut (c : ℚ) (J j : ℕ) : ℚ := if j < J then (j : ℚ) * c else 1

/-- The cost of a level with the contact weight of its segment (the digest size `_D` is kept for the callers). -/
def fcost (_D : ℕ) (Nr PB c : ℚ) (J : ℕ) (segs : List (ℕ × ℚ)) (j : ℕ) : ℚ :=
  segRate segs j + PB + (2 - segRate segs j + Nr) * mcut c J j

theorem sum_mcut (c : ℚ) (J lo top : ℕ) (h : lo ≤ top) :
    ∑ j ∈ Finset.Ico lo top, mcut c J j =
      c * (sumIco lo (min (max J lo) top) : ℚ) + ((top - min (max J lo) top : ℕ) : ℚ) := by
  set e := min (max J lo) top with he
  have hle : lo ≤ e := le_min (le_max_right _ _) h
  have het : e ≤ top := min_le_right _ _
  rw [← Finset.sum_Ico_consecutive _ hle het]
  congr 1
  · rw [← sum_Ico_id_cast lo e hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have hjJ : j < J := by
      have : j < max J lo := lt_of_lt_of_le hj2 (min_le_left _ _)
      rcases le_total J lo with hJ | hJ
      · rw [max_eq_right hJ] at this; omega
      · rw [max_eq_left hJ] at this; exact this
    simp [mcut, hjJ, mul_comm]
  · rw [Finset.sum_congr rfl fun j hj => ?_, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have hJj : ¬j < J := by
      rcases le_total (max J lo) top with h1 | h1
      · rw [he, min_eq_left h1] at hj1
        exact not_lt.2 ((le_max_left _ _).trans hj1)
      · rw [he, min_eq_right h1] at hj1
        omega
    simp [mcut, hJj]

/-- **The costs of the levels sum to `segsSumD`.** -/
theorem sum_fcost (D v : ℕ) (Nr PB c : ℚ) (J : ℕ) : ∀ (segs : List (ℕ × ℚ)) (lo : ℕ) (W prev : ℚ),
    segsOKD D v Nr lo W prev segs = true →
    ∑ j ∈ Finset.Ico lo (segsLast lo segs), fcost D Nr PB c J segs j = segsSumD D Nr PB c J lo segs
  | [], lo, _, _, _ => by simp [segsLast, segsSumD]
  | (top, r) :: rest, lo, W, prev, h => by
      obtain ⟨h1, -, -, -, -, -, h7⟩ := segsOKD_cons h
      have hlt := segsLast_ge rest top h7
      have hlast : segsLast lo ((top, r) :: rest) = segsLast top rest := rfl
      have hhead : ∑ j ∈ Finset.Ico lo top, fcost D Nr PB c J ((top, r) :: rest) j =
          ((top - lo : ℕ) : ℚ) * (r + PB) +
            (2 - r + Nr) * (c * (sumIco lo (min (max J lo) top) : ℚ) +
              ((top - min (max J lo) top : ℕ) : ℚ)) := by
        rw [Finset.sum_congr rfl fun j hj => by
          rw [fcost, segRate_head (Or.inl (Finset.mem_Ico.1 hj).2)]]
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum,
          sum_mcut c J lo top h1.le]
      have htail : ∑ j ∈ Finset.Ico top (segsLast top rest), fcost D Nr PB c J ((top, r) :: rest) j =
          segsSumD D Nr PB c J top rest := by
        rcases eq_or_ne rest [] with hr | hr
        · subst hr
          simp [segsLast, segsSumD]
        · rw [← sum_fcost D v Nr PB c J rest top _ r h7]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 := (Finset.mem_Ico.1 hj).1
          simp only [fcost, segRate_tail hj1 hr]
      rw [hlast, ← Finset.sum_Ico_consecutive _ h1.le hlt, hhead, htail, segsSumD]

end leanSphincs.Security.ForsPotential

