module

public import Proof.SmallBudget.SampleEvents
public import Proof.SmallBudget.Slack
public import Proof.CoverBound.NearOption

@[expose] public section

/-! The closed form of the small route in real numbers, at a digest of `D` bits: at a level `x ≤ qh ≤ 2^(D - 1)`,
the bound `ρ x / 2^D + x B + x c / 2^D` with its negligible terms (the failing share, the guess of a pair
`x / 2^(2D)`, the guesses of the seed) is at most `W q / 2^D` for `q ≥ x + 1`, once
`ρ + 2^D B + c + 2^-60 ≤ W` (`small_realW`). -/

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

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

omit [Params] in
theorem sum_range_mul_le_of_monotone (f : ℕ → ℝ) (hf : Monotone f) {y Y : ℕ} (hyY : y ≤ Y) :
    (Y : ℝ) * ∑ j ∈ Finset.range y, f j ≤ (y : ℝ) * ∑ j ∈ Finset.range Y, f j := by
  induction Y, hyY using Nat.le_induction with
  | base => exact le_rfl
  | succ Y hyY ih =>
      have hS : ∑ j ∈ Finset.range y, f j ≤ (y : ℝ) * f Y := by
        calc ∑ j ∈ Finset.range y, f j ≤ ∑ j ∈ Finset.range y, f Y :=
              Finset.sum_le_sum fun j hj => hf (by have := Finset.mem_range.1 hj; omega)
          _ = (y : ℝ) * f Y := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_range_succ, Nat.cast_succ]
      calc ((Y : ℝ) + 1) * ∑ j ∈ Finset.range y, f j =
            (Y : ℝ) * ∑ j ∈ Finset.range y, f j + ∑ j ∈ Finset.range y, f j := by ring
        _ ≤ (y : ℝ) * ∑ j ∈ Finset.range Y, f j + (y : ℝ) * f Y := add_le_add ih hS
        _ = (y : ℝ) * (∑ j ∈ Finset.range Y, f j + f Y) := by ring

omit [Params] in
theorem small_real_core (x qh q N ρ B c W P g S : ℝ) (hx0 : 0 ≤ x) (hxq : x ≤ qh) (hP : 0 < P)
    (hqh : qh ≤ P) (hq : x + 1 ≤ q) (hN0 : 0 ≤ N) (hW : 2 ≤ W) (hg0 : 0 ≤ g)
    (hxs : 2 * g + 2 / S ≤ P⁻¹ * (1 / 2 ^ 60)) (hNs : (N + 1) * (2 * g) + 2 / S ≤ 2 * P⁻¹)
    (hcheck : ρ + P * B + c + 1 / 2 ^ 60 ≤ W) :
    ρ * x / P + x * B + x * P⁻¹ * c +
        ((x + N) + x * P⁻¹ * (x + N)) * g + 2 * g + 2 * (q / S) ≤ q * W / P := by
  obtain ⟨m, rfl⟩ : ∃ m, q = x + m := ⟨q - x, by ring⟩
  have hm1 : 1 ≤ m := by linarith
  have hP0 : P ≠ 0 := hP.ne'
  have hu0 : 0 ≤ P⁻¹ := (inv_pos.2 hP).le
  have hbr : ρ + P * B + c ≤ W - 1 / 2 ^ 60 := by linarith
  have hPP : P⁻¹ * P = 1 := inv_mul_cancel₀ hP0
  have hmain : ρ * x / P + x * B + x * P⁻¹ * c = x * P⁻¹ * (ρ + P * B + c) := by
    linear_combination (-(x * B)) * hPP
  have hmain' : x * P⁻¹ * (ρ + P * B + c) ≤ x * P⁻¹ * (W - 1 / 2 ^ 60) :=
    mul_le_mul_of_nonneg_left hbr (mul_nonneg hx0 hu0)
  have hx1 : x * P⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hP]
    linarith
  have hfail : ((x + N) + x * P⁻¹ * (x + N)) * g ≤ (x + N) * (2 * g) := by
    have : x * P⁻¹ * (x + N) ≤ x + N := by
      calc x * P⁻¹ * (x + N) ≤ 1 * (x + N) := mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = x + N := one_mul _
    nlinarith
  have hxslack : x * (2 * g + 2 / S) ≤ x * (P⁻¹ * (1 / 2 ^ 60)) := mul_le_mul_of_nonneg_left hxs hx0
  have hN1 : (N + 1) * (2 * g) ≤ m * ((N + 1) * (2 * g)) := le_mul_of_one_le_left (by positivity) hm1
  have hmslack : m * ((N + 1) * (2 * g) + 2 / S) ≤ m * (2 * P⁻¹) :=
    mul_le_mul_of_nonneg_left hNs (by linarith)
  have hmW : m * (2 * P⁻¹) ≤ m * (W * P⁻¹) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hu0) (by linarith)
  have hrhs : (x + m) * W / P = x * P⁻¹ * W + m * (W * P⁻¹) := by
    field_simp
  have hqS : 2 * ((x + m) / S) = x * (2 / S) + m * (2 / S) := by ring
  rw [hmain, hrhs, hqS]
  linarith

theorem small_realW (x qh q N ρ B c W : ℝ) (hx0 : 0 ≤ x) (hxq : x ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hq : x + 1 ≤ q) (hN0 : 0 ≤ N) (hN : N ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (hW : 2 ≤ W)
    (hcheck : ρ + 2 ^ digestBits * B + c + 1 / 2 ^ 60 ≤ W) :
    ρ * x / 2 ^ digestBits + x * B + x * (2 ^ digestBits)⁻¹ * c +
        ((x + N) + x * (2 ^ digestBits)⁻¹ * (x + N)) * (1 / 2) ^ (H0.slackOf digestBits + 1) +
        2 * (1 / 2) ^ (H0.slackOf digestBits + 1) + x * (2 ^ digestBits)⁻¹ * (2 ^ digestBits)⁻¹ +
        2 * (q / 2 ^ 256) ≤
      q * W / 2 ^ digestBits := by
  have hqh' : qh ≤ (2 : ℝ) ^ digestBits :=
    hqh.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  have hu0 : (0 : ℝ) ≤ ((2 : ℝ) ^ digestBits)⁻¹ := by positivity
  -- the negligible term of a level: the failing share and the guess of a pair
  have hxs : 2 * ((1 / 2 : ℝ) ^ (H0.slackOf digestBits + 1) +
      ((2 : ℝ) ^ digestBits)⁻¹ * ((2 : ℝ) ^ digestBits)⁻¹) + 2 / 2 ^ 256 ≤
      ((2 : ℝ) ^ digestBits)⁻¹ * (1 / 2 ^ 60) := by
    obtain ⟨hD, hG⟩ := slackOf_eq
    rw [hG, hD]
    norm_num
  have hNs : (N + 1) * (2 * ((1 / 2 : ℝ) ^ (H0.slackOf digestBits + 1) +
      ((2 : ℝ) ^ digestBits)⁻¹ * ((2 : ℝ) ^ digestBits)⁻¹)) + 2 / 2 ^ 256 ≤
      2 * ((2 : ℝ) ^ digestBits)⁻¹ := by
    obtain ⟨hD, hG⟩ := slackOf_eq
    rw [hG, hD] at hN ⊢
    norm_num at hN ⊢
    linarith
  have hcore := small_real_core x qh q N ρ B c W (2 ^ digestBits)
    ((1 / 2) ^ (H0.slackOf digestBits + 1) + ((2 : ℝ) ^ digestBits)⁻¹ * ((2 : ℝ) ^ digestBits)⁻¹) (2 ^ 256)
    hx0 hxq (by positivity) hqh' hq hN0 hW (by positivity) hxs hNs hcheck
  have hK : x ≤ (x + N) + x * ((2 : ℝ) ^ digestBits)⁻¹ * (x + N) := by
    have : 0 ≤ x * ((2 : ℝ) ^ digestBits)⁻¹ * (x + N) := mul_nonneg (mul_nonneg hx0 hu0) (add_nonneg hx0 hN0)
    linarith
  have hpair : x * (((2 : ℝ) ^ digestBits)⁻¹ * ((2 : ℝ) ^ digestBits)⁻¹) ≤
      ((x + N) + x * ((2 : ℝ) ^ digestBits)⁻¹ * (x + N)) *
        (((2 : ℝ) ^ digestBits)⁻¹ * ((2 : ℝ) ^ digestBits)⁻¹) :=
    mul_le_mul_of_nonneg_right hK (mul_nonneg hu0 hu0)
  have hrest : (0 : ℝ) ≤ 2 * (((2 : ℝ) ^ digestBits)⁻¹ * ((2 : ℝ) ^ digestBits)⁻¹) := by positivity
  linarith

theorem budget_div_ofReal (q bits : ℕ) :
    (q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((q : ℝ) / 2 ^ bits) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  push_cast
  norm_num

theorem ofReal_budget_bits (q bits D : ℕ) (hbits : bits ≤ D) :
    ENNReal.ofReal ((q : ℝ) * 2 ^ (D - bits) / 2 ^ D) = (q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
  have hW : (2 : ℝ) ^ D = 2 ^ bits * 2 ^ (D - bits) := by
    rw [← pow_add]
    congr 1
    omega
  rw [budget_div_ofReal, hW]
  congr 1
  field_simp

end leanSphincs.Security.ForsPotential
