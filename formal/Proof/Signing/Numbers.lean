module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! The numbers of the signing bound: a Chernoff parameter `z` and fixed points `Mg`, `Mc` of the two
searches for which more than `T` search queries, a failure or the transfer's term weigh at most
`2^-144`. Each `T` is the least for which such numbers exist: with `Mg` and `Mc` the fixed points at
`z`, the main inequality asks `(T + 1) log z ≥ log (Mg z Mc³) + 144 log 2`, whose right side over
`log z` is at least 195,724.7 for the standard users and 195,449.2 for the automated users, at `z`
near `1766 / 1765`. -/

open ENNReal

namespace leanSphincs.Signing

/-- A certificate for `T` search queries: `ρg` and `ρc` are the shares of answers that the randomizer
search and a counter search reject, `Q` the worst-case permutation calls of key generation and one
signature. -/
def Certificate (ρg ρc : ℝ≥0∞) (T Q : ℕ) : Prop :=
  ∃ z Mg Mc : ℝ≥0∞, 1 ≤ z ∧ z ≠ ⊤ ∧
    (1 - ρg) * z + ρg * z * Mg ≤ Mg ∧ z ≤ Mg ∧
    (1 - ρc) * z + ρc * z * Mc ≤ Mc ∧ z ≤ Mc ∧
    (Mg + z ^ (T + 1) * (ρg * z) ^ 2 ^ 32) * z ^ 1 *
        (Mc + z ^ (T + 1) * (ρc * z) ^ 2 ^ 32) ^ 3 / z ^ (T + 1) +
      (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (2 : ℝ≥0∞)⁻¹ ^ 144

/-- The share of hash outputs whose 36 digits do not sum to 340. -/
noncomputable def rejectShare : ℝ≥0∞ :=
  1 - (12971737023669964696945882972726250491320 : ℝ≥0∞) / 2 ^ 144

/-- The search queries of the standard users' bound. -/
def searchesStandard : ℕ := 195_724

/-- The search queries of the automated users' bound. -/
def searchesAutomated : ℕ := 195_449

/-- A lower bound on a power of a ratio of naturals, from an inequality of naturals. -/
theorem le_pow_of_nat {z L : ℝ} {a b c n : ℕ} (hz : z = (b : ℝ) / a) (hL : L = c) (ha : 0 < a)
    (h : c * a ^ n ≤ b ^ n) : L ≤ z ^ n := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [hz, hL, div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

/-- An upper bound by a power of two on a power of a ratio of naturals. -/
theorem pow_le_of_nat {z : ℝ} {a b k n : ℕ} (hz : z = (b : ℝ) / a) (ha : 0 < a)
    (h : b ^ n ≤ 2 ^ k * a ^ n) : z ^ n ≤ 2 ^ k := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [hz, div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast h

/-- A ratio of naturals whose `2^a`-th power is at most a half has a negligible `2^32`-th power. -/
theorem pow_le_tiny {x : ℝ} {c d : ℕ} (a b : ℕ) (hx : x = (c : ℝ) / d) (hd : 0 < d)
    (hab : a + b = 32) (hb : 400 ≤ 2 ^ b) (h : 2 * c ^ 2 ^ a ≤ d ^ 2 ^ a) :
    x ^ 2 ^ 32 ≤ (1 / 2) ^ 400 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h2 : x ^ 2 ^ a ≤ 1 / 2 := by
    rw [hx, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast h
  rw [← hab, pow_add, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h2 _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)

/-- The main inequality of a certificate over the reals, from bounds on its powers. -/
theorem real_main {rg rc z Mg Mc L : ℝ} {n Q : ℕ} (hrg : 0 ≤ rg) (hrc : 0 ≤ rc) (hz : 1 ≤ z)
    (hMg : 0 ≤ Mg) (hMc : 0 ≤ Mc) (hL : 0 < L) (hlow : L ≤ z ^ n) (hup : z ^ n ≤ 2 ^ 170)
    (hg : (rg * z) ^ 2 ^ 32 ≤ (1 / 2) ^ 400) (hc : (rc * z) ^ 2 ^ 32 ≤ (1 / 2) ^ 400)
    (h : (Mg + 2 ^ 170 * (1 / 2) ^ 400) * z ^ 1 * (Mc + 2 ^ 170 * (1 / 2) ^ 400) ^ 3 / L +
      (Q : ℝ) ^ 2 / 2 ^ 509 ≤ 2⁻¹ ^ 144) :
    (Mg + z ^ n * (rg * z) ^ 2 ^ 32) * z ^ 1 * (Mc + z ^ n * (rc * z) ^ 2 ^ 32) ^ 3 / z ^ n +
      (Q : ℝ) ^ 2 / 2 ^ 509 ≤ 2⁻¹ ^ 144 := by
  have hz0 : 0 ≤ z := by linarith
  have h1 : z ^ n * (rg * z) ^ 2 ^ 32 ≤ 2 ^ 170 * (1 / 2) ^ 400 :=
    mul_le_mul hup hg (by positivity) (by positivity)
  have h2 : z ^ n * (rc * z) ^ 2 ^ 32 ≤ 2 ^ 170 * (1 / 2) ^ 400 :=
    mul_le_mul hup hc (by positivity) (by positivity)
  refine le_trans ?_ h
  gcongr

/-- A certificate over the reals is a certificate. -/
theorem certificate_of_real {rg rc z Mg Mc : ℝ} {T Q : ℕ} (hrg0 : 0 ≤ rg) (hrg1 : rg ≤ 1)
    (hrc0 : 0 ≤ rc) (hrc1 : rc ≤ 1) (hz : 1 ≤ z)
    (hMg : (1 - rg) * z + rg * z * Mg ≤ Mg) (hzMg : z ≤ Mg)
    (hMc : (1 - rc) * z + rc * z * Mc ≤ Mc) (hzMc : z ≤ Mc)
    (h : (Mg + z ^ (T + 1) * (rg * z) ^ 2 ^ 32) * z ^ 1 *
        (Mc + z ^ (T + 1) * (rc * z) ^ 2 ^ 32) ^ 3 / z ^ (T + 1) +
      (Q : ℝ) ^ 2 / 2 ^ 509 ≤ 2⁻¹ ^ 144) :
    Certificate (ENNReal.ofReal rg) (ENNReal.ofReal rc) T Q := by
  have hz0 : 0 < z := by linarith
  have hMg0 : 0 ≤ Mg := by linarith
  have hMc0 : 0 ≤ Mc := by linarith
  have fix : ∀ r M : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ M → (1 - r) * z + r * z * M ≤ M →
      (1 - ENNReal.ofReal r) * ENNReal.ofReal z +
        ENNReal.ofReal r * ENNReal.ofReal z * ENNReal.ofReal M ≤ ENNReal.ofReal M := by
    intro r M hr0 hr1 hM0 hle
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ← ENNReal.ofReal_mul (sub_nonneg.2 hr1),
      ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (mul_nonneg hr0 hz0.le),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hr1) hz0.le)
        (mul_nonneg (mul_nonneg hr0 hz0.le) hM0)]
    exact ENNReal.ofReal_le_ofReal hle
  refine ⟨ENNReal.ofReal z, ENNReal.ofReal Mg, ENNReal.ofReal Mc, ?_, ENNReal.ofReal_ne_top,
    fix rg Mg hrg0 hrg1 hMg0 hMg, ENNReal.ofReal_le_ofReal hzMg,
    fix rc Mc hrc0 hrc1 hMc0 hMc, ENNReal.ofReal_le_ofReal hzMc, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hz
  · have key := ENNReal.ofReal_le_ofReal h
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat] at key
    exact key

/-- The reject share as a real number. -/
theorem rejectShare_eq : rejectShare =
    ENNReal.ofReal (1 - 12971737023669964696945882972726250491320 / 2 ^ 144) := by
  unfold rejectShare
  simp (disch := positivity) only [ENNReal.ofReal_sub, ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]

set_option exponentiation.threshold 600 in
/-- The certificate of the standard users' bound, for a budget of 565,258 + 17,180,011,332 calls: what
key generation and one signature make at most (`Certificate.mono` lowers the budget). -/
theorem certificate_standard :
    Certificate (1 - ((2 : ℝ≥0∞) ^ 8)⁻¹) rejectShare searchesStandard (565_258 + 17_180_011_332) := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 8)⁻¹) = ENNReal.ofReal (1 - (2 ^ 8)⁻¹) := by
    simp (disch := positivity) only [ENNReal.ofReal_sub, ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
  rw [hg, rejectShare_eq]
  refine certificate_of_real (z := 1766 / 1765) (Mg := 883 / 755)
    (Mc := 1431755473987572353425401833114659897979445 /
      37958899079408407079419441074137303855669)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  refine real_main (L := 1400549147392499231006473697269704230756503519232)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ (by norm_num)
  · exact le_pow_of_nat (a := 1765) (b := 1766)
      (c := 1400549147392499231006473697269704230756503519232) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat (a := 1765) (b := 1766) (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_tiny (c := 45033) (d := 45184) 8 24 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)
  · exact pow_le_tiny (c := 2460012995813829956893579502510448241324608971)
      (d := 2460050954712909365300658921951522378628464640) 16 16 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 600 in
/-- The certificate of the automated users' bound, for a budget of 144,703,488 + 17,180,011,332
calls: what key generation and one signature make at most. -/
theorem certificate_automated :
    Certificate (1 - ((2 : ℝ≥0∞) ^ 0)⁻¹) rejectShare searchesAutomated
      (144_703_488 + 17_180_011_332) := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 0)⁻¹) = ENNReal.ofReal 0 := by simp
  rw [hg, rejectShare_eq]
  refine certificate_of_real (z := 1766 / 1765) (Mg := 1766 / 1765)
    (Mc := 1431755473987572353425401833114659897979445 /
      37958899079408407079419441074137303855669)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  refine real_main (L := 1198055913015233219209486997116015136101808209920)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ (by norm_num)
  · exact le_pow_of_nat (a := 1765) (b := 1766)
      (c := 1198055913015233219209486997116015136101808209920) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat (a := 1765) (b := 1766) (by norm_num) (by norm_num) (by decide +kernel)
  · rw [zero_mul, zero_pow (by norm_num)]
    positivity
  · exact pow_le_tiny (c := 2460012995813829956893579502510448241324608971)
      (d := 2460050954712909365300658921951522378628464640) 16 16 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)

end leanSphincs.Signing
