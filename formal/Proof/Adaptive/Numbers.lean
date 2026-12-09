module

public import Proof.Adaptive.Interface

@[expose] public section

/-! The numbers of the adaptive signing bound: a certificate for each key, over `limit + 1`
signatures (`CertificateN`). Each `T` is the least for which such numbers exist: the main inequality
asks `(T + 1) log z ≥ log ((N + 1) Mg z Mc³) + 144 log 2` (up to the room `2^-200`), whose right
side over `log z` is at least 218,175.75 for the standard users and 225,929.84 for the automated
users. -/

open ENNReal

namespace leanSphincs.Signing

/-- The main inequality of `CertificateN` over the reals, from bounds on its powers. -/
theorem real_mainN {rg rc z Mg Mc L : ℝ} {n N : ℕ} (hrg : 0 ≤ rg) (hrc : 0 ≤ rc) (hz : 1 ≤ z)
    (hMg : 0 ≤ Mg) (hMc : 0 ≤ Mc) (hL : 0 < L) (hlow : L ≤ z ^ n) (hup : z ^ n ≤ 2 ^ 200)
    (hg : (rg * z) ^ 2 ^ 32 ≤ (1 / 2) ^ 400) (hc : (rc * z) ^ 2 ^ 32 ≤ (1 / 2) ^ 400)
    (h : ((N + 1 : ℕ) : ℝ) * ((Mg + 2 ^ 200 * (1 / 2) ^ 400) * z ^ 1 *
        (Mc + 2 ^ 200 * (1 / 2) ^ 400) ^ 3 / L) + 2⁻¹ ^ 200 ≤ 2⁻¹ ^ 144) :
    ((N + 1 : ℕ) : ℝ) * ((Mg + z ^ n * (rg * z) ^ 2 ^ 32) * z ^ 1 *
        (Mc + z ^ n * (rc * z) ^ 2 ^ 32) ^ 3 / z ^ n) + 2⁻¹ ^ 200 ≤ 2⁻¹ ^ 144 := by
  have hz0 : 0 ≤ z := by linarith
  have h1 : z ^ n * (rg * z) ^ 2 ^ 32 ≤ 2 ^ 200 * (1 / 2) ^ 400 :=
    mul_le_mul hup hg (by positivity) (by positivity)
  have h2 : z ^ n * (rc * z) ^ 2 ^ 32 ≤ 2 ^ 200 * (1 / 2) ^ 400 :=
    mul_le_mul hup hc (by positivity) (by positivity)
  refine le_trans ?_ h
  gcongr

/-- A certificate over the reals is a certificate. -/
theorem certificateN_of_real {rg rc z Mg Mc : ℝ} {T N : ℕ} (hrg0 : 0 ≤ rg) (hrg1 : rg ≤ 1)
    (hrc0 : 0 ≤ rc) (hrc1 : rc ≤ 1) (hz : 1 ≤ z)
    (hMg : (1 - rg) * z + rg * z * Mg ≤ Mg) (hzMg : z ≤ Mg)
    (hMc : (1 - rc) * z + rc * z * Mc ≤ Mc) (hzMc : z ≤ Mc)
    (h : ((N + 1 : ℕ) : ℝ) * ((Mg + z ^ (T + 1) * (rg * z) ^ 2 ^ 32) * z ^ 1 *
        (Mc + z ^ (T + 1) * (rc * z) ^ 2 ^ 32) ^ 3 / z ^ (T + 1)) + 2⁻¹ ^ 200 ≤ 2⁻¹ ^ 144) :
    CertificateN (ENNReal.ofReal rg) (ENNReal.ofReal rc) T N := by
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

set_option exponentiation.threshold 600 in
/-- The standard users: 218,175 search queries over 340,001 signatures, at `z = 1761 / 1760`. -/
theorem certificateN_standard :
    CertificateN (1 - ((2 : ℝ≥0∞) ^ 8)⁻¹) rejectShare 218_175 340_000 := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 8)⁻¹) = ENNReal.ofReal (1 - (2 ^ 8)⁻¹) := by
    simp (disch := positivity) only [ENNReal.ofReal_sub, ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
  rw [hg, rejectShare_eq]
  refine certificateN_of_real (z := 1761 / 1760) (Mg := 1761 / 1505)
    (Mc := 2855403612335350978915212489371365889401815 /
      67810462519023086223247705290320701154263)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  refine real_mainN (L := 662879360010235080255508526579605218271638747341548211)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ (by norm_num)
  · exact le_pow_of_nat (a := 1760) (b := 1761)
      (c := 662879360010235080255508526579605218271638747341548211) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat (a := 1760) (b := 1761) (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_tiny (c := 89811) (d := 90112) 8 24 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)
  · exact pow_le_tiny (c := 4906096133214218068051634772277349210614537257)
      (d := 4906163943676737091137858019982639531315691520) 16 16 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 600 in
/-- The automated users: 225,929 search queries over 32,610,001 signatures, at `z = 5278 / 5275`. -/
theorem certificateN_automated :
    CertificateN (1 - ((2 : ℝ≥0∞) ^ 0)⁻¹) rejectShare 225_929 32_610_000 := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 0)⁻¹) = ENNReal.ofReal 0 := by simp
  rw [hg, rejectShare_eq]
  refine certificateN_of_real (z := 5278 / 5275) (Mg := 5278 / 5275)
    (Mc := 1426350583561043201468341048542690626941395 /
      32554008652879255122358656502168032817619)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  refine real_mainN (L := 61244641658620425659224967663985876687610620025008964069)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ (by norm_num)
  · exact le_pow_of_nat (a := 5275) (b := 5278)
      (c := 61244641658620425659224967663985876687610620025008964069) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat (a := 5275) (b := 5278) (by norm_num) (by norm_num) (by decide +kernel)
  · rw [zero_mul, zero_pow (by norm_num)]
    positivity
  · exact pow_le_tiny (c := 7352179270614606179209690042044250179904465543)
      (d := 7352276932640564816975057118013756684002918400) 16 16 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)

end leanSphincs.Signing

end
