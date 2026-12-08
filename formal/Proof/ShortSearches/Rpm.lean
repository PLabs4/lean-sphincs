module

public import Proof.ShortSearches.Rom
public import Proof.Rpm.Security
public import Proof.Correctness.Numbers

@[expose] public section

/-!
# Security over the random permutation, with short searches

Security at the adversary's own count over the random permutation, with the slack of a signer whose
searches stay short (`stronglyUnforgeable_of_budgeted`), and the numbers of the two keys: a
randomizer search of the standard profile that rejects a block of `2^21` answers, and a counter
search that rejects its first 393,216 answers, each have probability at most `2^-287`.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.ShortSearches

open Model Transfer Rpm Rpm.Cost Signing Correctness

/-! ### The numbers -/

/-- A ratio of naturals whose `a`-th power is at most `num / den`, with `(num / den) ^ b ≤ 2^-e`, has
an `a * b`-th power of at most `2^-e`. -/
theorem pow_mul_le_half_pow {x : ℝ} {c d : ℕ} (a b e num den : ℕ) (hx : x = (c : ℝ) / d)
    (hd : 0 < d) (hden : 0 < den) (h : den * c ^ a ≤ num * d ^ a)
    (h2 : 2 ^ e * num ^ b ≤ den ^ b) : x ^ (a * b) ≤ (1 / 2) ^ e := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h1 : x ^ a ≤ (num : ℝ) / den := by
    rw [hx, div_pow, div_le_div_iff₀ (by positivity) hden']
    have hc : ((den * c ^ a : ℕ) : ℝ) ≤ ((num * d ^ a : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc
    linarith
  have h3 : ((num : ℝ) / den) ^ b ≤ (1 / 2) ^ e := by
    rw [div_pow, one_div, inv_pow, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have hc : ((2 ^ e * num ^ b : ℕ) : ℝ) ≤ ((den ^ b : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at hc
    linarith
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hx0 a) h1 b).trans h3

theorem ofReal_pow_le_inv_two_pow {x : ℝ} (hx0 : 0 ≤ x) {n e : ℕ} (h : x ^ n ≤ (1 / 2) ^ e) :
    ENNReal.ofReal x ^ n ≤ (2 : ℝ≥0∞)⁻¹ ^ e := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ e = ENNReal.ofReal ((1 / 2) ^ e) := by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_pow hx0, h2]
  exact ENNReal.ofReal_le_ofReal h

/-- A counter search that rejects 393,216 answers in a row: at most `2^-287`. -/
theorem rejectShare_pow_short : rejectShare ^ 393216 ≤ (2 : ℝ≥0∞)⁻¹ ^ 287 := by
  rw [rejectShare_eq]
  refine ofReal_pow_le_inv_two_pow (by norm_num) ?_
  exact pow_mul_le_half_pow (c := 2 ^ 144 - 12971737023669964696945882972726250491320)
    (d := 2 ^ 144) 4096 96 287 1 8 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- A randomizer search of the standard profile that rejects `2^21` answers in a row: at most
`2^-287`. -/
theorem landShare_pow_short : (1 - ((2 : ℝ≥0∞) ^ 13)⁻¹) ^ 2 ^ 21 ≤ (2 : ℝ≥0∞)⁻¹ ^ 287 := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 13)⁻¹) = ENNReal.ofReal (1 - (2 ^ 13)⁻¹) := by
    simp (disch := positivity) only [ENNReal.ofReal_sub, ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
  rw [hg]
  refine ofReal_pow_le_inv_two_pow (by norm_num) ?_
  exact pow_mul_le_half_pow (c := 8191) (d := 8192) 4096 512 287 5 8 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

/-! ### Over the random permutation -/

variable [Params]

/-- Security within every budget gives security of the scheme over `π` at the adversary's own count,
with the slack of a signer whose searches stay short: key generation, `signatureLimit` signatures of
at most `shortSignCost ℓ Te` hash queries each, the verification, and two. -/
theorem stronglyUnforgeable_of_budgeted {bits k ℓ Te : ℕ}
    (hbud : Game.HasBudgetedSecurityBits bits) (hℓ : ℓ ≤ digestBits) (hTe0 : 0 < Te)
    (hTe : Te ≤ 2 ^ 32) (hbits : bits ≤ k) (hk : 2 * k + 2 + bits ≤ 509)
    (hsmall : keygenCost + signatureLimit * signCost + verifierCost ≤ 2 ^ k)
    (hland : landFail ^ 2 ^ ℓ ≤ (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1))
    (henc : encodeFail ^ Te ≤ (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1)) :
    StronglyUnforgeableOnPaths rpmScheme signatureLimit
      (keygenCost + signatureLimit * shortSignCost ℓ Te + verifierCost + 2) bits := by
  have hrom := romBoundAdv_of_budgeted hbud hℓ hTe0 hTe hbits hsmall hland henc
  have hwin : StronglyUnforgeableWithWin schemeOverPermutation signatureLimit
      (keygenCost + signatureLimit * shortSignCost ℓ Te + verifierCost + 1 + 1) bits :=
    stronglyUnforgeable_of_romBoundAdv keccakReading shakeXofReading scheme (k := k) hbits hk hrom
      (fun seed ↦ by
        have h := rpm_keygen_cost seed
        rw [rpmScheme_generateKeys] at h
        exact h)
      (fun sk r ↦ by
        have h := rpm_sign_cost sk r
        rw [rpmScheme_sign] at h
        exact h)
      (fun pk f ↦ by
        have h := rpm_verify_cost pk f.message f.signature
        rw [rpmScheme_verify] at h
        exact h)
      hsmall
  intro q adversary hq hn
  rw [plainForgeryGame_rpmScheme adversary hn]
  exact hwin q (fun pk ↦ signedMessage <$> adversary pk) (fun pk ↦ isWeightBound_map _ (hq pk))
    fun pk ↦ isWeightBound_map _ (hn pk)

end leanSphincs.ShortSearches

end
