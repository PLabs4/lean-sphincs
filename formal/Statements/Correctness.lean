module

public import Proof.Correctness.Numbers
public import Proof.Correctness.Transfer
public import Proof.Rpm.Keys
public import Proof.Spec.Main

@[expose] public section

/-!
# leanSphincs: correctness

An adversary calls `π` and `π⁻¹` and then chooses a 32-byte seed and a 36-byte message. The signer of
`Scheme/Spec.lean`, under the keys of that seed, returns a signature of that message that the
verifier accepts, except with probability `(q + 2^35)² / 2^508` over the random permutation, `q` the
adversary's calls. A signature that the signer returns always verifies; the signer returns none when
one of its searches reaches its limit of `2^32` attempts, and the bound is on that event.
-/

namespace leanSphincs

open Model Signing Rpm.Cost
open scoped ENNReal

/-- Correctness: for a seed and a message that an adversary chooses after `q` calls of `π` and
`π⁻¹`, the signer returns a signature that verifies, except with probability
`(q + 2^35)² / 2^508`. -/
theorem correctness (profile : Spec.Profile) :
    Correct (Spec.scheme profile) fun q ↦ ((q : ℝ≥0∞) + 2 ^ 35) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
  cases profile
  · let : Params := standardUsersKey
    -- key generation and one signature make fewer than `2^35` calls
    have hcosts : keygenCost + signCost ≤ 282_639 + 17_180_334_033 := by decide +kernel
    have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 13)⁻¹ := rfl
    have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
    have h := Spec.correct_of_rpm .standard
      (Correctness.rpmScheme_correct ((2 : ℝ≥0∞)⁻¹ ^ 509)
        (by rw [hland]; exact Correctness.landShare_pow_le)
        (by rw [henc]; exact Correctness.rejectShare_pow_le))
    exact fun q adversary hq ↦ (h q adversary hq).trans (Correctness.bound_le q _ (by omega))
  · let : Params := automatedUsersKey
    have hcosts : keygenCost + signCost ≤ 2_315_255_808 + 19_495_307_215 := by decide +kernel
    have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
    have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
    have h := Spec.correct_of_rpm .automated
      (Correctness.rpmScheme_correct ((2 : ℝ≥0∞)⁻¹ ^ 509) (by rw [hland]; simp)
        (by rw [henc]; exact Correctness.rejectShare_pow_le))
    exact fun q adversary hq ↦ (h q adversary hq).trans (Correctness.bound_le q _ (by omega))

end leanSphincs
