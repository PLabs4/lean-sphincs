module

public import Proof.Rpm.Keys
public import Proof.Signing.Main
public import Proof.Spec.SigningCost

@[expose] public section

/-!
# leanSphincs: signing is fast

The signer of `Scheme/Spec.lean` searches for a randomizer and for three counters, each search
stopping after `2^32` attempts. For every message, after key generation from a uniform seed, it
returns a signature within the number of calls of `π` below, except with probability `2^-144` over
the seed and the random permutation: the searches are bounded together. Outside its searches a
signature makes 91,331 calls.
-/

namespace leanSphincs

open Model Signing Rpm.Cost
open scoped ENNReal

/-- The standard profile signs within 961,084 calls of `π`, except with probability `2^-144`. -/
theorem signingFastStandardUsers :
    SignsWithin (Spec.scheme .standard) 961_084 ((2 : ℝ≥0∞)⁻¹ ^ 144) := by
  have h := Spec.signsWithin_of_searches .standard searchesStandard ((2 : ℝ≥0∞)⁻¹ ^ 144)
    fun message ↦ by
      let : Params := standardUsersKey
      -- the certificate's budget is more than key generation and one signature of the proofs' form make
      have hcosts : keygenCost + signCost ≤ 282_639 + 17_180_334_033 := by decide +kernel
      have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 13)⁻¹ := rfl
      have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
      exact searchesWithin_of_certificate searchesStandard (by decide) (by decide +kernel)
        (by rw [hland, henc]; exact certificate_standard.mono hcosts) message
  rwa [show Spec.signFixed + searchesStandard = 961_084 from by decide] at h

/-- The automated profile signs within 286,780 calls of `π`, except with probability `2^-144`. -/
theorem signingFastAutomatedUsers :
    SignsWithin (Spec.scheme .automated) 286_780 ((2 : ℝ≥0∞)⁻¹ ^ 144) := by
  have h := Spec.signsWithin_of_searches .automated searchesAutomated ((2 : ℝ≥0∞)⁻¹ ^ 144)
    fun message ↦ by
      let : Params := automatedUsersKey
      -- the certificate's budget is more than key generation and one signature of the proofs' form make
      have hcosts : keygenCost + signCost ≤ 2_315_255_808 + 19_495_307_215 := by decide +kernel
      have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
      have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
      exact searchesWithin_of_certificate searchesAutomated (by decide) (by decide +kernel)
        (by rw [hland, henc]; exact certificate_automated.mono hcosts) message
  rwa [show Spec.signFixed + searchesAutomated = 286_780 from by decide] at h

end leanSphincs
