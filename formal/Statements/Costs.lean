module

public import Proof.Rpm.Keys
public import Proof.Signing.Main
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanSphincs: the costs of the honest parties

The worst-case costs of key generation, of one signature and of one verification.

The signer of `Scheme/Spec.lean` searches for a randomizer and for three counters, each search
stopping after `2^32` attempts. For every message, after key generation from a uniform seed, it
returns a signature within the number of calls of `π` below, except with probability `2^-144` over
the seed and the random permutation: the searches are bounded together. Outside its searches a
signature makes 71,293 calls.
-/

namespace leanSphincs

open Model

/-- The standard profile: key generation, one signature and one verification make at most 565,258,
17,179,940,477 and 829 calls of `π`. -/
theorem costsStandardUsers :
    CostsAtMost (Spec.scheme .standard) 565_258 17_179_940_477 829 :=
  Spec.costsAtMost .standard

/-- The automated profile: key generation, one signature and one verification make at most
144,703,488, 17,179,940,477 and 829 calls of `π`. -/
theorem costsAutomatedUsers :
    CostsAtMost (Spec.scheme .automated) 144_703_488 17_179_940_477 829 :=
  Spec.costsAtMost .automated

section SigningFast

open Signing Rpm.Cost
open scoped ENNReal

/-- The standard profile signs within 267,017 calls of `π`, except with probability `2^-144`. -/
theorem signingFastStandardUsers :
    SignsWithin (Spec.scheme .standard) 267_017 ((2 : ℝ≥0∞)⁻¹ ^ 144) := by
  have h := Spec.signsWithin_of_searches .standard searchesStandard ((2 : ℝ≥0∞)⁻¹ ^ 144)
    fun message ↦ by
      let : Params := standardUsersKey
      -- the certificate's budget is what key generation and one signature of the proofs' form make at most
      have hcosts : keygenCost + signCost ≤ 565_258 + 17_180_011_332 := by decide +kernel
      have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 8)⁻¹ := rfl
      have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
      exact searchesWithin_of_certificate searchesStandard (by decide) (by decide +kernel)
        (by rw [hland, henc]; exact certificate_standard.mono hcosts) message
  rwa [show Spec.signFixed + searchesStandard = 267_017 from by decide] at h

/-- The automated profile signs within 266,742 calls of `π`, except with probability `2^-144`. -/
theorem signingFastAutomatedUsers :
    SignsWithin (Spec.scheme .automated) 266_742 ((2 : ℝ≥0∞)⁻¹ ^ 144) := by
  have h := Spec.signsWithin_of_searches .automated searchesAutomated ((2 : ℝ≥0∞)⁻¹ ^ 144)
    fun message ↦ by
      let : Params := automatedUsersKey
      -- the certificate's budget is what key generation and one signature of the proofs' form make at most
      have hcosts : keygenCost + signCost ≤ 144_703_488 + 17_180_011_332 := by decide +kernel
      have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
      have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
      exact searchesWithin_of_certificate searchesAutomated (by decide) (by decide +kernel)
        (by rw [hland, henc]; exact certificate_automated.mono hcosts) message
  rwa [show Spec.signFixed + searchesAutomated = 266_742 from by decide] at h

end SigningFast

end leanSphincs
