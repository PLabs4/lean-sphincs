module

public import Proof.Rpm.Keys
public import Proof.Signing.Main
public import Proof.Spec.SigningCost

@[expose] public section

/-! The signing bound of the scheme of `Scheme/Spec.lean` for the two profiles: the bound of the
proofs' scheme with the certificate of each key (`searchesWithin_of_certificate`), carried to
`Scheme/Spec.lean` (`Spec.signsWithin_of_searches`). -/

namespace leanSphincs.Signing

open Model Rpm.Cost
open scoped ENNReal

/-- The standard profile signs within 267,017 calls of `π`, except with probability `2^-144`. -/
theorem specScheme_signsWithin_standard :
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
theorem specScheme_signsWithin_automated :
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

end leanSphincs.Signing
