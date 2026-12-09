module

public import Proof.Adaptive.Final

@[expose] public section

/-! The signing bound of the scheme of `Scheme/Spec.lean` for the two profiles: the certificate of
each key over `limit + 1` signatures (`certificateN_standard`, `certificateN_automated`) with the
assembly `Spec.signsWithin_of_certificateN`. -/

namespace leanSphincs.Signing

open Model Rpm.Cost
open scoped ENNReal

/-- The standard profile signs a message of the adversary's choice within 289,468 calls of `π`. -/
theorem specScheme_signsWithin_standard :
    SignsWithin (Spec.scheme .standard) (maxSignings := 340_000) (calls := 289_468)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) := by
  obtain ⟨z, Mg, Mc, hz, hzt, hg, hg1, hc, hc1, hmain⟩ := certificateN_standard
  have h := Spec.signsWithin_of_certificateN .standard 218_175 hz hzt ?_ hg1 ?_ hc1 ?_
    (by decide +kernel)
  · rwa [show Spec.signFixed + 218_175 = 289_468 from by decide] at h
  all_goals
    have hland : (letI := Spec.Profile.standard.params; landFail) = 1 - ((2 : ℝ≥0∞) ^ 8)⁻¹ := rfl
    have henc : (letI := Spec.Profile.standard.params; encodeFail) = rejectShare := by
      simp [encodeFail, rejectShare, codeWords]
  · rwa [hland]
  · rwa [henc]
  · have hd : (letI := Spec.Profile.standard.params; digestCalls * digestCallCost) = 1 := by decide
    unfold freshBound
    rw [hland, henc, hd]
    exact hmain

/-- The automated profile signs a message of the adversary's choice within 297,222 calls of `π`. -/
theorem specScheme_signsWithin_automated :
    SignsWithin (Spec.scheme .automated) (maxSignings := 32_610_000) (calls := 297_222)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) := by
  obtain ⟨z, Mg, Mc, hz, hzt, hg, hg1, hc, hc1, hmain⟩ := certificateN_automated
  have h := Spec.signsWithin_of_certificateN .automated 225_929 hz hzt ?_ hg1 ?_ hc1 ?_
    (by decide +kernel)
  · rwa [show Spec.signFixed + 225_929 = 297_222 from by decide] at h
  all_goals
    have hland : (letI := Spec.Profile.automated.params; landFail) = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
    have henc : (letI := Spec.Profile.automated.params; encodeFail) = rejectShare := by
      simp [encodeFail, rejectShare, codeWords]
  · rwa [hland]
  · rwa [henc]
  · have hd : (letI := Spec.Profile.automated.params; digestCalls * digestCallCost) = 1 := by decide
    unfold freshBound
    rw [hland, henc, hd]
    exact hmain

end leanSphincs.Signing

end
