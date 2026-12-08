module

public import Statements.Security
public import Proof.Signing.Main

@[expose] public section

/-!
# leanSphincs: signing is fast

The signer searches a randomizer whose index is a kept instance and, at every layer, a counter whose
digits sum to 340, each search capped at `2^32` attempts. For every message, after key generation
from a uniform seed, it returns a signature within the number of permutation calls below, except with
probability `2^-144` over the seed and the random permutation: the searches are bounded together.

Stated on the proofs' form of the scheme (`Proof/Generic/`). The restatement on `Scheme/Spec.lean`,
through the bridge of `Proof/Spec/`, is in progress.
-/

namespace leanSphincs

open Model Signing Rpm.Cost
open scoped ENNReal

/-- The standard users' key signs within 1,051,977 calls of `π`, except with probability `2^-144`. -/
theorem signingFastStandardUsers :
    letI := standardUsersKey
    SignsWithin Rpm.rpmScheme 1_051_977 ((2 : ℝ≥0∞)⁻¹ ^ 144) := by
  let : Params := standardUsersKey
  have hfixed : signFixedCost = 182_224 := by decide +kernel
  have hcosts : keygenCost + signCost ≤ 282_639 + 17_180_334_033 := by decide +kernel
  have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 13)⁻¹ := rfl
  have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
  have h := signsWithin_of_certificate searchesStandard (by decide) (by decide +kernel)
    (by rw [hland, henc]; exact certificate_standard.mono hcosts)
  rwa [hfixed] at h

/-- The automated users' key signs within 377,673 calls of `π`, except with probability `2^-144`. -/
theorem signingFastAutomatedUsers :
    letI := automatedUsersKey
    SignsWithin Rpm.rpmScheme 377_673 ((2 : ℝ≥0∞)⁻¹ ^ 144) := by
  let : Params := automatedUsersKey
  have hfixed : signFixedCost = 182_224 := by decide +kernel
  have hcosts : keygenCost + signCost ≤ 2_315_255_808 + 19_495_307_215 := by decide +kernel
  have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
  have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
  have h := signsWithin_of_certificate searchesAutomated (by decide) (by decide +kernel)
    (by rw [hland, henc]; exact certificate_automated.mono hcosts)
  rwa [hfixed] at h

end leanSphincs
