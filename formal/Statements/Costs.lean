module

public import Proof.Signing.Spec
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanSPHINCS: the costs of the honest parties

Key generation and verification make a fixed number of calls of `π` (`fixedCosts…`). Signing is
bounded for a message chosen by an adversary that sees the public key, makes its own calls of `π`
and `π⁻¹` and asks for earlier signatures, except with a probability linear in those calls
(`signingCost…`).
-/

namespace leanSphincs

open Model
open scoped ENNReal

/-- The standard profile: key generation makes at most 565,258 calls of `π` and a verification at
most 829. -/
theorem fixedCostsStandardUsers : CostsAtMost (Spec.scheme .standard) 565_258 829 :=
  Spec.costsAtMost .standard

/-- The automated profile: key generation makes at most 144,703,488 calls of `π` and a verification
at most 829. -/
theorem fixedCostsAutomatedUsers : CostsAtMost (Spec.scheme .automated) 144_703_488 829 :=
  Spec.costsAtMost .automated

/-- The standard profile: for a message an adversary chooses after at most `q` calls of `π` and
`π⁻¹` and at most 340,000 signatures, the signer returns a signature within 289,468 calls of `π`,
except with probability `(q + 1) · 2^-144`. -/
theorem signingCostStandardUsers :
    SignsWithin (Spec.scheme .standard) (maxSignings := 340_000) (calls := 289_468)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) :=
  Signing.specScheme_signsWithin_standard

/-- The automated profile: for a message an adversary chooses after at most `q` calls of `π` and
`π⁻¹` and at most 32,610,000 signatures, the signer returns a signature within 297,222 calls of `π`,
except with probability `(q + 1) · 2^-144`. -/
theorem signingCostAutomatedUsers :
    SignsWithin (Spec.scheme .automated) (maxSignings := 32_610_000) (calls := 297_222)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) :=
  Signing.specScheme_signsWithin_automated

end leanSphincs
