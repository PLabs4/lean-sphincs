module

public import leanSphincs.Model.GameRpm
public import leanSphincs.Proof.Rpm.Security

@[expose] public section

/-! From the random-oracle claims to the claims in the random-permutation model. -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Common Common.SufCma

/-- `SecurityBits` gives `SecurityBitsRpm`. -/
theorem securityBitsRpm_of (P : Params) (hshake : @shakeOutputBits P = 8 * 126) {bits : ℕ}
    (h : SecurityBits P bits) : SecurityBitsRpm P bits :=
  ⟨hshake, fun Q hQ adversary hadv ↦ @Rpm.rpm_of_bits P hshake bits h Q hQ adversary hadv⟩

open Rpm.Cost in
/-- `SecurityBits` at 143 bits gives the form at the adversary's own count (`StronglyUnforgeableRpm`),
with a slack above the honest parties' worst-case calls. -/
theorem stronglyUnforgeableRpm_of (P : Params) (hshake : @shakeOutputBits P = 8 * 126)
    (h : SecurityBits P 143) (slack : ℕ)
    (hslack : letI := P; keygenCost + signatureLimit * signCost + verifierCost + 1 ≤ slack)
    (hcap : slack ≤ 2 ^ 143) : StronglyUnforgeableRpm P slack 143 :=
  letI := P
  ⟨hshake, Rpm.stronglyUnforgeable_mono_slack
    (Rpm.stronglyUnforgeable_of_bits hshake (k := 143) h le_rfl (by norm_num) (by omega)) hslack⟩

end leanSphincs
