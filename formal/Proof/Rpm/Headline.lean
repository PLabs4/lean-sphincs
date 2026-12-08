module

public import Proof.Rpm.Security
public import Proof.Rom.Security

@[expose] public section

/-! The claims in the random-permutation model. `stronglyUnforgeableRpm_of` gives the form at the adversary's
own count, with bounds on every path (`StronglyUnforgeableOnPaths`) and the honest parties' worst case as slack;
the headline theorems of `Statements/Security.lean` have the smaller slack of `Proof/ShortSearches/Rpm.lean`
(`Proof/Rpm/Keys.lean`). `SecurityBitsRpm` is the form at the total count of the game. -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

/-- `bits` bits at the total count of the game: an adversary that makes at most `signatureLimit` signing
requests and whose game makes at most `Q ≥ 1` calls of `π` and `π⁻¹`, the honest parties' included, forges
with probability at most `Q / 2^bits + Q² / 2^509`. -/
def SecurityBitsRpm (P : Params) (bits : ℕ) : Prop :=
  letI := P
  ∀ Q : ℕ, 1 ≤ Q →
    ∀ adversary : PublicKey →
        OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature),
      (∀ pk, QueryCostAtMost (adversary pk) signingRequestCost signatureLimit) →
      QueryCostAtMost (plainForgeryGame Rpm.rpmScheme adversary) permutationCallCost Q →
        Pr{let b ← runWithRandomPermutation (plainForgeryGame Rpm.rpmScheme adversary)}[
          b = true] ≤
          (Q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509

/-- `StronglyUnforgeableOnPaths` for the scheme over the permutation: an adversary that makes at most `q`
calls of `π` and `π⁻¹` and `signatureLimit` signing requests forges with probability at most
`(q + slack) · 2^-bits`. -/
def StronglyUnforgeableRpm (P : Params) (slack bits : ℕ) : Prop :=
  letI := P
  StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit slack bits

theorem securityBitsRpm_of (P : Params) {bits : ℕ} (h : SecurityBits P bits) :
    SecurityBitsRpm P bits :=
  fun Q hQ adversary hn hadv ↦ @Rpm.rpm_of_bits P bits h Q hQ adversary hn hadv

theorem standardUsers_rpmTotal :
    SecurityBitsRpm (.hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)) 143 :=
  securityBitsRpm_of _ standardUsers_rom

theorem automatedUsers_rpmTotal :
    SecurityBitsRpm (.hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1_480_000_000)) 143 :=
  securityBitsRpm_of _ automatedUsers_rom

open Rpm.Cost in
/-- `SecurityBits` at 143 bits gives the form at the adversary's own count (`StronglyUnforgeableRpm`),
with a slack above the honest parties' worst-case calls. -/
theorem stronglyUnforgeableRpm_of (P : Params) (h : SecurityBits P 143) (slack : ℕ)
    (hslack : letI := P; keygenCost + signatureLimit * signCost + verifierCost + 1 ≤ slack)
    (hcap : slack ≤ 2 ^ 143) : StronglyUnforgeableRpm P slack 143 :=
  letI := P
  Rpm.stronglyUnforgeable_mono_slack
    (Rpm.stronglyUnforgeable_of_bits (k := 143) h le_rfl (by norm_num) (by omega)) hslack

end leanSphincs
