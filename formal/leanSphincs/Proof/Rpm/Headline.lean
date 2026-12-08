module

public import leanSphincs.Proof.Rpm.Security
public import leanSphincs.Proof.Rom.Security

@[expose] public section

/-!
# From the random-oracle claims to the claims in the random-permutation model

`stronglyUnforgeableRpm_of` gives the headline theorems of `Statements/Security.lean`: the notion of
`Model/SufCma.lean` (`StronglyUnforgeable`, at the adversary's own count) for the scheme over the
permutation. `SecurityBitsRpm` is the form at the total count of the game, which the proof goes
through; the two keys have it too (`standardUsers_rpmTotal`, `automatedUsers_rpmTotal`).
-/

namespace leanSphincs

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

/-- `bits` bits in the random-permutation model at the total count of the game, a form the proof
goes through (the headline notion is `StronglyUnforgeable`, `Model/SufCma.lean`).
Every adversary whose game (its own calls and the
honest parties') makes at most `Q ≥ 1` calls of `π` and `π⁻¹` on every path forges with probability
at most `Q / 2^bits + Q² / 2^509`. -/
def SecurityBitsRpm (P : Params) (bits : ℕ) : Prop :=
  letI := P
  ∀ Q : ℕ, 1 ≤ Q →
    ∀ adversary : PublicKey →
        OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Forgery,
      QueryCostAtMost (forgeryGame Rpm.rpmScheme adversary) permutationCallCost Q →
        Pr{let b ← runWithRandomPermutation (forgeryGame Rpm.rpmScheme adversary)}[
          b = true] ≤
          (Q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509

/-- The headline notion (`StronglyUnforgeable`, `Model/SufCma.lean`) for the scheme over the
permutation with the parameters `P`, up to its signature limit: an adversary that itself makes at most `q` calls of `π` and
`π⁻¹` and at most `N` signing requests forges with probability at most `(q + slack) · 2^-bits`. -/
def StronglyUnforgeableRpm (P : Params) (slack bits : ℕ) : Prop :=
  letI := P
  StronglyUnforgeable Rpm.rpmScheme signatureLimit slack bits

/-- `SecurityBits` gives `SecurityBitsRpm`. -/
theorem securityBitsRpm_of (P : Params) {bits : ℕ} (h : SecurityBits P bits) :
    SecurityBitsRpm P bits :=
  fun Q hQ adversary hadv ↦ @Rpm.rpm_of_bits P bits h Q hQ adversary hadv

/-- The standard users' key at the total count of the game: `Q / 2^143 + Q² / 2^509`. -/
theorem standardUsers_rpmTotal :
    SecurityBitsRpm (.hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)) 143 :=
  securityBitsRpm_of _ standardUsers_rom

/-- The automated users' key at the total count of the game: `Q / 2^143 + Q² / 2^509`. -/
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
