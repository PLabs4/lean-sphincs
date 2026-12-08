module

public import Proof.Rpm.Headline
public import Proof.Rom.Security

@[expose] public section

/-! The two keys in the proofs' form of the scheme (`Proof/Generic/Definitions.lean`) and their
security over the permutation, which `Proof/Spec/Main.lean` carries to `Scheme/Spec.lean`. -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Model

/-- The standard users' key: `2^10` of the `2^18` leaves of the top layer, at most 287,700 signatures. -/
abbrev standardUsersKey : Params := .hyper18 (H := 28) (lay := 3) (low := 5) (b := 10) (k := 16) (a := 10) (N := 287_700)

/-- The automated users' key: every leaf of the top layer, at most 29,040,000 signatures. -/
abbrev automatedUsersKey : Params := .hyper18 (H := 28) (lay := 3) (low := 5) (b := 18) (k := 16) (a := 10) (N := 29_040_000)

/-- The proofs' scheme with the standard users' key has 143 bits of security. The slack 829 is the
permutation calls of a verification; the proof needs 815. -/
theorem Rpm.standardUsers :
    letI := standardUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 829 143 :=
  letI := standardUsersKey
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of standardUsersKey standardUsers_rom (by decide +kernel)) (by norm_num)

/-- The proofs' scheme with the automated users' key has 143 bits of security, with the same slack. -/
theorem Rpm.automatedUsers :
    letI := automatedUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 829 143 :=
  letI := automatedUsersKey
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of automatedUsersKey automatedUsers_rom (by decide +kernel)) (by norm_num)

end leanSphincs
