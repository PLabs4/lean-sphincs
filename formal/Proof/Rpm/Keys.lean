module

public import Proof.Rpm.Headline
public import Proof.Rom.Security

@[expose] public section

/-! The two keys in the proofs' form of the scheme (`Proof/Generic/Definitions.lean`) and their
security over the permutation, which `Proof/Spec/Main.lean` carries to `Scheme/Spec.lean`. -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Model

/-- The standard users' key: `2^9` of the `2^22` leaves of the top layer, at most 715,800 signatures. -/
abbrev standardUsersKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)

/-- The automated users' key: every leaf of the top layer, at most 1,480,000,000 signatures. -/
abbrev automatedUsersKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1_480_000_000)

/-- The proofs' scheme with the standard users' key has 143 bits of security. The slack 839 is the
permutation calls of a verification; the proof needs 825. -/
theorem Rpm.standardUsers :
    letI := standardUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 839 143 :=
  letI := standardUsersKey
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of standardUsersKey standardUsers_rom (by decide +kernel)) (by norm_num)

/-- The proofs' scheme with the automated users' key has 143 bits of security, with the same slack. -/
theorem Rpm.automatedUsers :
    letI := automatedUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 839 143 :=
  letI := automatedUsersKey
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of automatedUsersKey automatedUsers_rom (by decide +kernel)) (by norm_num)

end leanSphincs
