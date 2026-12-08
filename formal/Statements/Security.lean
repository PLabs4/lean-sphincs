module

public import Proof.Rpm.Headline

@[expose] public section

/-!
# leanSphincs: the security theorems

The scheme (`Proof/Generic/Definitions.lean`): 18-byte hash values, a hypertree of three layers of heights
22, 6 and 6, WOTS+C with 36 chains of length 16 and target sum 340, FORS with 18 trees of height 9.
The standard users' key keeps `2^9` leaves of the top layer, the automated users' key all `2^22`.

The model (`Model/RandomPermutationModel.lean`): Keccak-f[1600] is a uniformly random permutation `π`
that every party queries, the adversary in both directions. Keccak-256 and SHAKE256 are sponges over
`π`, and the scheme runs over `π` (`Rpm.rpmScheme`).

The statement (`Model/SufCma.lean`): an adversary that itself makes at most `q` calls of `π` and
`π⁻¹` and at most `N` signing requests forges with probability at most `(q + slack) · 2^-143`. The
slack, `2^54` or `2^65`, covers the honest parties' worst case, which is not charged to `q`: key
generation, `N` signatures and the verification (`Statements/Costs.lean`).

Obligation: the scheme is stateless, so the application must stop a key after `N` signatures.

Not covered: several keys; quantum adversaries; messages of other than 288 bits; a signer other than
the deterministic one of the model (`Seeded.sign`); a seed that is not uniformly random; the link
between this model and an implementation.

Stated on the proofs' form of the scheme (`Proof/Generic/`). The restatement on `Scheme/Spec.lean`,
through the bridge of `Proof/Spec/`, is in progress.
-/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Model

/-- The standard users' key: `2^9` of the `2^22` leaves of the top layer, at most 715,800 signatures. -/
abbrev standardUsersKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)

/-- The automated users' key: every leaf of the top layer, at most 1,480,000,000 signatures. -/
abbrev automatedUsersKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1_480_000_000)

/-- The standard users' key has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹`
and at most 715,800 signing requests forges with probability at most `(q + 2^54) · 2^-143`. -/
theorem standardUsers :
    letI := standardUsersKey
    StronglyUnforgeable Rpm.rpmScheme signatureLimit (2 ^ 54) 143 :=
  stronglyUnforgeableRpm_of standardUsersKey standardUsers_rom _
    (by decide +kernel) (by norm_num)

/-- The automated users' key has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹` and at most
1,480,000,000 signing requests forges with probability at most `(q + 2^65) · 2^-143`. -/
theorem automatedUsers :
    letI := automatedUsersKey
    StronglyUnforgeable Rpm.rpmScheme signatureLimit (2 ^ 65) 143 :=
  stronglyUnforgeableRpm_of automatedUsersKey automatedUsers_rom _ (by decide +kernel) (by norm_num)

end leanSphincs
