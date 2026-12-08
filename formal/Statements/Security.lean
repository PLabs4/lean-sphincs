module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Transfer.CountingModes

@[expose] public section

/-!
# leanSphincs: the security theorems

The scheme (`Scheme/Spec.lean`): 18-byte hash values, a hypertree of three layers of heights 22, 6
and 6, WOTS+C with 36 chains of length 16 and target sum 340, FORS with 18 trees of height 9. The
standard profile keeps `2^9` leaves of the top layer, the automated profile all `2^22`.

The model (`Model/RandomPermutationModel.lean`): Keccak-f[1600] is a uniformly random permutation `π`
that every party queries, the adversary in both directions. Keccak-256 and SHAKE256 are sponges over
`π`, and the scheme runs over `π`.

The statement (`Model/SufCma.lean`): the game counts the work of a run by kind, and a counting mode
says which kinds are charged to the adversary. The theorems are in the mode `{direct}`: an adversary
that makes at most `N` signing requests and itself at most `q ≥ 1` calls of `π` and `π⁻¹`, each with
probability one, forges with probability at most `(q + slack) · 2^-143`. The slack, `2^54` or `2^65`,
covers the honest parties' worst case, which this mode does not charge to `q`: key generation, `N`
signatures and the verification (`Statements/Costs.lean`). The same bound holds in every mode that
charges more kinds (`StronglyUnforgeable.mono_mode`).

Obligation: the scheme is stateless, so the application must stop a key after `N` signatures.

Not covered: several keys; quantum adversaries; messages of other than 36 bytes; a signer other than
the deterministic one of `Scheme/Spec.lean`; a seed that is not uniformly random; the link between
this model and an implementation.
-/

namespace leanSphincs

open Model

/-- The standard profile has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹`
and at most 715,800 signing requests forges with probability at most `(q + 2^54) · 2^-143`. -/
theorem standardUsers :
    StronglyUnforgeable (Spec.scheme .standard) 715_800 {.direct} (2 ^ 54) 143 :=
  have onPaths : StronglyUnforgeableOnPaths (Spec.scheme .standard) 715_800 (2 ^ 54) 143 :=
    Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers
  stronglyUnforgeable_of_onPaths onPaths _ (by simp)

/-- The automated profile has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹`
and at most 1,480,000,000 signing requests forges with probability at most `(q + 2^65) · 2^-143`. -/
theorem automatedUsers :
    StronglyUnforgeable (Spec.scheme .automated) 1_480_000_000 {.direct} (2 ^ 65) 143 :=
  have onPaths : StronglyUnforgeableOnPaths (Spec.scheme .automated) 1_480_000_000 (2 ^ 65) 143 :=
    Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers
  stronglyUnforgeable_of_onPaths onPaths _ (by simp)

end leanSphincs
