module

public import Proof.Rpm.Keys
public import Proof.Spec.Main

@[expose] public section

/-!
# leanSphincs: the security theorems

The scheme (`Scheme/Spec.lean`): 18-byte hash values, a hypertree of three layers of heights 22, 6
and 6, WOTS+C with 36 chains of length 16 and target sum 340, FORS with 18 trees of height 9. The
standard profile keeps `2^9` leaves of the top layer, the automated profile all `2^22`.

The model (`Model/RandomPermutationModel.lean`): Keccak-f[1600] is a uniformly random permutation `π`
that every party queries, the adversary in both directions. Keccak-256 and SHAKE256 are sponges over
`π`, and the scheme runs over `π`.

The statement (`Model/SufCma.lean`): an adversary that itself makes at most `q` calls of `π` and
`π⁻¹` and at most `N` signing requests forges with probability at most `(q + slack) · 2^-143`. The
slack, `2^54` or `2^65`, covers the honest parties' worst case, which is not charged to `q`: key
generation, `N` signatures and the verification (`Statements/Costs.lean`).

Obligation: the scheme is stateless, so the application must stop a key after `N` signatures.

Not covered: several keys; quantum adversaries; messages of other than 36 bytes; a signer other than
the deterministic one of `Scheme/Spec.lean`; a seed that is not uniformly random; the link between
this model and an implementation.
-/

namespace leanSphincs

open Model

/-- The standard profile has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹`
and at most 715,800 signing requests forges with probability at most `(q + 2^54) · 2^-143`. -/
theorem standardUsers : StronglyUnforgeable (Spec.scheme .standard) 715_800 (2 ^ 54) 143 :=
  Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers

/-- The automated profile has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹`
and at most 1,480,000,000 signing requests forges with probability at most `(q + 2^65) · 2^-143`. -/
theorem automatedUsers : StronglyUnforgeable (Spec.scheme .automated) 1_480_000_000 (2 ^ 65) 143 :=
  Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers

end leanSphincs
