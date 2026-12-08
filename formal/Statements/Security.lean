module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Spec.VerifyAccept
public import Proof.Transfer.VerifierMode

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
says which kinds are charged to the adversary. The theorems are in the mode `{direct, verifier}`: the
adversary's own calls of `π` and `π⁻¹` and the calls of `π` of the final verification are charged;
key generation and the signer are not. An adversary that makes at most `N` signing requests and whose
charged work is at most `q ≥ 1`, each with probability one, forges with probability at most
`q · 2^-143`: there is no additive term. The same bound holds in every mode that charges more kinds
(`StronglyUnforgeable.mono_mode`).

Obligation: the scheme is stateless, so the application must stop a key after `N` signatures.

Not covered: several keys; quantum adversaries; messages of other than 36 bytes; a signer other than
the deterministic one of `Scheme/Spec.lean`; a seed that is not uniformly random; the link between
this model and an implementation.
-/

namespace leanSphincs

open Model

/-- The standard profile has 143 bits of security in the mode `{direct, verifier}`: an adversary that
makes at most 715,800 signing requests and whose calls of `π` and `π⁻¹`, with the calls of `π` of the
final verification, are at most `q` forges with probability at most `q · 2^-143`. Key generation and
the signer are not charged to `q`. -/
theorem standardUsers :
    StronglyUnforgeable (Spec.scheme .standard) 715_800 {.direct, .verifier} 0 143 :=
  stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
    (Spec.verify_accept_calls .standard) le_rfl

/-- The automated profile has 143 bits of security in the mode `{direct, verifier}`: an adversary
that makes at most 1,480,000,000 signing requests and whose calls of `π` and `π⁻¹`, with the calls of
`π` of the final verification, are at most `q` forges with probability at most `q · 2^-143`. Key
generation and the signer are not charged to `q`. -/
theorem automatedUsers :
    StronglyUnforgeable (Spec.scheme .automated) 1_480_000_000 {.direct, .verifier} 0 143 :=
  stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
    (Spec.verify_accept_calls .automated) le_rfl

end leanSphincs
