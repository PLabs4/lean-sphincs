module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Spec.VerifyAccept
public import Proof.Transfer.VerifierMode

@[expose] public section

/-!
# leanSphincs: the strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/SufCma.lean`): the game counts the work of a run by kind, and a counting mode
says which kinds are charged to the adversary. The theorems are in the mode `{direct, verifier}`: the
adversary's own calls of `π` and `π⁻¹` and the calls of `π` of the final verification are charged;
key generation and the signer are not.
-/

namespace leanSphincs

open Model

/-- The standard profile has 143 bits of security in the counting mode `{direct, verifier}`: an adversary that
makes at most 340,000 signing requests and whose calls of `π` and `π⁻¹`, with the calls of `π` of the
final verification, are at most `q` forges with probability at most `q · 2^-143`. -/
theorem unforgeabilityStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxSignings := 340_000) (mode := {.direct, .verifier}) (securityBits := 143) :=
  stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
    (Spec.verify_accept_calls .standard) le_rfl

/-- The automated profile has 143 bits of security in the counting mode `{direct, verifier}`: an adversary
that makes at most 32,610,000 signing requests and whose calls of `π` and `π⁻¹`, with the calls of
`π` of the final verification, are at most `q` forges with probability at most `q · 2^-143`. -/
theorem unforgeabilityAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxSignings := 32_610_000) (mode := {.direct, .verifier}) (securityBits := 143) :=
  stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
    (Spec.verify_accept_calls .automated) le_rfl

end leanSphincs
