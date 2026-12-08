module

public import Proof.Spec.Main

@[expose] public section

/-!
# leanSphincs: correctness

For every 32-byte seed and every 36-byte message, a signature that the signer of `Scheme/Spec.lean`
returns verifies under the public key of that seed, with probability one over the random
permutation. The signer returns no signature when one of its searches reaches its limit of `2^32`
attempts (`Statements/SigningCost.lean` bounds that event).
-/

namespace leanSphincs

open Model

/-- Correctness: a signature that the signer returns verifies. -/
theorem correctness (profile : Spec.Profile) :
    Correct (Spec.scheme profile) (fun message response ↦
      response.map fun signature ↦ ⟨message.toList, signature⟩) :=
  Spec.correct profile

end leanSphincs
