module

public import leanSphincs.Proof.Rpm.Correctness

@[expose] public section

/-!
# leanSphincs: correctness

For every parameter set, the scheme over the random permutation is correct
(`Model/Correctness.lean`): for every seed and every message, with key generation, the signer and
the verifier run against one lazily sampled random permutation, a signature that the signer returns
for the message verifies under the public key of the same seed, with probability one. The signer may
return no signature (`none`) when one of its searches reaches its limit of `2^32` attempts; nothing
is then claimed, and that event is not bounded here.
-/

namespace leanSphincs

open Model

/-- **Correctness**: a signature that the signer returns verifies. -/
theorem correctness [Params] :
    Correct Rpm.rpmScheme
      (fun message response ↦ response.map fun signature ↦ (⟨message, signature⟩ : Forgery)) :=
  Rpm.rpmScheme_correct

end leanSphincs
