module

public import Proof.Rpm.Correctness

@[expose] public section

/-!
# leanSphincs: correctness

For every seed and every message, a signature that the signer returns verifies under the public key
of that seed, with probability one over the random permutation. The signer returns no signature when
one of its searches reaches its limit of `2^32` attempts; that event is not bounded here.

Stated on the proofs' form of the scheme (`Proof/Generic/`). The restatement on `Scheme/Spec.lean`,
through the bridge of `Proof/Spec/`, is in progress.
-/

namespace leanSphincs

open Model

/-- Correctness: a signature that the signer returns verifies. -/
theorem correctness [Params] :
    Correct Rpm.rpmScheme
      (fun message response ↦ response.map fun signature ↦ (⟨message, signature⟩ : SignedMessage)) :=
  Rpm.rpmScheme_correct

end leanSphincs
