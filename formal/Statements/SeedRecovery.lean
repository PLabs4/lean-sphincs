module

public import Proof.Spec.SeedRecovery

@[expose] public section

/-!
# leanSPHINCS: seed-recovery resistance under chosen-message attacks

The model (`Model/RandomPermutationModel.lean`, `Model/SeedRecovery.lean`): key generation runs
from a uniform 32-byte seed; the adversary receives `pk` and may query coins, `π`, `π⁻¹`, and the
deterministic signing oracle of `Scheme/Spec.lean`, with no separate cap on signing requests, before
outputting a candidate 32-byte seed `seed'`. It wins if re-deriving a public key from `seed'` yields
`pk`.

In the counting mode `{.direct, .signer, .verifier}` (charging the adversary's own calls of `π` and
`π⁻¹`, the signer's calls of `π`, and the re-derivation calls of `π`, while key generation is not
charged), every adversary whose charged work is at most `q ≥ 1` with probability one recovers a
seed re-deriving `pk` with probability at most `q · 2^-236`. The same bound holds in every larger
mode (`SeedRecoveryResistant.mono_mode`).
-/

namespace leanSphincs

open Model

/-- The standard profile has 236 bits of seed-recovery resistance under chosen-message attacks in
the mode `{.direct, .signer, .verifier}`, with no separate signing limit. -/
theorem seedRecoveryStandardUsers :
    SeedRecoveryResistant (Spec.scheme .standard) {.direct, .signer, .verifier} 236 :=
  Spec.seedRecoveryResistant .standard

/-- The automated profile has 236 bits of seed-recovery resistance under chosen-message attacks in
the mode `{.direct, .signer, .verifier}`, with no separate signing limit. -/
theorem seedRecoveryAutomatedUsers :
    SeedRecoveryResistant (Spec.scheme .automated) {.direct, .signer, .verifier} 236 :=
  Spec.seedRecoveryResistant .automated

end leanSphincs

end
