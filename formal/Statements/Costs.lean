module

public import Statements.Security

@[expose] public section

/-!
# leanSphincs: the costs of the honest parties

Worst-case calls of the permutation `π` for the two keys: key generation, one signature and one
verification. They bound the slack of the security theorems, which count only the adversary's calls.

Stated on the proofs' form of the scheme (`Proof/Generic/`). The restatement on `Scheme/Spec.lean`,
through the bridge of `Proof/Spec/`, is in progress.
-/

namespace leanSphincs

open Rpm.Cost in
/-- Worst-case calls of `π` for the standard users' key: key generation, one signature, one verification. -/
theorem costsStandardUsers :
    letI := standardUsersKey
    keygenCost = 282_639 ∧ signCost = 17_180_051_408 ∧ verifierCost = 1_891 := by
  decide +kernel

open Rpm.Cost in
/-- Worst-case calls of `π` for the automated users' key: key generation, one signature, one verification. -/
theorem costsAutomatedUsers :
    letI := automatedUsersKey
    keygenCost = 2_315_255_808 ∧ signCost = 17_180_051_408 ∧ verifierCost = 1_891 := by
  decide +kernel

end leanSphincs
