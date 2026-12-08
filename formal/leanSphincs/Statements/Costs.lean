module

public import leanSphincs.Statements.Security

@[expose] public section

/-!
# leanSphincs: the costs of the honest parties

Worst-case calls of the permutation `π` (Keccak-f[1600]) for the two keys of
`Statements/Security.lean`: key generation, one signature and one verification (`Proof/Rpm/Cost.lean`).
They bound the slack of the security theorems, which count only the adversary's own calls.
-/

namespace leanSphincs

open Rpm.Cost in
/-- Worst-case calls of `π` for the standard users' key: key generation, one signature, one verification. -/
theorem costsStandardUsers :
    letI := standardUsersKey
    keygenCost = 282_639 ∧ signCost = 17_180_334_033 ∧ verifierCost = 1_891 := by
  decide +kernel

open Rpm.Cost in
/-- Worst-case calls of `π` for the automated users' key: key generation, one signature, one verification. -/
theorem costsAutomatedUsers :
    letI := automatedUsersKey
    keygenCost = 2_315_255_808 ∧ signCost = 19_495_307_215 ∧ verifierCost = 1_891 := by
  decide +kernel

end leanSphincs
