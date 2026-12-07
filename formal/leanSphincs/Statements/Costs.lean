module

public import leanSphincs.Statements.Security

@[expose] public section

/-!
# leanSphincs: the costs of the honest parties

Worst-case calls of the permutation `π` (Keccak-f[1600]) for the two keys of
`Statements/Security.lean`: key generation, one signature and one verification (`Proof/Rpm/Cost.lean`).
They bound the slack of the `_rpmAdv` theorems, which count only the adversary's own calls.
-/

namespace leanSphincs

open Rpm.Cost in
/-- Worst-case calls of `π` for the hardware wallet's key: key generation, one signature, one verification. -/
theorem costsHardwareWallet :
    letI := hardwareWalletKey
    keygenCost = 283_163 ∧ signCost = 17_180_335_052 ∧ verifierCost = 1_891 := by
  decide +kernel

open Rpm.Cost in
/-- Worst-case calls of `π` for the bots' key: key generation, one signature, one verification. -/
theorem costsBots :
    letI := botsKey
    keygenCost = 2_319_450_113 ∧ signCost = 19_499_502_028 ∧ verifierCost = 1_891 := by
  decide +kernel

end leanSphincs
