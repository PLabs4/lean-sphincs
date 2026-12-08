module

public import Proof.Generic.Definitions
public import Proof.Scheme.Basic
public import Proof.Checkers.Levels

@[expose] public section

/-! The slack exponent `slackOf D = min (D + 72) 254` of a digest of `D` bits (216 at 144 bits). The closing
inequalities pay the failing encoding searches, the cap terms of the scan signer and the guesses of the seed
and of `SK.prf` with `2^-(slackOf D)` per unit. -/

namespace leanSphincs.Security.ForsPotential

variable [Params]

theorem slackOf_digestBits : digestBits + 62 ≤ H0.slackOf digestBits ∧ H0.slackOf digestBits ≤ 254 := by
  unfold H0.slackOf
  rw [digestBits_eq]
  decide

theorem slackOf_eq : digestBits = 144 ∧ H0.slackOf digestBits = 216 :=
  ⟨digestBits_eq, by rw [digestBits_eq]; decide⟩

end leanSphincs.Security.ForsPotential
