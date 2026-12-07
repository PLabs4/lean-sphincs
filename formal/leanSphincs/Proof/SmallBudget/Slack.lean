module

public import leanSphincs.Scheme.Definitions
public import leanSphincs.Proof.Checkers.Levels

@[expose] public section

/-! **The slack exponent at a digest of `D` bits.** The closing inequalities of the routes pay the failing
encoding searches, the cap terms of the scan signer and the guesses of the seed and of `SK.prf` with a slack
`2^-(slackOf D)` per unit, `slackOf D = min (D + 72) 254` (`Checkers/Levels.lean`): 216 at 144 bits. The expected share of failing indices and the cap
term at the start are far below these, at most `2^-512` (`expectedFail_le_pow`, `LazyRun/PreparedRun.lean`;
`H0.lam_start_le_pow`, `CoverPotential/FairCoin.lean`). -/

namespace leanSphincs.Security.ForsPotential

variable [Params]

/-- The slack exponent at the digest size: `D + 62 ≤ slackOf D ≤ 254` (216 at 144 bits). -/
theorem slackOf_digestBits : digestBits + 62 ≤ H0.slackOf digestBits ∧ H0.slackOf digestBits ≤ 254 := by
  unfold H0.slackOf
  rw [digestBits_eq]
  decide

/-- The digest size and its slack exponent. -/
theorem slackOf_eq : digestBits = 144 ∧ H0.slackOf digestBits = 216 :=
  ⟨digestBits_eq, by rw [digestBits_eq]; decide⟩

end leanSphincs.Security.ForsPotential
