module

public import Proof.Spec.Costs

@[expose] public section

/-!
# leanSphincs: the costs of the honest parties

Worst-case calls of the permutation `π` for the two profiles of `Scheme/Spec.lean`, with probability
one over the random permutation (`Model/Costs.lean`): key generation, one signature (every search to
its limit of `2^32` attempts; `Statements/SigningCost.lean` has the cost of a typical signature) and
one verification.
-/

namespace leanSphincs

open Model

/-- The standard profile: key generation, one signature and one verification make at most 282,639,
17,179,960,515 and 839 calls of `π`. -/
theorem costsStandardUsers :
    CostsAtMost (Spec.scheme .standard) 282_639 17_179_960_515 839 :=
  Spec.costsAtMost .standard

/-- The automated profile: key generation, one signature and one verification make at most
2,315,255,808, 17,179,960,515 and 839 calls of `π`. -/
theorem costsAutomatedUsers :
    CostsAtMost (Spec.scheme .automated) 2_315_255_808 17_179_960_515 839 :=
  Spec.costsAtMost .automated

end leanSphincs
