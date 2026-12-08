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

/-- The standard profile: key generation, one signature and one verification make at most 565,258,
17,179,940,477 and 829 calls of `π`. -/
theorem costsStandardUsers :
    CostsAtMost (Spec.scheme .standard) 565_258 17_179_940_477 829 :=
  Spec.costsAtMost .standard

/-- The automated profile: key generation, one signature and one verification make at most
144,703,488, 17,179,940,477 and 829 calls of `π`. -/
theorem costsAutomatedUsers :
    CostsAtMost (Spec.scheme .automated) 144_703_488 17_179_940_477 829 :=
  Spec.costsAtMost .automated

end leanSphincs
