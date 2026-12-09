module

public import Proof.Spec.Costs

@[expose] public section

/-!
# leanSphincs: the worst-case costs for honest parties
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
