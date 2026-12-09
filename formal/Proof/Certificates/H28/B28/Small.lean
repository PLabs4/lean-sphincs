module

public import Proof.Certificates.H28.B28.Data

@[expose] public section

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of its Poisson tables and of the option and the near certificate of its small route. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h28_b28_ok : checkPT tab_h28_b28 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h28_b28_ok : checkRateD 144 28 28 32480000 584434708473034907228952228662232448237568 tab_h28_b28 = true := by decide +kernel

theorem small_h28_b28_ok : checkOptD 144 28 28 16 10 tab_h28_b28 small_h28_b28 = true :=
    by decide +kernel

theorem near_h28_b28_ok : checkOptN 28 16 10 tab_h28_b28 near_h28_b28 = true :=
    checkOptN_buildD (by decide +kernel)

theorem tabc_h28_b28_0_ok : checkPT tabc_h28_b28_0 = true := checkPT_poisOf (by decide +kernel)

end leanSphincs.Security.H0
