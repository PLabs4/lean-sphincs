module

public import leanSphincs.Proof.Certificates.H34.B34.Data

@[expose] public section

/-! The certificate `h34_b34` (`Certificates/H34.lean`): the checks of its Poisson tables and of its small route. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h34_b34_ok : checkPT tab_h34_b34 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h34_b34_ok : checkRateD 144 34 34 1481000000 114200827903792103961904710224798231298048 tab_h34_b34 = true := by decide +kernel

theorem small_h34_b34_ok : checkOptD 144 34 34 18 9 tab_h34_b34 small_h34_b34 = true :=
    by decide +kernel

theorem near_h34_b34_ok : checkOptN 34 18 9 tab_h34_b34 near_h34_b34 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_h34_b34_ok : ForsPotential.checkSmallLD 144 36 34 34 9 1481000000 114200827903792103961904710224798231298048 segs_h34_b34 small_h34_b34.cthr small_h34_b34.B
    (2 ^ 34 * near_h34_b34.En) cut_h34_b34 = true := by decide +kernel

theorem tabc_h34_b34_0_ok : checkPT tabc_h34_b34_0 = true := checkPT_poisOf (by decide +kernel)

end leanSphincs.Security.H0
