module

public import leanSphincs.Proof.Certificates.H34.B21.Data

@[expose] public section

/-! The certificate `h34_b21` (`Certificates/H34.lean`): the checks of its Poisson tables and of its small route. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h34_b21_ok : checkPT tab_h34_b21 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h34_b21_ok : checkRateD 144 34 21 715800 477350732157781196274723236447182437482496 tab_h34_b21 = true := by decide +kernel

theorem small_h34_b21_ok : checkOptD 144 34 21 18 9 tab_h34_b21 small_h34_b21 = true :=
    by decide +kernel

theorem near_h34_b21_ok : checkOptN 34 18 9 tab_h34_b21 near_h34_b21 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_h34_b21_ok : ForsPotential.checkSmallLD 144 36 34 21 9 715800 477350732157781196274723236447182437482496 segs_h34_b21 small_h34_b21.cthr small_h34_b21.B
    (2 ^ 21 * near_h34_b21.En) cut_h34_b21 = true := by decide +kernel

theorem tabc_h34_b21_0_ok : checkPT tabc_h34_b21_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h34_b21_1_ok : checkPT tabc_h34_b21_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h34_b21_0_ok : checkPT tabch_h34_b21_0 = true := checkPT_poisOf (by decide +kernel)

end leanSphincs.Security.H0
