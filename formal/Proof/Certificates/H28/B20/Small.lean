module

public import Proof.Certificates.H28.B20.Data

@[expose] public section

/-! The certificate `h28_b20` (`Certificates/H28.lean`): the checks of its Poisson tables and of the option and the near certificate of its small route. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h28_b20_ok : checkPT tab_h28_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h28_b20_ok : checkRateD 144 28 20 307800 586813163681143397622914664855950682226688 tab_h28_b20 = true := by decide +kernel

theorem small_h28_b20_ok : checkOptD 144 28 20 16 10 tab_h28_b20 small_h28_b20 = true :=
    by decide +kernel

theorem near_h28_b20_ok : checkOptN 28 16 10 tab_h28_b20 near_h28_b20 = true :=
    checkOptN_buildD (by decide +kernel)

theorem tabc_h28_b20_0_ok : checkPT tabc_h28_b20_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h28_b20_1_ok : checkPT tabc_h28_b20_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h28_b20_0_ok : checkPT tabch_h28_b20_0 = true := checkPT_poisOf (by decide +kernel)

end leanSphincs.Security.H0
