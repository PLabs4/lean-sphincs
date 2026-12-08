module

public import Proof.Certificates.H28.B20.Data

@[expose] public section

/-! The certificate `h28_b20` (`Certificates/H28.lean`): the checks of its cover options, part 1. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b20_0_4_ok : checkOptBD 144 28 20 16 10 tabc_h28_b20_0 large_h28_b20_0_4 large_h28_b20_0_4_cB = true :=
    by decide +kernel

theorem large_h28_b20_0_5_ok : checkOptBD 144 28 20 16 10 tabc_h28_b20_0 large_h28_b20_0_5 large_h28_b20_0_5_cB = true :=
    by decide +kernel

theorem large_h28_b20_0_6_ok : checkOptBD 144 28 20 16 10 tabc_h28_b20_0 large_h28_b20_0_6 large_h28_b20_0_6_cB = true :=
    by decide +kernel

theorem large_h28_b20_0_7_ok : checkOptBD 144 28 20 16 10 tabc_h28_b20_0 large_h28_b20_0_7 large_h28_b20_0_7_cB = true :=
    by decide +kernel

end leanSphincs.Security.H0
