module

public import Proof.Certificates.H28.B20.Data

@[expose] public section

/-! The certificate `h28_b20` (`Certificates/H28.lean`): the checks of its cover options, part 2. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b20_0_8_ok : checkOptBD 144 28 20 16 10 tabc_h28_b20_0 large_h28_b20_0_8 large_h28_b20_0_8_cB = true :=
    by decide +kernel

theorem large_h28_b20_1_0_ok : checkOptBD 144 28 20 16 10 tabc_h28_b20_1 large_h28_b20_1_0 large_h28_b20_1_0_cB = true :=
    by decide +kernel

theorem large_h28_b20_1_1_ok : checkOptBD 144 28 20 16 10 tabc_h28_b20_1 large_h28_b20_1_1 large_h28_b20_1_1_cB = true :=
    by decide +kernel

theorem largeh_h28_b20_0_0_ok : checkOptBD 144 28 20 16 10 tabch_h28_b20_0 largeh_h28_b20_0_0 largeh_h28_b20_0_0_cB = true :=
    by decide +kernel

end leanSphincs.Security.H0
