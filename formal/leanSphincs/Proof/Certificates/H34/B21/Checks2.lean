module

public import leanSphincs.Proof.Certificates.H34.B21.Data

@[expose] public section

/-! The certificate `h34_b21` (`Certificates/H34.lean`): the checks of its cover options, part 2. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h34_b21_0_8_ok : checkOptBD 144 34 21 18 9 tabc_h34_b21_0 large_h34_b21_0_8 large_h34_b21_0_8_cB = true :=
    by decide +kernel

theorem large_h34_b21_1_0_ok : checkOptBD 144 34 21 18 9 tabc_h34_b21_1 large_h34_b21_1_0 large_h34_b21_1_0_cB = true :=
    by decide +kernel

theorem large_h34_b21_1_1_ok : checkOptBD 144 34 21 18 9 tabc_h34_b21_1 large_h34_b21_1_1 large_h34_b21_1_1_cB = true :=
    by decide +kernel

theorem largeh_h34_b21_0_0_ok : checkOptBD 144 34 21 18 9 tabch_h34_b21_0 largeh_h34_b21_0_0 largeh_h34_b21_0_0_cB = true :=
    by decide +kernel

end leanSphincs.Security.H0
