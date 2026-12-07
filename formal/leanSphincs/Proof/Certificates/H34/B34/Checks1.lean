module

public import leanSphincs.Proof.Certificates.H34.B34.Data

@[expose] public section

/-! The certificate `h34_b34` (`Certificates/H34.lean`): the checks of its cover options, part 1. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h34_b34_0_4_ok : checkOptBD 144 34 34 18 9 tabc_h34_b34_0 large_h34_b34_0_4 large_h34_b34_0_4_cB = true :=
    by decide +kernel

theorem large_h34_b34_0_5_ok : checkOptBD 144 34 34 18 9 tabc_h34_b34_0 large_h34_b34_0_5 large_h34_b34_0_5_cB = true :=
    by decide +kernel

theorem large_h34_b34_0_6_ok : checkOptBD 144 34 34 18 9 tabc_h34_b34_0 large_h34_b34_0_6 large_h34_b34_0_6_cB = true :=
    by decide +kernel

theorem large_h34_b34_0_7_ok : checkOptBD 144 34 34 18 9 tabc_h34_b34_0 large_h34_b34_0_7 large_h34_b34_0_7_cB = true :=
    by decide +kernel

end leanSphincs.Security.H0
