module

public import leanSphincs.Proof.Certificates.H34.B34.Data

@[expose] public section

/-! The certificate `h34_b34` (`Certificates/H34.lean`): the checks of its cover options, part 2. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h34_b34_0_8_ok : checkOptBD 144 34 34 18 9 tabc_h34_b34_0 large_h34_b34_0_8 large_h34_b34_0_8_cB = true :=
    by decide +kernel

theorem large_h34_b34_0_9_ok : checkOptBD 144 34 34 18 9 tabc_h34_b34_0 large_h34_b34_0_9 large_h34_b34_0_9_cB = true :=
    by decide +kernel

theorem large_h34_b34_0_10_ok : checkOptBD 144 34 34 18 9 tabc_h34_b34_0 large_h34_b34_0_10 large_h34_b34_0_10_cB = true :=
    by decide +kernel

theorem large_h34_b34_0_11_ok : checkOptBD 144 34 34 18 9 tabc_h34_b34_0 large_h34_b34_0_11 large_h34_b34_0_11_cB = true :=
    by decide +kernel

end leanSphincs.Security.H0
