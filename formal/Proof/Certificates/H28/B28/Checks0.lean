module

public import Proof.Certificates.H28.B28.Data

@[expose] public section

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of its cover options, part 0. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b28_0_0_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_0 large_h28_b28_0_0_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_1_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_1 large_h28_b28_0_1_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_2_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_2 large_h28_b28_0_2_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_3_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_3 large_h28_b28_0_3_cB = true :=
    by decide +kernel

end leanSphincs.Security.H0
