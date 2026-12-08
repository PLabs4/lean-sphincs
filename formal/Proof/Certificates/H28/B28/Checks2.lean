module

public import Proof.Certificates.H28.B28.Data

@[expose] public section

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of its cover options, part 2. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b28_0_8_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_8 large_h28_b28_0_8_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_9_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_9 large_h28_b28_0_9_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_10_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_10 large_h28_b28_0_10_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_11_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_11 large_h28_b28_0_11_cB = true :=
    by decide +kernel

end leanSphincs.Security.H0
