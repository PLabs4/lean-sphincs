module

public import Proof.Certificates.H28.B28.Data

@[expose] public section

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of its cover options, part 3. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b28_0_12_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_12 large_h28_b28_0_12_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_13_ok : checkOptBD 144 28 28 16 10 tabc_h28_b28_0 large_h28_b28_0_13 large_h28_b28_0_13_cB = true :=
    by decide +kernel

end leanSphincs.Security.H0
