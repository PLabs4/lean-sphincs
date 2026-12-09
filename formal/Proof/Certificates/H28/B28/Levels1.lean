module

public import Proof.Certificates.H28.B28.Data

@[expose] public section

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of the chunks of its small route at graded rates, part 1. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h28_b28_4_ok : ForsPotential.checkChunkLD 144 36 28 28 10 32480000 small_h28_b28.B (2 ^ 28 * near_h28_b28.En) cut_h28_b28
    lvl_h28_b28_4 segs_h28_b28_4 lvl_h28_b28_5 lvlsum_h28_b28_4 = true := by decide +kernel

theorem check_h28_b28_5_ok : ForsPotential.checkChunkLD 144 36 28 28 10 32480000 small_h28_b28.B (2 ^ 28 * near_h28_b28.En) cut_h28_b28
    lvl_h28_b28_5 segs_h28_b28_5 lvl_h28_b28_6 lvlsum_h28_b28_5 = true := by decide +kernel

theorem check_h28_b28_6_ok : ForsPotential.checkChunkLD 144 36 28 28 10 32480000 small_h28_b28.B (2 ^ 28 * near_h28_b28.En) cut_h28_b28
    lvl_h28_b28_6 segs_h28_b28_6 lvl_h28_b28_7 lvlsum_h28_b28_6 = true := by decide +kernel

theorem check_h28_b28_7_ok : ForsPotential.checkChunkLD 144 36 28 28 10 32480000 small_h28_b28.B (2 ^ 28 * near_h28_b28.En) cut_h28_b28
    lvl_h28_b28_7 segs_h28_b28_7 lvl_h28_b28_8 lvlsum_h28_b28_7 = true := by decide +kernel

end leanSphincs.Security.H0
