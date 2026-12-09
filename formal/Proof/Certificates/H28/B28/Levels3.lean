module

public import Proof.Certificates.H28.B28.Data

@[expose] public section

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of the chunks of its small route at graded rates, part 3. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h28_b28_12_ok : ForsPotential.checkChunkLD 144 36 28 28 10 32480000 small_h28_b28.B (2 ^ 28 * near_h28_b28.En) cut_h28_b28
    lvl_h28_b28_12 segs_h28_b28_12 lvl_h28_b28_13 lvlsum_h28_b28_12 = true := by decide +kernel

theorem check_h28_b28_13_ok : ForsPotential.checkChunkLD 144 36 28 28 10 32480000 small_h28_b28.B (2 ^ 28 * near_h28_b28.En) cut_h28_b28
    lvl_h28_b28_13 segs_h28_b28_13 lvl_h28_b28_14 lvlsum_h28_b28_13 = true := by decide +kernel

theorem check_h28_b28_14_ok : ForsPotential.checkChunkLD 144 36 28 28 10 32480000 small_h28_b28.B (2 ^ 28 * near_h28_b28.En) cut_h28_b28
    lvl_h28_b28_14 segs_h28_b28_14 lvl_h28_b28_15 lvlsum_h28_b28_14 = true := by decide +kernel

theorem check_h28_b28_15_ok : ForsPotential.checkChunkLD 144 36 28 28 10 32480000 small_h28_b28.B (2 ^ 28 * near_h28_b28.En) cut_h28_b28
    lvl_h28_b28_15 segs_h28_b28_15 lvl_h28_b28_16 lvlsum_h28_b28_15 = true := by decide +kernel

end leanSphincs.Security.H0
