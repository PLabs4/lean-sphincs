module

public import Proof.Certificates.H28.B20.Data

@[expose] public section

/-! The certificate `h28_b20` (`Certificates/H28.lean`): the checks of the chunks of its small route at graded rates, part 2. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h28_b20_8_ok : ForsPotential.checkChunkLD 144 36 28 20 10 307800 small_h28_b20.B (2 ^ 20 * near_h28_b20.En) cut_h28_b20
    lvl_h28_b20_8 segs_h28_b20_8 lvl_h28_b20_9 lvlsum_h28_b20_8 = true := by decide +kernel

theorem check_h28_b20_9_ok : ForsPotential.checkChunkLD 144 36 28 20 10 307800 small_h28_b20.B (2 ^ 20 * near_h28_b20.En) cut_h28_b20
    lvl_h28_b20_9 segs_h28_b20_9 lvl_h28_b20_10 lvlsum_h28_b20_9 = true := by decide +kernel

theorem check_h28_b20_10_ok : ForsPotential.checkChunkLD 144 36 28 20 10 307800 small_h28_b20.B (2 ^ 20 * near_h28_b20.En) cut_h28_b20
    lvl_h28_b20_10 segs_h28_b20_10 lvl_h28_b20_11 lvlsum_h28_b20_10 = true := by decide +kernel

theorem check_h28_b20_11_ok : ForsPotential.checkChunkLD 144 36 28 20 10 307800 small_h28_b20.B (2 ^ 20 * near_h28_b20.En) cut_h28_b20
    lvl_h28_b20_11 segs_h28_b20_11 lvl_h28_b20_12 lvlsum_h28_b20_11 = true := by decide +kernel

end leanSphincs.Security.H0
