module

public import Proof.Certificates.H28.B20.Data

@[expose] public section

/-! The certificate `h28_b20` (`Certificates/H28.lean`): the checks of the chunks of its small route at graded rates, part 1. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h28_b20_4_ok : ForsPotential.checkChunkLD 144 36 28 20 10 307800 small_h28_b20.B (2 ^ 20 * near_h28_b20.En) cut_h28_b20
    lvl_h28_b20_4 segs_h28_b20_4 lvl_h28_b20_5 lvlsum_h28_b20_4 = true := by decide +kernel

theorem check_h28_b20_5_ok : ForsPotential.checkChunkLD 144 36 28 20 10 307800 small_h28_b20.B (2 ^ 20 * near_h28_b20.En) cut_h28_b20
    lvl_h28_b20_5 segs_h28_b20_5 lvl_h28_b20_6 lvlsum_h28_b20_5 = true := by decide +kernel

theorem check_h28_b20_6_ok : ForsPotential.checkChunkLD 144 36 28 20 10 307800 small_h28_b20.B (2 ^ 20 * near_h28_b20.En) cut_h28_b20
    lvl_h28_b20_6 segs_h28_b20_6 lvl_h28_b20_7 lvlsum_h28_b20_6 = true := by decide +kernel

theorem check_h28_b20_7_ok : ForsPotential.checkChunkLD 144 36 28 20 10 307800 small_h28_b20.B (2 ^ 20 * near_h28_b20.En) cut_h28_b20
    lvl_h28_b20_7 segs_h28_b20_7 lvl_h28_b20_8 lvlsum_h28_b20_7 = true := by decide +kernel

end leanSphincs.Security.H0
