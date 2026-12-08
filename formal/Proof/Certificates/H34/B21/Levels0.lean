module

public import Proof.Certificates.H34.B21.Data

@[expose] public section

/-! The certificate `h34_b21` (`Certificates/H34.lean`): the checks of the chunks of its small route at graded rates, part 0. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h34_b21_0_ok : ForsPotential.checkChunkLD 144 36 34 21 9 715800 small_h34_b21.B (2 ^ 21 * near_h34_b21.En) cut_h34_b21
    lvl_h34_b21_0 segs_h34_b21_0 lvl_h34_b21_1 lvlsum_h34_b21_0 = true := by decide +kernel

theorem check_h34_b21_1_ok : ForsPotential.checkChunkLD 144 36 34 21 9 715800 small_h34_b21.B (2 ^ 21 * near_h34_b21.En) cut_h34_b21
    lvl_h34_b21_1 segs_h34_b21_1 lvl_h34_b21_2 lvlsum_h34_b21_1 = true := by decide +kernel

theorem check_h34_b21_2_ok : ForsPotential.checkChunkLD 144 36 34 21 9 715800 small_h34_b21.B (2 ^ 21 * near_h34_b21.En) cut_h34_b21
    lvl_h34_b21_2 segs_h34_b21_2 lvl_h34_b21_3 lvlsum_h34_b21_2 = true := by decide +kernel

theorem check_h34_b21_3_ok : ForsPotential.checkChunkLD 144 36 34 21 9 715800 small_h34_b21.B (2 ^ 21 * near_h34_b21.En) cut_h34_b21
    lvl_h34_b21_3 segs_h34_b21_3 lvl_h34_b21_4 lvlsum_h34_b21_3 = true := by decide +kernel

end leanSphincs.Security.H0
