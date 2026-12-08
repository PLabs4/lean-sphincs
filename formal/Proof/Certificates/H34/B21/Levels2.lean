module

public import Proof.Certificates.H34.B21.Data

@[expose] public section

/-! The certificate `h34_b21` (`Certificates/H34.lean`): the checks of the chunks of its small route at graded rates, part 2. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h34_b21_8_ok : ForsPotential.checkChunkLD 144 36 34 21 9 715800 small_h34_b21.B (2 ^ 21 * near_h34_b21.En) cut_h34_b21
    lvl_h34_b21_8 segs_h34_b21_8 lvl_h34_b21_9 lvlsum_h34_b21_8 = true := by decide +kernel

theorem check_h34_b21_9_ok : ForsPotential.checkChunkLD 144 36 34 21 9 715800 small_h34_b21.B (2 ^ 21 * near_h34_b21.En) cut_h34_b21
    lvl_h34_b21_9 segs_h34_b21_9 lvl_h34_b21_10 lvlsum_h34_b21_9 = true := by decide +kernel

theorem check_h34_b21_10_ok : ForsPotential.checkChunkLD 144 36 34 21 9 715800 small_h34_b21.B (2 ^ 21 * near_h34_b21.En) cut_h34_b21
    lvl_h34_b21_10 segs_h34_b21_10 lvl_h34_b21_11 lvlsum_h34_b21_10 = true := by decide +kernel

theorem check_h34_b21_11_ok : ForsPotential.checkChunkLD 144 36 34 21 9 715800 small_h34_b21.B (2 ^ 21 * near_h34_b21.En) cut_h34_b21
    lvl_h34_b21_11 segs_h34_b21_11 lvl_h34_b21_12 lvlsum_h34_b21_11 = true := by decide +kernel

end leanSphincs.Security.H0
