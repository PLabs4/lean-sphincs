module

public import Proof.Certificates.H34.B34.Data

@[expose] public section

/-! The certificate `h34_b34` (`Certificates/H34.lean`): the checks of the chunks of its small route at graded rates, part 1. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h34_b34_4_ok : ForsPotential.checkChunkLD 144 36 34 34 9 1480000000 small_h34_b34.B (2 ^ 34 * near_h34_b34.En) cut_h34_b34
    lvl_h34_b34_4 segs_h34_b34_4 lvl_h34_b34_5 lvlsum_h34_b34_4 = true := by decide +kernel

theorem check_h34_b34_5_ok : ForsPotential.checkChunkLD 144 36 34 34 9 1480000000 small_h34_b34.B (2 ^ 34 * near_h34_b34.En) cut_h34_b34
    lvl_h34_b34_5 segs_h34_b34_5 lvl_h34_b34_6 lvlsum_h34_b34_5 = true := by decide +kernel

theorem check_h34_b34_6_ok : ForsPotential.checkChunkLD 144 36 34 34 9 1480000000 small_h34_b34.B (2 ^ 34 * near_h34_b34.En) cut_h34_b34
    lvl_h34_b34_6 segs_h34_b34_6 lvl_h34_b34_7 lvlsum_h34_b34_6 = true := by decide +kernel

theorem check_h34_b34_7_ok : ForsPotential.checkChunkLD 144 36 34 34 9 1480000000 small_h34_b34.B (2 ^ 34 * near_h34_b34.En) cut_h34_b34
    lvl_h34_b34_7 segs_h34_b34_7 lvl_h34_b34_8 lvlsum_h34_b34_7 = true := by decide +kernel

end leanSphincs.Security.H0
