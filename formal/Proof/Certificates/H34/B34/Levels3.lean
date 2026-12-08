module

public import Proof.Certificates.H34.B34.Data

@[expose] public section

/-! The certificate `h34_b34` (`Certificates/H34.lean`): the checks of the chunks of its small route at graded rates, part 3. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h34_b34_12_ok : ForsPotential.checkChunkLD 144 36 34 34 9 1480000000 small_h34_b34.B (2 ^ 34 * near_h34_b34.En) cut_h34_b34
    lvl_h34_b34_12 segs_h34_b34_12 lvl_h34_b34_13 lvlsum_h34_b34_12 = true := by decide +kernel

theorem check_h34_b34_13_ok : ForsPotential.checkChunkLD 144 36 34 34 9 1480000000 small_h34_b34.B (2 ^ 34 * near_h34_b34.En) cut_h34_b34
    lvl_h34_b34_13 segs_h34_b34_13 lvl_h34_b34_14 lvlsum_h34_b34_13 = true := by decide +kernel

theorem check_h34_b34_14_ok : ForsPotential.checkChunkLD 144 36 34 34 9 1480000000 small_h34_b34.B (2 ^ 34 * near_h34_b34.En) cut_h34_b34
    lvl_h34_b34_14 segs_h34_b34_14 lvl_h34_b34_15 lvlsum_h34_b34_14 = true := by decide +kernel

theorem check_h34_b34_15_ok : ForsPotential.checkChunkLD 144 36 34 34 9 1480000000 small_h34_b34.B (2 ^ 34 * near_h34_b34.En) cut_h34_b34
    lvl_h34_b34_15 segs_h34_b34_15 lvl_h34_b34_16 lvlsum_h34_b34_15 = true := by decide +kernel

end leanSphincs.Security.H0
