module

public import Proof.Certificates.H28.B28.Checks0
public import Proof.Certificates.H28.B28.Checks1
public import Proof.Certificates.H28.B28.Checks2
public import Proof.Certificates.H28.B28.Checks3
public import Proof.Certificates.H28.B28.Data
public import Proof.Certificates.H28.B28.Levels0
public import Proof.Certificates.H28.B28.Levels1
public import Proof.Certificates.H28.B28.Levels2
public import Proof.Certificates.H28.B28.Levels3
public import Proof.Certificates.H28.B28.Small

@[expose] public section

/-! The certificate `h28_b28` (`Certificates/H28.lean`): its small route at graded rates from its chunks, and the checks of its covers. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h28_b28_ok : ForsPotential.checkSmallLD 144 36 28 28 10 32480000 584434708473034907228952228662232448237568 segs_h28_b28 small_h28_b28.cthr small_h28_b28.B
    (2 ^ 28 * near_h28_b28.En) cut_h28_b28 = true :=
  ForsPotential.checkSmallLD_of_chunks
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append check_h28_b28_0_ok
    check_h28_b28_1_ok)
    check_h28_b28_2_ok)
    check_h28_b28_3_ok)
    check_h28_b28_4_ok)
    check_h28_b28_5_ok)
    check_h28_b28_6_ok)
    check_h28_b28_7_ok)
    check_h28_b28_8_ok)
    check_h28_b28_9_ok)
    check_h28_b28_10_ok)
    check_h28_b28_11_ok)
    check_h28_b28_12_ok)
    check_h28_b28_13_ok)
    check_h28_b28_14_ok)
    check_h28_b28_15_ok)
    (by decide +kernel)

theorem cover_h28_b28_0_ok : checkCoverWD 144 28 28 16 10 1 32480000 584434708473034907228952228662232448237569 cover_h28_b28_0 = true :=
  checkCoverWD_of_pt [large_h28_b28_0_0_cB, large_h28_b28_0_1_cB, large_h28_b28_0_2_cB, large_h28_b28_0_3_cB, large_h28_b28_0_4_cB, large_h28_b28_0_5_cB, large_h28_b28_0_6_cB, large_h28_b28_0_7_cB, large_h28_b28_0_8_cB, large_h28_b28_0_9_cB, large_h28_b28_0_10_cB, large_h28_b28_0_11_cB, large_h28_b28_0_12_cB, large_h28_b28_0_13_cB]
    (.cons large_h28_b28_0_0_ok <| .cons large_h28_b28_0_1_ok <| .cons large_h28_b28_0_2_ok <| .cons large_h28_b28_0_3_ok <| .cons large_h28_b28_0_4_ok <| .cons large_h28_b28_0_5_ok <| .cons large_h28_b28_0_6_ok <| .cons large_h28_b28_0_7_ok <| .cons large_h28_b28_0_8_ok <| .cons large_h28_b28_0_9_ok <| .cons large_h28_b28_0_10_ok <| .cons large_h28_b28_0_11_ok <| .cons large_h28_b28_0_12_ok <| .cons large_h28_b28_0_13_ok <| .nil)
    tabc_h28_b28_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^143`. -/
theorem covers_h28_b28_ok : ForsPotential.checkCoversHD 144 28 28 16 10 1 32480000 584434708473034907228952228662232448237569 [cover_h28_b28_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_h28_b28_0_ok, by decide +kernel⟩

end leanSphincs.Security.H0
