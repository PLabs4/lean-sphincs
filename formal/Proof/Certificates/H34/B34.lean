module

public import Proof.Certificates.H34.B34.Checks0
public import Proof.Certificates.H34.B34.Checks1
public import Proof.Certificates.H34.B34.Checks2
public import Proof.Certificates.H34.B34.Data
public import Proof.Certificates.H34.B34.Levels0
public import Proof.Certificates.H34.B34.Levels1
public import Proof.Certificates.H34.B34.Levels2
public import Proof.Certificates.H34.B34.Levels3
public import Proof.Certificates.H34.B34.Small

@[expose] public section

/-! The certificate `h34_b34` (`Certificates/H34.lean`): its small route at graded rates from its chunks, and the checks of its covers. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h34_b34_ok : ForsPotential.checkSmallLD 144 36 34 34 9 1480000000 114200827903792103961904710224798231298048 segs_h34_b34 small_h34_b34.cthr small_h34_b34.B
    (2 ^ 34 * near_h34_b34.En) cut_h34_b34 = true :=
  ForsPotential.checkSmallLD_of_chunks
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append check_h34_b34_0_ok
    check_h34_b34_1_ok)
    check_h34_b34_2_ok)
    check_h34_b34_3_ok)
    check_h34_b34_4_ok)
    check_h34_b34_5_ok)
    check_h34_b34_6_ok)
    check_h34_b34_7_ok)
    check_h34_b34_8_ok)
    check_h34_b34_9_ok)
    check_h34_b34_10_ok)
    check_h34_b34_11_ok)
    check_h34_b34_12_ok)
    check_h34_b34_13_ok)
    check_h34_b34_14_ok)
    check_h34_b34_15_ok)
    (by decide +kernel)

theorem cover_h34_b34_0_ok : checkCoverWD 144 34 34 18 9 2277507072 1480000000 114200827903792103961904710224798231298049 cover_h34_b34_0 = true :=
  checkCoverWD_of_pt [large_h34_b34_0_0_cB, large_h34_b34_0_1_cB, large_h34_b34_0_2_cB, large_h34_b34_0_3_cB, large_h34_b34_0_4_cB, large_h34_b34_0_5_cB, large_h34_b34_0_6_cB, large_h34_b34_0_7_cB, large_h34_b34_0_8_cB, large_h34_b34_0_9_cB, large_h34_b34_0_10_cB, large_h34_b34_0_11_cB]
    (.cons large_h34_b34_0_0_ok <| .cons large_h34_b34_0_1_ok <| .cons large_h34_b34_0_2_ok <| .cons large_h34_b34_0_3_ok <| .cons large_h34_b34_0_4_ok <| .cons large_h34_b34_0_5_ok <| .cons large_h34_b34_0_6_ok <| .cons large_h34_b34_0_7_ok <| .cons large_h34_b34_0_8_ok <| .cons large_h34_b34_0_9_ok <| .cons large_h34_b34_0_10_ok <| .cons large_h34_b34_0_11_ok <| .nil)
    tabc_h34_b34_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^143`. -/
theorem covers_h34_b34_ok : ForsPotential.checkCoversHD 144 34 34 18 9 2277507072 1480000000 114200827903792103961904710224798231298049 [cover_h34_b34_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_h34_b34_0_ok, by decide +kernel⟩

end leanSphincs.Security.H0
