module

public import leanSphincs.Proof.Certificates.H34.B34.Checks0
public import leanSphincs.Proof.Certificates.H34.B34.Checks1
public import leanSphincs.Proof.Certificates.H34.B34.Checks2
public import leanSphincs.Proof.Certificates.H34.B34.Data
public import leanSphincs.Proof.Certificates.H34.B34.Small

@[expose] public section

/-! The certificate `h34_b34` (`Certificates/H34.lean`): the checks of its covers. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h34_b34_0_ok : checkCoverWD 144 34 34 18 9 2298478592 1481000000 114200827903792103961904710224798231298049 cover_h34_b34_0 = true :=
  checkCoverWD_of_pt [large_h34_b34_0_0_cB, large_h34_b34_0_1_cB, large_h34_b34_0_2_cB, large_h34_b34_0_3_cB, large_h34_b34_0_4_cB, large_h34_b34_0_5_cB, large_h34_b34_0_6_cB, large_h34_b34_0_7_cB, large_h34_b34_0_8_cB, large_h34_b34_0_9_cB, large_h34_b34_0_10_cB, large_h34_b34_0_11_cB]
    (.cons large_h34_b34_0_0_ok <| .cons large_h34_b34_0_1_ok <| .cons large_h34_b34_0_2_ok <| .cons large_h34_b34_0_3_ok <| .cons large_h34_b34_0_4_ok <| .cons large_h34_b34_0_5_ok <| .cons large_h34_b34_0_6_ok <| .cons large_h34_b34_0_7_ok <| .cons large_h34_b34_0_8_ok <| .cons large_h34_b34_0_9_ok <| .cons large_h34_b34_0_10_ok <| .cons large_h34_b34_0_11_ok <| .nil)
    tabc_h34_b34_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^143`. -/
theorem covers_h34_b34_ok : ForsPotential.checkCoversHD 144 34 34 18 9 2298478592 1481000000 114200827903792103961904710224798231298049 [cover_h34_b34_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_h34_b34_0_ok, by decide +kernel⟩

end leanSphincs.Security.H0
