module

public import Proof.Certificates.H34.B21.Checks0
public import Proof.Certificates.H34.B21.Checks1
public import Proof.Certificates.H34.B21.Checks2
public import Proof.Certificates.H34.B21.Data
public import Proof.Certificates.H34.B21.Levels0
public import Proof.Certificates.H34.B21.Levels1
public import Proof.Certificates.H34.B21.Levels2
public import Proof.Certificates.H34.B21.Levels3
public import Proof.Certificates.H34.B21.Small

@[expose] public section

/-! The certificate `h34_b21` (`Certificates/H34.lean`): its small route at graded rates from its chunks, and the checks of its covers. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h34_b21_ok : ForsPotential.checkSmallLD 144 36 34 21 9 715800 477350732157781196274723236447182437482496 segs_h34_b21 small_h34_b21.cthr small_h34_b21.B
    (2 ^ 21 * near_h34_b21.En) cut_h34_b21 = true :=
  ForsPotential.checkSmallLD_of_chunks
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append check_h34_b21_0_ok
    check_h34_b21_1_ok)
    check_h34_b21_2_ok)
    check_h34_b21_3_ok)
    check_h34_b21_4_ok)
    check_h34_b21_5_ok)
    check_h34_b21_6_ok)
    check_h34_b21_7_ok)
    check_h34_b21_8_ok)
    check_h34_b21_9_ok)
    check_h34_b21_10_ok)
    check_h34_b21_11_ok)
    check_h34_b21_12_ok)
    check_h34_b21_13_ok)
    check_h34_b21_14_ok)
    check_h34_b21_15_ok)
    (by decide +kernel)

theorem cover_h34_b21_0_ok : checkCoverWD 144 34 21 18 9 278030 715800 477350732157781196274723236447182437482497 cover_h34_b21_0 = true :=
  checkCoverWD_of_pt [large_h34_b21_0_0_cB, large_h34_b21_0_1_cB, large_h34_b21_0_2_cB, large_h34_b21_0_3_cB, large_h34_b21_0_4_cB, large_h34_b21_0_5_cB, large_h34_b21_0_6_cB, large_h34_b21_0_7_cB, large_h34_b21_0_8_cB]
    (.cons large_h34_b21_0_0_ok <| .cons large_h34_b21_0_1_ok <| .cons large_h34_b21_0_2_ok <| .cons large_h34_b21_0_3_ok <| .cons large_h34_b21_0_4_ok <| .cons large_h34_b21_0_5_ok <| .cons large_h34_b21_0_6_ok <| .cons large_h34_b21_0_7_ok <| .cons large_h34_b21_0_8_ok <| .nil)
    tabc_h34_b21_0_ok
    (by decide +kernel)

theorem cover_h34_b21_1_ok : checkCoverWD 144 34 21 18 9 278030 715800 1393796574908163946345982392040522594123777 cover_h34_b21_1 = true :=
  checkCoverWD_of_pt [large_h34_b21_1_0_cB, large_h34_b21_1_1_cB]
    (.cons large_h34_b21_1_0_ok <| .cons large_h34_b21_1_1_ok <| .nil)
    tabc_h34_b21_1_ok
    (by decide +kernel)

theorem coverh_h34_b21_0_ok : checkCoverHD 144 34 21 18 9 278030 715800 5553492967727470354312102768816222653927345 coverh_h34_b21_0 = true :=
  checkCoverHD_of_pt [largeh_h34_b21_0_0_cB]
    (.cons largeh_h34_b21_0_0_ok <| .nil)
    tabch_h34_b21_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^143`. -/
theorem covers_h34_b21_ok : ForsPotential.checkCoversHD 144 34 21 18 9 278030 715800 477350732157781196274723236447182437482497 [cover_h34_b21_0, cover_h34_b21_1] [coverh_h34_b21_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_h34_b21_0_ok, cover_h34_b21_1_ok, coverh_h34_b21_0_ok, by decide +kernel⟩

end leanSphincs.Security.H0
