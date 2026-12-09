module

public import Proof.Certificates.H28.B20.Checks0
public import Proof.Certificates.H28.B20.Checks1
public import Proof.Certificates.H28.B20.Checks2
public import Proof.Certificates.H28.B20.Data
public import Proof.Certificates.H28.B20.Levels0
public import Proof.Certificates.H28.B20.Levels1
public import Proof.Certificates.H28.B20.Levels2
public import Proof.Certificates.H28.B20.Levels3
public import Proof.Certificates.H28.B20.Small

@[expose] public section

/-! The certificate `h28_b20` (`Certificates/H28.lean`): its small route at graded rates from its chunks, and the checks of its covers. -/

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem check_h28_b20_ok : ForsPotential.checkSmallLD 144 36 28 20 10 307800 586813163681143397622914664855950682226688 segs_h28_b20 small_h28_b20.cthr small_h28_b20.B
    (2 ^ 20 * near_h28_b20.En) cut_h28_b20 = true :=
  ForsPotential.checkSmallLD_of_chunks
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append
    (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append (ForsPotential.checkChunkLD_append check_h28_b20_0_ok
    check_h28_b20_1_ok)
    check_h28_b20_2_ok)
    check_h28_b20_3_ok)
    check_h28_b20_4_ok)
    check_h28_b20_5_ok)
    check_h28_b20_6_ok)
    check_h28_b20_7_ok)
    check_h28_b20_8_ok)
    check_h28_b20_9_ok)
    check_h28_b20_10_ok)
    check_h28_b20_11_ok)
    check_h28_b20_12_ok)
    check_h28_b20_13_ok)
    check_h28_b20_14_ok)
    check_h28_b20_15_ok)
    (by decide +kernel)

theorem cover_h28_b20_0_ok : checkCoverWD 144 28 20 16 10 1 307800 586813163681143397622914664855950682226689 cover_h28_b20_0 = true :=
  checkCoverWD_of_pt [large_h28_b20_0_0_cB, large_h28_b20_0_1_cB, large_h28_b20_0_2_cB, large_h28_b20_0_3_cB, large_h28_b20_0_4_cB, large_h28_b20_0_5_cB, large_h28_b20_0_6_cB, large_h28_b20_0_7_cB, large_h28_b20_0_8_cB]
    (.cons large_h28_b20_0_0_ok <| .cons large_h28_b20_0_1_ok <| .cons large_h28_b20_0_2_ok <| .cons large_h28_b20_0_3_ok <| .cons large_h28_b20_0_4_ok <| .cons large_h28_b20_0_5_ok <| .cons large_h28_b20_0_6_ok <| .cons large_h28_b20_0_7_ok <| .cons large_h28_b20_0_8_ok <| .nil)
    tabc_h28_b20_0_ok
    (by decide +kernel)

theorem cover_h28_b20_1_ok : checkCoverWD 144 28 20 16 10 1 307800 1393796574908163946345982392040522594123777 cover_h28_b20_1 = true :=
  checkCoverWD_of_pt [large_h28_b20_1_0_cB, large_h28_b20_1_1_cB]
    (.cons large_h28_b20_1_0_ok <| .cons large_h28_b20_1_1_ok <| .nil)
    tabc_h28_b20_1_ok
    (by decide +kernel)

theorem coverh_h28_b20_0_ok : checkCoverHD 144 28 20 16 10 1 307800 5553492967727470354312102768816222653927345 coverh_h28_b20_0 = true :=
  checkCoverHD_of_pt [largeh_h28_b20_0_0_cB]
    (.cons largeh_h28_b20_0_0_ok <| .nil)
    tabch_h28_b20_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^143`. -/
theorem covers_h28_b20_ok : ForsPotential.checkCoversHD 144 28 20 16 10 1 307800 586813163681143397622914664855950682226689 [cover_h28_b20_0, cover_h28_b20_1] [coverh_h28_b20_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_h28_b20_0_ok, cover_h28_b20_1_ok, coverh_h28_b20_0_ok, by decide +kernel⟩

end leanSphincs.Security.H0
