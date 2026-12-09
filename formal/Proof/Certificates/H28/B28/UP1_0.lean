module

public import Proof.Certificates.H28.B28.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p1Tabs_h28_b28_0_ok : p1Tabs_h28_b28_0.all (checkHingeTable 144 28 28 16 10 0 envExc_h28_b28) = true := by decide +kernel

end leanSphincs.Security.Unified
