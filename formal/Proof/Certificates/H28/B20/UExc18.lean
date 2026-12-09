module

public import Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h28_b20_18_ok : excTabs_h28_b20_18.all (checkHingeTable 144 28 20 16 10 0 envExc_h28_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
