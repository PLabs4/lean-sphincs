module

public import Proof.Signing.Sign
public import Proof.Signing.Transfer
public import Proof.Signing.Numbers
public import Proof.Rpm.Headline

@[expose] public section

/-! The numeric certificate of the signing bound holds for every smaller query bound (`Certificate.mono`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

theorem Certificate.mono {ρg ρc : ℝ≥0∞} {T Q Q' : ℕ} (h : Certificate ρg ρc T Q') (hQ : Q ≤ Q') :
    Certificate ρg ρc T Q := by
  obtain ⟨z, Mg, Mc, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨z, Mg, Mc, h1, h2, h3, h4, h5, h6, le_trans (add_le_add le_rfl ?_) h7⟩
  gcongr

end leanSphincs.Signing
