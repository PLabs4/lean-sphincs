module

public import Proof.Signing.Sign
public import Proof.Signing.Transfer
public import Proof.Signing.Numbers
public import Proof.Rpm.Headline

@[expose] public section

/-! The signing bound of the two keys: the random-oracle bound, its transfer to the random
permutation and the numeric certificate. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

theorem Certificate.mono {ρg ρc : ℝ≥0∞} {T Q Q' : ℕ} (h : Certificate ρg ρc T Q') (hQ : Q ≤ Q') :
    Certificate ρg ρc T Q := by
  obtain ⟨z, Mg, Mc, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨z, Mg, Mc, h1, h2, h3, h4, h5, h6, le_trans (add_le_add le_rfl ?_) h7⟩
  gcongr

/-- A key of three layers with a certificate for `T` search queries signs within
`signFixedCost + T` permutation calls, except with probability `2^-144`. -/
theorem signsWithin_of_certificate [Params] (T : ℕ) (hlay : numLayers = 3)
    (hdigest : digestCalls * digestCallCost = 1)
    (hcert : Certificate landFail encodeFail T (keygenCost + signCost)) :
    SignsWithin rpmScheme (signFixedCost + T) ((2 : ℝ≥0∞)⁻¹ ^ 144) := by
  obtain ⟨z, Mg, Mc, hz, hzt, hg, hg1, hc, hc1, hfinal⟩ := hcert
  have h := signsWithin_of_rom (signFixedCost + T) _
    (fun message ↦ romSigning_le z Mg Mc T hz hzt hg hg1 hc hc1 message)
  intro request
  refine (h request).trans ?_
  rw [hlay, hdigest]
  exact hfinal

end leanSphincs.Signing
