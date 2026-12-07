module

public import leanSphincs.Proof.SmallBudget.SampleEvents
public import leanSphincs.Proof.CoverPotential.OneCoinGame
public import leanSphincs.Proof.CoverPotential.StartValue
public import leanSphincs.Proof.Reduction.Memo

@[expose] public section

/-! **One sample of the small-budget route.** The stopped experiment with the
above-word values exposed is at most the linear potential `ρ q / 2^D`, the one-coin cover
potential and `κ` times the capped coin risks and near forecasts of A4, once
`2 - ρ + N rate ≤ κ ≤ 1`, `y = q - keygenCost`, `rate = 2^-b · 2^-a`.

The bound uses three facts about the scan coin at the budget `y`, which the closing theorems get from a
checked Poisson table and its two options (`Certificates/`): the coin is fair (`hfair`), the one-coin
H-term at the base `ρ / 2^D` is at most `B` (`hval`), and the near H-term is at most `cN` (`hnear`).

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  leanSphincs.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

section SampleF

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **One sample of the small-budget route.** -/
theorem sample_boundF (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat) (q : ℕ)
    (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (steps : Message → Randomness) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (known : Knowledge Coordinate)
    (hk : known ∈ support (exposeR (aboveList prepared.1)
      (knownOf fixed)))
    (ρ : ℝ) (hN : Numeric ρ (((q - keygenCost : ℕ) : ℝ) / 2 ^ digestBits))
    (κ : ℝ) (hκ : 2 - ρ +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ κ) (hκ1 : κ ≤ 1)
    (B cN : ℚ)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : startExcessO (H0.wbarOf (q - keygenCost)) (ENNReal.ofReal (ρ / 2 ^ digestBits)) (q - keygenCost) ≤
      ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ)) :
    Pr{let x ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs)
        (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining steps)))) known prepared.2}[(HiddenReveal.StopOr RichWin) x] ≤
      ENNReal.ofReal (ρ * (q - keygenCost : ℕ) / 2 ^ digestBits) +
        (((q - keygenCost : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (B : ℝ) + failMass (failSet prepared.1)) +
          signatureLimit * failMass (failSet prepared.1)) +
        (ENNReal.ofReal κ * (ν * nearSumF (q - keygenCost) (ENNReal.ofReal (cN : ℝ) + rateS + ν)) +
          (((q - keygenCost : ℕ) : ℝ≥0∞) * ν) *
            ((q - keygenCost : ℕ) * failMass (failSet prepared.1) + signatureLimit * failMass (failSet prepared.1))) +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) := by
  set param := truncateHash keyOutput with hparam
  set data := sampleData keyOutput fixed highs remaining steps with hdata
  set model := sampleModel keyOutput highs with hmodel
  set tgA := targetingA keyOutput fixed highs remaining prepared.1 with htgA
  set start : State := DebtState.start prepared.2 known with hstart
  set run := interp tgA prepared.2 model (costGameX param data (internalize adversary)) q start with hrun
  set b0 : ℝ≥0∞ := ENNReal.ofReal (ρ / 2 ^ digestBits) with hb0
  set pay := payoffA keyOutput fixed highs remaining prepared known ρ with hpay'
  set q' := q - keygenCost with hq'
  set φ := failMass (failSet prepared.1) with hφ
  set c0 : ℝ≥0∞ := ENNReal.ofReal ((ρ - 1) / 2 ^ digestBits) with hc0
  set IsF := IsFleafIn param with hIsF
  set κE : ℝ≥0∞ := ENNReal.ofReal κ with hκE
  set payB : ℝ≥0∞ := ν * ENNReal.ofReal (1 - κ) with hpayB
  set K := ctxA keyOutput fixed highs remaining prepared known ρ with hK
  set wbar := H0.wbarOf q' with hwbar
  set c := cN with hc
  set Fset := failSet prepared.1 with hFset
  set Lmax := H0.LmaxOf q' with hLmax
  have hfair : FairS wbar (q' + 2 ^ 32) Lmax := H0.fair_of q' hfair
  have hQ : q' ≤ q' + 2 ^ 32 := Nat.le_add_right _ _
  have hmsg : ∀ x, IsMsgInput x → tgA.kind x = .none := fun x h =>
    targetingA_msgF keyOutput fixed highs remaining prepared.1 x h
  have hparse : ∀ p call, model.parse (pblk param data p call) = none := fun p call => by
    rw [hmodel, sampleModel_parse]
    rw [show HiddenGraph.parse param (candidateActive) (pblk param data p call) = none from
      parse_digest_none _ _ _ _ _ _]
  have hdigest : ∀ p call, tgA.digest (pblk param data p call) := fun p call =>
    msgInput_digestInput param data.root p.1 p.2 call
  have hclean : ∀ p call, prepared.2 (pblk param data p call) = none := fun p call =>
    prepared_clean keyOutput fixed highs remaining prepared hprepared _
      (msgInput_digestInput param data.root p.1 p.2 call)
  have hfail : ∀ m ρ' digest budget (s1 : State), Prepared prepared.2 s1 →
      ∀ out ∈ support (interp tgA prepared.2 model (finishRest param data m ρ' digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fset :=
    fun m ρ' digest budget s1 hprep out hout hnone => finishRest_fail keyOutput fixed highs remaining steps
      prepared hprepared tgA m ρ' digest budget s1 hprep out hout hnone
  have hMp : model.parse = HiddenGraph.parse K.p (candidateActive) := sampleModel_parse keyOutput highs
  have hMi : model.incoming = Address.inputCoordinate := sampleModel_incoming keyOutput highs
  have hMo : model.outgoing = Address.outputCoordinate := sampleModel_outgoing keyOutput highs
  have hnr' := noRepeat_internalize_adversary adversary hnr ⟨data.root, param⟩
  -- the run after the keygen tick, or an aborted run
  have hrunK : ∀ hK : keygenCost ≤ q, run = (fun out => ((out.1.1, out.1.2.1, Sum.inr keygenCost :: out.1.2.2.1,
      out.1.2.2.2), out.2)) <$> interp tgA prepared.2 model
        (advProg param data ((internalize adversary).main ⟨data.root, param⟩) []) q' start := fun hK => by
    rw [hrun]
    unfold costGameX
    rw [interp_tick_bind tgA prepared.2 model _ _ q start hK, costRestX_eq]
  have hrunA : ¬keygenCost ≤ q → run = pure ((none, [], [], []), start) := fun hK => by
    rw [hrun]
    unfold costGameX
    exact interp_tick_bind_abort tgA prepared.2 model _ _ q start hK
  -- the linear potential with both payments
  have hA3 : ∑' out, Pr{let x ← run}[x = out] * (endValue pay out.2 + b0 * (digestCount tgA out.1.2.2.1 : ℝ≥0∞) +
      c0 * (fleafCount IsF out.1.2.2.1 : ℝ≥0∞)) ≤ ENNReal.ofReal (ρ * (q' : ℕ) / 2 ^ digestBits) := by
    by_cases hK : keygenCost ≤ q
    · rw [hrunK hK, OracleComp.tsum_prEvent_map_mul]
      refine le_trans (le_of_eq ?_) (smallRoute_potentialF keyOutput fixed highs remaining prepared known ρ hk
        tgA rfl q' hN (advProg param data ((internalize adversary).main ⟨data.root, param⟩) []))
      refine tsum_congr fun out => ?_
      simp only [digestCount_cons_inrF, fleafCount_cons_inr]
      rfl
    · have hrunEq : run = interp tgA prepared.2 model (costGameX param data (internalize adversary)) 0 start := by
        rw [hrunA hK]
        unfold costGameX
        rw [interp_tick_bind_abort tgA prepared.2 model keygenCost _ 0 start (by omega)]
      rw [hrunEq]
      have hq0 : (q' : ℕ) = 0 := by omega
      rw [hc0, hq0]
      exact smallRoute_potentialF keyOutput fixed highs remaining prepared known ρ hk tgA rfl 0
        (numeric_monoF hN (by rw [hq0]) (by norm_num)) (costGameX param data (internalize adversary))
  -- the cover potential
  have hcover : ∑' out, Pr{let x ← run}[x = out] * finalValue param data tgA prepared.2 [] out ≤
      (((q' : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (B : ℝ) + φ) + signatureLimit * φ) +
        lam Lmax 0 q' + b0 * ∑' out, Pr{let x ← run}[x = out] * (digestCount tgA out.1.2.2.1 : ℝ≥0∞) := by
    by_cases hK : keygenCost ≤ q
    · rw [hrunK hK, OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
      have hgood := goodO_advProg param data wbar b0 Fset q' Lmax tgA prepared.2 model
        hparse hdigest (fun p call => hmsg _ (msgInput_digestInput param data.root p.1 p.2 call))
        hfail hfair hQ ((internalize adversary).main ⟨data.root, param⟩) [] hnr' q' start [] [] 0 []
        (start_prepared prepared.2 known) (start_pinv param data prepared.2 hclean known)
        (start_minv param data prepared.2 hclean known)
        (fun _ _ _ _ h => by cases h) (start_count param data prepared.2 hclean known q')
      have hval : startExcessO wbar b0 q' ≤ ENNReal.ofReal (B : ℝ) := hval
      have hpot : potO param data wbar b0 Fset tgA prepared.2 Lmax start [] [] [] 0 q' ≤
          (((q' : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (B : ℝ) + φ) + signatureLimit * φ) + lam Lmax 0 q' := by
        refine le_trans (potO_start_le param data wbar b0 Fset tgA prepared.2 Lmax start q') ?_
        gcongr
      calc ∑' out, Pr{let x ← interp tgA prepared.2 model (advProg param data ((internalize adversary).main ⟨data.root, param⟩) []) q' start}[x = out] *
            finalValue param data tgA prepared.2 [] _
          = ∑' out, Pr{let x ← interp tgA prepared.2 model (advProg param data ((internalize adversary).main ⟨data.root, param⟩) []) q' start}[x = out] *
            finalValue param data tgA prepared.2 [] out := rfl
        _ ≤ potO param data wbar b0 Fset tgA prepared.2 Lmax start [] [] [] 0 q' +
            b0 * expectedFlagged tgA prepared.2 model
              (advProg param data ((internalize adversary).main ⟨data.root, param⟩) []) q' start := hgood
        _ ≤ _ := by
            gcongr
            refine le_trans (expectedFlagged_le_digestF tgA prepared.2 model _ q' start) (le_of_eq ?_)
            refine tsum_congr fun out => ?_
            simp [digestCount]
    · rw [hrunA hK, OracleComp.tsum_prEvent_pure_mul]
      refine le_trans (le_of_eq ?_) bot_le
      rfl
  -- the contact bound A4
  have hκspl : ν ≤ payB + κE * ν := arm_splitF κ
  have hA4 : ∑' out, Pr{let x ← run}[x = out] * finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      κE * ν * (nearSumF q' (ENNReal.ofReal (c : ℝ) + rateS + ν) + (q' : ℕ) * ((q' : ℕ) * φ + signatureLimit * φ)) +
        lam Lmax 0 q' +
        (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) *
          ∑' out, Pr{let x ← run}[x = out] * (fleafCount IsF out.1.2.2.1 : ℝ≥0∞) := by
    by_cases hK : keygenCost ≤ q
    · rw [hrunK hK, OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
      have hinv := inv_start keyOutput fixed highs remaining prepared known ρ hk
      have hb := a4F_bound K data wbar (fun _ => κE) Fset model hMp hMi hMo hparse hmsg hclean hfail q' hfair hQ
        (payB := fun _ => payB) (fun _ => hκspl) ((internalize adversary).main ⟨data.root, param⟩) hnr' known hinv
      rw [expW_wA4_const, ← Finset.mul_sum, ← mul_assoc, mul_comm ν κE] at hb
      refine le_trans (le_trans (le_of_eq (tsum_congr fun out => rfl)) hb) ?_
      simp only [fleafCount_cons_inr]
      refine add_le_add ?_ le_rfl
      have hsum := start_sum_leF hfair.le_one q' φ _ hnear
      refine add_le_add ?_ le_rfl
      exact mul_le_mul_right hsum _
    · rw [hrunA hK, OracleComp.tsum_prEvent_pure_mul]
      refine le_trans (le_of_eq ?_) bot_le
      rfl
  -- pointwise split and summation
  refine le_trans (stopped_le_interp_exposeV hb adversary q hq keyOutput fixed highs remaining steps prepared
    hprepared tgA known hk) ?_
  change Pr{let x ← run >>= fun result => (fun table => (table, result)) <$> completion result.2.known}[_] ≤ _
  have hstep : ∀ out, Pr{let x ← run}[x = out] *
      Pr{let x ←
        (fun table => (table, out)) <$> completion out.2.known}[CorrectGuess x.1 x.2.2 ∨ badAV keyOutput fixed highs remaining prepared.1 x.1
          (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2.cache)] ≤
      Pr{let x ← run}[x = out] * ((endValue pay out.2 + finalValue param data tgA prepared.2 [] out) +
        finalA4 K data.root out.1.1 out.1.2.1 out.2) := by
    intro out
    by_cases hout : out ∈ support run
    · refine mul_le_mul_right ?_ _
      rw [prEvent_map]
      set E4 : (Coordinate → Digest) → Prop := fun T => ∃ outcome, out.1.1 = some outcome ∧
        SigningTranscript.Valid outcome.2.1 ∧ A4ev K data.root T out.2 outcome out.1.2.1 with hE4
      have hE4le : Pr{let x ← completion out.2.known}[E4 x] ≤ finalA4 K data.root out.1.1 out.1.2.1 out.2 := by
        cases hres : out.1.1 with
        | none =>
            refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => ?_) bot_le
            obtain ⟨outcome, h1, -⟩ := h
            rw [hres] at h1
            cases h1
        | some outcome =>
            simp only [finalA4, Option.elim]
            refine prEvent_mono_of_support _ _ _ fun T _ h => ?_
            obtain ⟨outcome', h1, h2, h3⟩ := h
            rw [hres] at h1
            cases h1
            exact ⟨h2, h3⟩
      calc Pr{let x ← completion out.2.known}[_]
          ≤ Pr{let T ← completion out.2.known}[pay T out.2 = 1 ∨ (E4 T ∨ finalValue param data tgA prepared.2 [] out = 1)] := by
            refine prEvent_mono_of_support _ _ _ fun T hT h => ?_
            have hTe : tableExtending out.2.known T = T := by
              unfold completion at hT
              rw [support_map] at hT
              obtain ⟨t, _, rfl⟩ := hT
              funext c
              simp only [tableExtending]
              cases out.2.known c <;> rfl
            rcases small_pointwiseF keyOutput fixed highs remaining prepared hprepared known hk ρ adversary q
              steps out hout T hTe h with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
        _ ≤ Pr{let T ← completion out.2.known}[pay T out.2 = 1] +
            Pr{let T ←
              completion out.2.known}[E4 T ∨ finalValue param data tgA prepared.2 [] out = 1] :=
            prEvent_or_le _ _ _
        _ ≤ endValue pay out.2 + (finalA4 K data.root out.1.1 out.1.2.1 out.2 +
              finalValue param data tgA prepared.2 [] out) := by
            refine add_le_add (probEvent_le_endValueF pay out.2 _ fun T h => h) ?_
            refine le_trans (prEvent_or_le _ _ _) (add_le_add hE4le ?_)
            by_cases hf : finalValue param data tgA prepared.2 [] out = 1
            · rw [hf]
              exact prEvent_le_one _
            · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => hf h) bot_le
        _ = _ := by ring
    · rw [prEvent_eq_zero_of_not_mem_support _ hout, zero_mul, zero_mul]
  rw [OracleComp.prEvent_bind_eq_tsum]
  refine le_trans (tsum_le_tsum hstep) ?_
  have hsplit : ∑' out, Pr{let x ← run}[x = out] * ((endValue pay out.2 + finalValue param data tgA prepared.2 [] out) +
        finalA4 K data.root out.1.1 out.1.2.1 out.2) =
      (∑' out, Pr{let x ← run}[x = out] * endValue pay out.2 +
        ∑' out, Pr{let x ← run}[x = out] * finalValue param data tgA prepared.2 [] out) +
        ∑' out, Pr{let x ← run}[x = out] * finalA4 K data.root out.1.1 out.1.2.1 out.2 := by
    rw [← tsum_add, ← tsum_add]
    refine tsum_congr fun out => ?_
    ring
  rw [hsplit]
  set Ev := ∑' out, Pr{let x ← run}[x = out] * endValue pay out.2 with hEv
  set Efin := ∑' out, Pr{let x ← run}[x = out] * finalValue param data tgA prepared.2 [] out with hEfin
  set Ed := ∑' out, Pr{let x ← run}[x = out] * (digestCount tgA out.1.2.2.1 : ℝ≥0∞) with hEd
  set Ef := ∑' out, Pr{let x ← run}[x = out] * (fleafCount IsF out.1.2.2.1 : ℝ≥0∞) with hEf
  have hA3' : Ev + b0 * Ed + c0 * Ef ≤ ENNReal.ofReal (ρ * (q' : ℕ) / 2 ^ digestBits) := by
    refine le_trans (le_of_eq ?_) hA3
    rw [hEv, hEd, hEf, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
    refine tsum_congr fun out => ?_
    ring
  have hpc : ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB ≤ c0 := by simpa using arm_paysF ρ 0 κ hκ1 (by simpa using hκ)
  set cov : ℝ≥0∞ := ((q' : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (B : ℝ) + φ) + signatureLimit * φ with hcov
  set lm : ℝ≥0∞ := lam Lmax 0 q' with hlm
  set nearM : ℝ≥0∞ := ν * nearSumF q' (ENNReal.ofReal (c : ℝ) + rateS + ν) with hnearM
  set nearF : ℝ≥0∞ := (((q' : ℕ) : ℝ≥0∞) * ν) * ((q' : ℕ) * φ + signatureLimit * φ) with hnearF
  have hκ1' : κE ≤ 1 := ENNReal.ofReal_le_one.2 hκ1
  have hnear' : κE * ν * (nearSumF q' (ENNReal.ofReal (c : ℝ) + rateS + ν) +
      (q' : ℕ) * ((q' : ℕ) * φ + signatureLimit * φ)) ≤ κE * nearM + nearF := by
    calc κE * ν * (nearSumF q' (ENNReal.ofReal (c : ℝ) + rateS + ν) + (q' : ℕ) * ((q' : ℕ) * φ + signatureLimit * φ))
        = κE * nearM + κE * nearF := by rw [hnearM, hnearF]; ring
      _ ≤ κE * nearM + 1 * nearF := by gcongr
      _ = κE * nearM + nearF := by rw [one_mul]
  calc (Ev + Efin) + ∑' out, Pr{let x ← run}[x = out] * finalA4 K data.root out.1.1 out.1.2.1 out.2
      ≤ (Ev + (cov + lm + b0 * Ed)) + (κE * ν * (nearSumF q' (ENNReal.ofReal (c : ℝ) + rateS + ν) +
          (q' : ℕ) * ((q' : ℕ) * φ + signatureLimit * φ)) + lm +
          (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * Ef) :=
        add_le_add (add_le_add le_rfl hcover) hA4
    _ ≤ (Ev + (cov + lm + b0 * Ed)) + ((κE * nearM + nearF) + lm +
          (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * Ef) := by gcongr
    _ = (Ev + b0 * Ed + (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * Ef) + cov +
          (κE * nearM + nearF) + 2 * lm := by ring
    _ ≤ (Ev + b0 * Ed + c0 * Ef) + cov + (κE * nearM + nearF) + 2 * lm := by gcongr
    _ ≤ ENNReal.ofReal (ρ * (q' : ℕ) / 2 ^ digestBits) + cov + (κE * nearM + nearF) + 2 * lm := by gcongr

end SampleF

end leanSphincs.Security.ForsPotential
