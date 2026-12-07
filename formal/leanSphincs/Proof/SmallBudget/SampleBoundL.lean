module

public import leanSphincs.Proof.SmallBudget.SampleBound
public import leanSphincs.Proof.SmallBudget.Linear.Level

@[expose] public section

/-! **One sample of the small-budget route at graded rates.** As `sample_boundF`, with the rate `ρ_y` and
the contact weight `κ_y` of each level `y` (the unit met with `y + 1` units left): the stopped experiment is at
most `Σ_{y < q'} ρ_y / 2^D` (the graded linear potential, `smallRoute_potentialL`), the one-coin cover potential
at the baseline `ρc / 2^D`, and `2^-D Σ_{j < q'} κ_j min(1, j (cN + creation rate + 2^-D))` with the failing shares,
once, at every level `y ≤ q'`, `2 - ρ_y + N rate ≤ κ_y ≤ 1` (a FORS leaf query of the level pays its
contact) and `dropK κ y + ρc ≤ ρ_y` (a message-digest query of the level pays the baseline of the cover
potential and the drops of the contact weights that a new pair costs).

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

/-- The start of the contact stock with level weights at most one. -/
theorem start_sum_leW {wbar : ℝ≥0∞} (hw : wbar ≤ 1) (y : ℕ) (φ c : ℝ≥0∞) (hh : startNearF wbar y ≤ c)
    (κE : ℕ → ℝ≥0∞) (hκ : ∀ j, κE j ≤ 1) :
    ∑ j ∈ Finset.range y, κE j * min 1 ((j : ℝ≥0∞) * rateS +
        ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) + (j : ℝ≥0∞) * ν) ≤
      ∑ j ∈ Finset.range y, κE j * min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + y * (y * φ + signatureLimit * φ) := by
  calc ∑ j ∈ Finset.range y, κE j * min 1 ((j : ℝ≥0∞) * rateS +
        ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) + (j : ℝ≥0∞) * ν)
      ≤ ∑ j ∈ Finset.range y, (κE j * min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + ((y : ℝ≥0∞) * φ + signatureLimit * φ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hc : startNearF wbar j ≤ c := le_trans (startNearF_mono hw (Finset.mem_range.1 hj).le) hh
        have hjy : (j : ℝ≥0∞) ≤ (y : ℝ≥0∞) := by exact_mod_cast (Finset.mem_range.1 hj).le
        have h1 : min 1 ((j : ℝ≥0∞) * rateS + ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) +
            (j : ℝ≥0∞) * ν) ≤
            min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + ((y : ℝ≥0∞) * φ + signatureLimit * φ) := by
          refine le_trans (min_le_min le_rfl ?_) (min_one_add_leF _ _)
          calc (j : ℝ≥0∞) * rateS + ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) + (j : ℝ≥0∞) * ν
              = (j : ℝ≥0∞) * (startNearF wbar j + rateS + ν) + ((j : ℝ≥0∞) * φ + signatureLimit * φ) := by ring
            _ ≤ (j : ℝ≥0∞) * (c + rateS + ν) + ((y : ℝ≥0∞) * φ + signatureLimit * φ) := by gcongr
        calc κE j * min 1 _ ≤ κE j * (min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + ((y : ℝ≥0∞) * φ + signatureLimit * φ)) :=
              mul_le_mul_right h1 _
          _ = κE j * min 1 ((j : ℝ≥0∞) * (c + rateS + ν)) + κE j * ((y : ℝ≥0∞) * φ + signatureLimit * φ) := mul_add _ _ _
          _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' (hκ j))
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

section SampleL

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **One sample of the small-budget route at graded rates.** -/
theorem sample_boundL (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat) (q : ℕ)
    (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (steps : Message → Randomness) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (known : Knowledge Coordinate)
    (hk : known ∈ support (exposeR (aboveList prepared.1)
      (knownOf fixed)))
    (ρ : ℕ → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j)
    (hN : ∀ y < q - keygenCost, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
    (ρc : ℝ) (κ : ℕ → ℝ) (_hκ0 : ∀ j, 0 ≤ κ j) (hκ1 : ∀ j, κ j ≤ 1)
    (hκ : ∀ y ≤ q - keygenCost, 2 - ρ y +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ κ y)
    (hdrop : ∀ y ≤ q - keygenCost, dropK (fun j => ENNReal.ofReal (κ j)) y + ENNReal.ofReal ρc ≤ ENNReal.ofReal (ρ y))
    (B cN : ℚ)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : startExcessO (H0.wbarOf (q - keygenCost)) (ENNReal.ofReal (ρc / 2 ^ digestBits)) (q - keygenCost) ≤
      ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ)) :
    Pr{let x ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs)
        (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining steps)))) known prepared.2}[(HiddenReveal.StopOr RichWin) x] ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range (q - keygenCost), ρ j) / 2 ^ digestBits) +
        (((q - keygenCost : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (B : ℝ) + failMass (failSet prepared.1)) +
          signatureLimit * failMass (failSet prepared.1)) +
        (ν * ∑ j ∈ Finset.range (q - keygenCost), ENNReal.ofReal (κ j) *
            min 1 ((j : ℝ≥0∞) * (ENNReal.ofReal (cN : ℝ) + rateS + ν)) +
          (((q - keygenCost : ℕ) : ℝ≥0∞) * ν) *
            ((q - keygenCost : ℕ) * failMass (failSet prepared.1) + signatureLimit * failMass (failSet prepared.1))) +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) := by
  set param := truncateHash keyOutput with hparam
  set data := sampleData keyOutput fixed highs remaining steps with hdata
  set model := sampleModel keyOutput highs with hmodel
  set tgA := targetingA keyOutput fixed highs remaining prepared.1 with htgA
  set start : State := DebtState.start prepared.2 known with hstart
  set run := interp tgA prepared.2 model (costGameX param data (internalize adversary)) q start with hrun
  set b0 : ℝ≥0∞ := ENNReal.ofReal (ρc / 2 ^ digestBits) with hb0
  set pay := payoffA keyOutput fixed highs remaining prepared known (ρ 0) with hpay'
  set q' := q - keygenCost with hq'
  set φ := failMass (failSet prepared.1) with hφ
  set IsF := IsFleafIn param with hIsF
  set κE : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (κ j) with hκE
  set payB : ℕ → ℝ≥0∞ := fun j => ν * ENNReal.ofReal (1 - κ j) with hpayB
  set K := ctxA keyOutput fixed highs remaining prepared known (ρ 0) with hK
  set wL := wLin tgA.digest IsF ρ with hwL
  set wA := wA4 K κE payB with hwA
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
  -- the graded linear potential with its payments
  have hA3 : ∑' out, Pr{let x ← run}[x = out] * (endValue pay out.2 + wlog wL q out.1.2.2.1) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range q', ρ j) / 2 ^ digestBits) := by
    by_cases hK : keygenCost ≤ q
    · rw [hrunK hK, OracleComp.tsum_prEvent_map_mul]
      refine le_trans (le_of_eq ?_) (smallRoute_potentialL keyOutput fixed highs remaining prepared known hk
        tgA rfl ρ hρ0 q' hN (advProg param data ((internalize adversary).main ⟨data.root, param⟩) []))
      refine tsum_congr fun out => ?_
      simp only [wlog, wL, wLin, zero_add]
      rfl
    · rw [hrunA hK, OracleComp.tsum_prEvent_pure_mul]
      simp only [wlog, add_zero]
      have h0 := K.endValue_le start 0
      refine h0.trans (le_of_eq_of_le (pot_start K known (hρ0 0) 0) ?_)
      simp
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
  have hA4 : ∑' out, Pr{let x ← run}[x = out] * finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      ν * (∑ j ∈ Finset.range q', κE j * min 1 ((j : ℝ≥0∞) * (ENNReal.ofReal (c : ℝ) + rateS + ν)) +
          (q' : ℕ) * ((q' : ℕ) * φ + signatureLimit * φ)) +
        lam Lmax 0 q' + ∑' out, Pr{let x ← run}[x = out] * wlog wA q out.1.2.2.1 := by
    by_cases hK : keygenCost ≤ q
    · rw [hrunK hK, OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
      have hinv := inv_start keyOutput fixed highs remaining prepared known (ρ 0) hk
      have hb := a4F_bound K data wbar κE Fset model hMp hMi hMo hparse hmsg hclean hfail q' hfair hQ
        (payB := payB) (fun y => arm_splitF (κ y)) ((internalize adversary).main ⟨data.root, param⟩) hnr' known hinv
      refine le_trans (le_trans (le_of_eq (tsum_congr fun out => rfl)) hb) ?_
      refine add_le_add (add_le_add ?_ le_rfl) (le_of_eq ?_)
      · have hsum := start_sum_leW hfair.le_one q' φ _ hnear κE (fun j => ENNReal.ofReal_le_one.2 (hκ1 j))
        exact mul_le_mul_right hsum _
      · unfold expW
        refine tsum_congr fun out => ?_
        simp only [wlog, wA, wA4, zero_add]
        rfl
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
            rcases small_pointwiseF keyOutput fixed highs remaining prepared hprepared known hk (ρ 0) adversary q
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
  set EA := ∑' out, Pr{let x ← run}[x = out] * wlog wA q out.1.2.2.1 with hEA
  set EL := ∑' out, Pr{let x ← run}[x = out] * wlog wL q out.1.2.2.1 with hEL
  -- every entry pays the contact potential and the cover baseline out of the graded linear payments
  have hentry : ∀ e z, z ≤ q' → wA e z + digestW tgA b0 e z ≤ wL e z := by
    intro e z hz
    rcases e with x | a
    · simp only [wA, wA4, wL, wLin, digestW]
      have hl : z - 1 ≤ q' := (Nat.sub_le _ _).trans hz
      by_cases hF : IsFleafIn K.p x
      · have hnd : ¬IsMsgInput x := by
          obtain ⟨f, rfl⟩ := hF
          exact fun hd => msg_ne_fleaf hd rfl
        have hnd' : ¬tgA.digest x := hnd
        have hF' : IsF x := hF
        simp only [hF, hF', hnd, hnd', ite_true, ite_false, add_zero, zero_add]
        have h := arm_paysF (ρ (z - 1)) 0 (κ (z - 1)) (hκ1 _) (by simpa using hκ _ hl)
        rw [payment_eq, sub_zero] at h
        exact h
      · have hF' : ¬IsF x := hF
        by_cases hd : IsMsgInput x
        · have hd' : tgA.digest x := hd
          simp only [hF, hF', hd, hd', ite_true, ite_false, add_zero, zero_add]
          rw [hb0, payment_eq, ← mul_add]
          exact mul_le_mul_right (hdrop _ hl) _
        · have hd' : ¬tgA.digest x := hd
          simp [hF, hF', hd, hd']
    · simp [wA, wA4, wL, wLin, digestW]
  have hcomb : b0 * Ed + EA ≤ EL := by
    rw [hEd, hEA, hEL, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun out => ?_
    by_cases hout : out ∈ support run
    · rw [← mul_assoc, mul_comm b0, mul_assoc, ← mul_add]
      refine mul_le_mul_right ?_ _
      have hlog : (out.1.2.2.1 = [] ) ∨ ∃ l, out.1.2.2.1 = .inr keygenCost :: l := by
        by_cases hK : keygenCost ≤ q
        · rw [hrunK hK, support_map] at hout
          obtain ⟨o, -, rfl⟩ := hout
          exact Or.inr ⟨_, rfl⟩
        · rw [hrunA hK, support_pure, Set.mem_singleton_iff] at hout
          rw [hout]
          exact Or.inl rfl
      rcases hlog with h0 | ⟨l, hl⟩
      · rw [h0]
        simp [wlog, digestCount]
      · have h := wlog_le_of_le (q - keygenCost) hentry l
        rw [wlog_add, wlog_digest] at h
        rw [hl, digestCount_cons_inrF]
        simp only [wlog, wA, wA4, wL, wLin, zero_add]
        calc b0 * (digestCount tgA l : ℝ≥0∞) + wlog (wA4 K κE payB) (q - entryCost (.inr keygenCost : Entry HashInput)) l
            = wlog wA (q - keygenCost) l + b0 * (digestCount tgA l : ℝ≥0∞) := by rw [add_comm]; rfl
          _ ≤ wlog wL (q - keygenCost) l := h
          _ = _ := rfl
    · rw [prEvent_eq_zero_of_not_mem_support _ hout]
      simp
  have hA3' : Ev + b0 * Ed + EA ≤ ENNReal.ofReal ((∑ j ∈ Finset.range q', ρ j) / 2 ^ digestBits) := by
    calc Ev + b0 * Ed + EA = Ev + (b0 * Ed + EA) := by ring
      _ ≤ Ev + EL := add_le_add le_rfl hcomb
      _ ≤ _ := by
          refine le_trans (le_of_eq ?_) hA3
          rw [hEv, hEL, ← tsum_add]
          refine tsum_congr fun out => ?_
          ring
  set cov : ℝ≥0∞ := ((q' : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (B : ℝ) + φ) + signatureLimit * φ with hcov
  set lm : ℝ≥0∞ := lam Lmax 0 q' with hlm
  set nearM : ℝ≥0∞ := ν * ∑ j ∈ Finset.range q', κE j * min 1 ((j : ℝ≥0∞) * (ENNReal.ofReal (c : ℝ) + rateS + ν))
    with hnearM
  set nearF : ℝ≥0∞ := (((q' : ℕ) : ℝ≥0∞) * ν) * ((q' : ℕ) * φ + signatureLimit * φ) with hnearF
  calc (Ev + Efin) + ∑' out, Pr{let x ← run}[x = out] * finalA4 K data.root out.1.1 out.1.2.1 out.2
      ≤ (Ev + (cov + lm + b0 * Ed)) + (ν * (∑ j ∈ Finset.range q', κE j * min 1 ((j : ℝ≥0∞) *
          (ENNReal.ofReal (c : ℝ) + rateS + ν)) + (q' : ℕ) * ((q' : ℕ) * φ + signatureLimit * φ)) + lm + EA) :=
        add_le_add (add_le_add le_rfl hcover) hA4
    _ = (Ev + b0 * Ed + EA) + cov + (nearM + nearF) + 2 * lm := by
        rw [hnearM, hnearF]
        ring
    _ ≤ _ := by gcongr

end SampleL

end leanSphincs.Security.ForsPotential
