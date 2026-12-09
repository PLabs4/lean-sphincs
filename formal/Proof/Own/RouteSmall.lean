module

public import Proof.SmallBudget.Closing
public import Proof.SmallBudget.SampleBoundL
public import Proof.Own.Linear
public import Proof.Own.OneCoinGame
public import Proof.Own.Adversary
public import Proof.Own.ContactBound
public import Proof.Own.PairGuess

@[expose] public section

/-! The small-budget route at the adversary's own count. The level `x` is the number of paid hash queries (the
adversary's own and the final verification's); the interpreter budget `Q` is separate and no potential reads
it. `sample_boundL` is one sample at graded rates, `small_seedFree_boundL` its average over the samples
(`D = digestBits`, 144). -/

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

/-! ### Payments at three rates

If `w1 + c w2 ≤ w3` at every level up to `y`, the payments of a game from the level `y` compare the same way. -/

section PayComb

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

theorem payDraw_comb (c : ℝ≥0∞) (draw : ℕ) (E1 E2 E3 : Fin (draw + 1) → PayFn)
    (h : ∀ v budget s, E1 v budget s + c * E2 v budget s ≤ E3 v budget s) (budget : ℕ) (s : State) :
    payDraw draw E1 budget s + c * payDraw draw E2 budget s ≤ payDraw draw E3 budget s := by
  unfold payDraw
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun v => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc, ← mul_add]
  exact mul_le_mul_right (h v budget s) _

theorem payQuery_comb (c : ℝ≥0∞) (p1 p2 p3 : State → ℝ≥0∞) (x : HashInput) (E1 E2 E3 : HashOutput → PayFn)
    (budget : ℕ) (s : State) (hp : p1 s + c * p2 s ≤ p3 s)
    (h : ∀ v budget s, E1 v budget s + c * E2 v budget s ≤ E3 v budget s) :
    payQuery model p1 x E1 budget s + c * payQuery model p2 x E2 budget s ≤ payQuery model p3 x E3 budget s := by
  unfold payQuery
  split_ifs
  · rw [mul_add, ← ENNReal.tsum_mul_left, add_add_add_comm, ← tsum_add]
    refine add_le_add hp (tsum_le_tsum fun r => ?_)
    rw [← mul_assoc, mul_comm c, mul_assoc, ← mul_add]
    exact mul_le_mul_right (h r.1 (budget - 1) r.2) _
  · simp

theorem paySign_comb (c : ℝ≥0∞) (parameter : PublicParameter) (data : PublicData) (m : Message)
    (E1 E2 E3 : Option Signature → PayFn)
    (h : ∀ r budget s, E1 r budget s + c * E2 r budget s ≤ E3 r budget s) (budget : ℕ) (s : State) :
    paySign tg initial model parameter data m E1 budget s +
        c * paySign tg initial model parameter data m E2 budget s ≤
      paySign tg initial model parameter data m E3 budget s := by
  unfold paySign
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun o => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc, ← mul_add]
  refine mul_le_mul_right ?_ _
  cases o.1.1 with
  | none => simp
  | some r => exact h r _ _

theorem payHash_comb (c : ℝ≥0∞) (w1 w2 w3 : PayRate) {α : Type} (computation : OracleComp HashSpec α) :
    ∀ y, (∀ z s x, z ≤ y → w1 z s x + c * w2 z s x ≤ w3 z s x) → ∀ budget s,
      payHash model w1 computation (fun _ _ _ _ => 0) y budget s +
          c * payHash model w2 computation (fun _ _ _ _ => 0) y budget s ≤
        payHash model w3 computation (fun _ _ _ _ => 0) y budget s := by
  induction computation using OracleComp.inductionOn with
  | pure a =>
      intro y _ budget s
      simp [payHash_pure]
  | query_bind x next ih =>
      intro y hw budget s
      rw [payHash_query_bind, payHash_query_bind, payHash_query_bind]
      exact payQuery_comb model c _ _ _ x _ _ _ budget s (hw _ s x (Nat.sub_le _ _)) fun v budget s =>
        ih v (y - 1) (fun z s x hz => hw z s x (hz.trans (Nat.sub_le _ _))) budget s

/-- The payments of a game at three rates with `w1 + c w2 ≤ w3` up to the level `y`. -/
theorem payAdv_comb (c : ℝ≥0∞) (w1 w2 w3 : PayRate) (parameter : PublicParameter) (data : PublicData) {α : Type}
    (finish : α → OracleComp HashSpec Bool) (M : OracleComp (OracleWorld + SigningSpec) α) :
    ∀ y, (∀ z s x, z ≤ y → w1 z s x + c * w2 z s x ≤ w3 z s x) → ∀ budget s,
      payAdv tg initial model w1 parameter data finish M y budget s +
          c * payAdv tg initial model w2 parameter data finish M y budget s ≤
        payAdv tg initial model w3 parameter data finish M y budget s := by
  induction M using OracleComp.inductionOn with
  | pure a =>
      intro y hw budget s
      rw [payAdv_pure, payAdv_pure, payAdv_pure]
      exact payHash_comb model c w1 w2 w3 (finish a) y hw budget s
  | query_bind input next ih =>
      intro y hw budget s
      rcases input with (draw | x) | m
      · rw [payAdv_draw, payAdv_draw, payAdv_draw]
        exact payDraw_comb c draw _ _ _ (fun v budget s => ih v y hw budget s) budget s
      · rw [payAdv_hash, payAdv_hash, payAdv_hash]
        exact payQuery_comb model c _ _ _ x _ _ _ budget s (hw _ s x (Nat.sub_le _ _)) fun v budget s =>
          ih v (y - 1) (fun z s x hz => hw z s x (hz.trans (Nat.sub_le _ _))) budget s
      · rw [payAdv_sign, payAdv_sign, payAdv_sign]
        exact paySign_comb tg initial model c parameter data m _ _ _ (fun r budget s => ih r y hw budget s)
          budget s

end PayComb

/-! ### The closed form at the level `x` -/

/-- The coefficient of the failing share at the level `x`. -/
noncomputable def smallFailF (x : ℕ) : ℝ≥0∞ :=
  ((x : ℝ≥0∞) + signatureLimit) + ((x : ℝ≥0∞) * ν) * ((x : ℝ≥0∞) + signatureLimit)

/-- The sample-independent part of the small-budget bound at graded rates and the level `x`:
`Σ_{j < x} ρ_j / 2^D + x B + 2^-D Σ_{j < x} κ_j min(1, j (cN + creation rate + 2^-D))`. -/
noncomputable def smallMainL (ρ κ : ℕ → ℝ) (x : ℕ) (B cN : ℚ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ j ∈ Finset.range x, ρ j) / 2 ^ digestBits) + (x : ℝ≥0∞) * ENNReal.ofReal (B : ℝ) +
    ν * ∑ j ∈ Finset.range x, ENNReal.ofReal (κ j) *
      min 1 ((j : ℝ≥0∞) * (ENNReal.ofReal (cN : ℝ) + rateS + ν))

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

section SampleL

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- One sample at the adversary's own count: with at most `x` paid queries (`a` of the adversary and those of
the verification), the stopped experiment at any interpreter budget `Q` is at most `Σ_{y < x} ρ_y / 2^D`, the
one-coin cover potential at the baseline `ρc / 2^D` and `2^-D Σ_{j < x} κ_j min(1, j (cN + creation rate +
2^-D))` with the failing shares, once `2 - ρ_y + N rate ≤ κ_y ≤ 1` and `dropK κ y + ρc ≤ ρ_y` at every level
`y ≤ x`, plus `x ν²` for a hash query at the canonical input of a pair row whose leaf values are hidden. -/
theorem sample_boundL (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat) (Q : ℕ)
    (hQ : Q < 2 ^ 256) (a x : ℕ) (hown : adversary.OwnBound a) (hx : a + verifierHashCalls ≤ x)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (known : Knowledge Coordinate)
    (hk : known ∈ support (exposeR (aboveList prepared.1)
      (knownOf fixed)))
    (ρ : ℕ → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j)
    (hN : ∀ y < x, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
    (ρc : ℝ) (κ : ℕ → ℝ) (_hκ0 : ∀ j, 0 ≤ κ j) (hκ1 : ∀ j, κ j ≤ 1)
    (hκ : ∀ y ≤ x, 2 - ρ y +
      2 * (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ κ y)
    (hdrop : ∀ y ≤ x, dropK (fun j => ENNReal.ofReal (κ j)) y + ENNReal.ofReal ρc ≤ ENNReal.ofReal (ρ y))
    (B cN : ℚ)
    (hfair : x + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf x + (2 * H0.scanM - 1) ≤ 2 ^ digestBits)
    (hval : startExcessO (H0.wbarOf x) (ENNReal.ofReal (ρc / 2 ^ digestBits)) x ≤ ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf x) x ≤ ENNReal.ofReal (cN : ℝ)) :
    Pr{let r ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) Q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining)))) known prepared.2}[(HiddenReveal.StopOr RichWin) r] ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range x, ρ j) / 2 ^ digestBits) +
        ((x : ℝ≥0∞) * (ENNReal.ofReal (B : ℝ) + failMass (failSet prepared.1)) +
          signatureLimit * failMass (failSet prepared.1)) +
        (ν * ∑ j ∈ Finset.range x, ENNReal.ofReal (κ j) *
            min 1 ((j : ℝ≥0∞) * (ENNReal.ofReal (cN : ℝ) + rateS + ν)) +
          ((x : ℝ≥0∞) * ν) *
            (x * failMass (failSet prepared.1) + signatureLimit * failMass (failSet prepared.1))) +
        2 * lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν := by
  set param := truncateHash keyOutput with hparam
  set data := sampleData keyOutput fixed highs remaining with hdata
  set model := sampleModel keyOutput highs remaining with hmodel
  set tgA := targetingA keyOutput fixed highs remaining prepared.1 with htgA
  set start : State := DebtState.start prepared.2 known with hstart
  set run := interp tgA prepared.2 model (costGameX param data (internalize adversary)) Q start with hrun
  set b0 : ℝ≥0∞ := ENNReal.ofReal (ρc / 2 ^ digestBits) with hb0
  set pay := payoffA keyOutput fixed highs remaining prepared known (ρ 0) with hpay'
  set φ := failMass (failSet prepared.1) with hφ
  set IsF := IsFleafIn param with hIsF
  set κE : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (κ j) with hκE
  set payB : ℕ → ℝ≥0∞ := fun j => ν * ENNReal.ofReal (1 - κ j) with hpayB
  set K := ctxA keyOutput fixed highs remaining prepared known (ρ 0) with hK
  set wbar := H0.wbarOf x with hwbar
  set c := cN with hc
  set Fset := failSet prepared.1 with hFset
  set Lmax := H0.LmaxOf x with hLmax
  set M := (internalize adversary).main ⟨data.root, param⟩ with hM
  set finish : SignedMessage → OracleComp HashSpec Bool := fun forgery =>
    Concrete.verify ⟨data.root, param⟩ forgery.message forgery.signature with hfinish
  have hfair : FairS wbar (x + 2 ^ 32) Lmax := H0.fair_of x hfair
  have hQO : x + digestAttemptLimit ≤ x + 2 ^ 32 := le_of_eq rfl
  have hmsg : ∀ y, IsMsgInput y → tgA.kind y = .none := fun y h =>
    targetingA_msgF keyOutput fixed highs remaining prepared.1 y h
  have hparse : ∀ p call, model.Plain (pblk param data p call) := fun p call =>
    plain_msg keyOutput highs _ (msgInput_digestInput param data.root p.1 p.2 call)
  have hdigest : ∀ p call, tgA.digest (pblk param data p call) := fun p call =>
    msgInput_digestInput param data.root p.1 p.2 call
  have hclean : ∀ p call, prepared.2 (pblk param data p call) = none := fun p call =>
    prepared_clean keyOutput fixed highs remaining prepared hprepared _
      (msgInput_digestInput param data.root p.1 p.2 call)
  have hfail : ∀ m ρ' digest budget (s1 : State), Prepared prepared.2 s1 →
      ∀ out ∈ support (interp tgA prepared.2 model (finishRest param data m ρ' digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fset :=
    fun m ρ' digest budget s1 hprep out hout hnone => finishRest_fail keyOutput fixed highs remaining
      prepared hprepared tgA m ρ' digest budget s1 hprep out hout hnone
  have hMp : model.parse = HiddenGraph.parse K.p (candidateActive) := sampleModel_parse keyOutput highs (remaining := remaining)
  have hMi : model.incoming = Address.inputCoordinate := sampleModel_incoming keyOutput highs (remaining := remaining)
  have hMo : model.outgoing = Address.outputCoordinate := sampleModel_outgoing keyOutput highs (remaining := remaining)
  have hnr' := noRepeat_internalize_adversary adversary hnr ⟨data.root, param⟩
  have hownM : OwnBound M a := internalize_ownBound adversary a hown ⟨data.root, param⟩
  -- the run after the keygen tick, or an aborted run: the tick only lowers the interpreter budget
  have hrunK : ∀ hK : keygenCost ≤ Q, run = (fun out => ((out.1.1, out.1.2.1, Sum.inr keygenCost :: out.1.2.2.1,
      out.1.2.2.2), out.2)) <$> interp tgA prepared.2 model (advProg param data M []) (Q - keygenCost) start :=
    fun hK => by
      rw [hrun]
      unfold costGameX
      rw [interp_tick_bind tgA prepared.2 model _ _ Q start hK, costRestX_eq]
  have hrunA : ¬keygenCost ≤ Q → run = pure ((none, [], [], []), start) := fun hK => by
    rw [hrun]
    unfold costGameX
    exact interp_tick_bind_abort tgA prepared.2 model _ _ Q start hK
  -- pointwise split and summation
  refine le_trans (stopped_le_interp_above hb adversary Q hQ keyOutput fixed highs remaining prepared
    hprepared tgA known hk) ?_
  change Pr{let r ← run >>= fun result => (fun table => (table, result)) <$> completion result.2.known}[_] ≤ _
  have hstep : ∀ out, Pr{let r ← run}[r = out] *
      Pr{let r ←
        (fun table => (table, out)) <$> completion out.2.known}[CorrectGuess r.1 r.2.2 ∨
          PairHit model r.1 r.2.2 ∨ badAValid keyOutput fixed highs remaining prepared.1 r.1
          (((r.2.1.1, r.2.1.2.1), r.2.1.2.2.1), r.2.2.cache)] ≤
      Pr{let r ← run}[r = out] * (((endValue pay out.2 + finalValue param data tgA prepared.2 [] out) +
        finalA4 K data.root out.1.1 out.1.2.1 out.2) +
        Pr{let T ← completion out.2.known}[PairHit model T out.2]) := by
    intro out
    by_cases hout : out ∈ support run
    · refine mul_le_mul_right ?_ _
      rw [prEvent_map]
      set E4 : (Coordinate → Digest) → Prop := fun T => ∃ outcome, out.1.1 = some outcome ∧
        SigningTranscript.Valid outcome.2.1 ∧ A4ev K data.root T out.2 outcome out.1.2.1 with hE4
      have hE4le : Pr{let T ← completion out.2.known}[E4 T] ≤ finalA4 K data.root out.1.1 out.1.2.1 out.2 := by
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
      have hthree : Pr{let T ← completion out.2.known}[CorrectGuess T out.2 ∨ PairHit model T out.2 ∨
            badAValid keyOutput fixed highs remaining prepared.1 T
              (((out.1.1, out.1.2.1), out.1.2.2.1), out.2.cache)] ≤
          Pr{let T ← completion out.2.known}[(CorrectGuess T out.2 ∨
            badAValid keyOutput fixed highs remaining prepared.1 T
              (((out.1.1, out.1.2.1), out.1.2.2.1), out.2.cache)) ∨ PairHit model T out.2] :=
        prEvent_mono_of_support _ _ _ fun T _ h => by
          rcases h with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
      refine le_trans hthree (le_trans (prEvent_or_le _ _ _) (add_le_add ?_ le_rfl))
      calc Pr{let T ← completion out.2.known}[_]
          ≤ Pr{let T ← completion out.2.known}[pay T out.2 = 1 ∨ (E4 T ∨ finalValue param data tgA prepared.2 [] out = 1)] := by
            refine prEvent_mono_of_support _ _ _ fun T hT h => ?_
            have hTe : tableExtending out.2.known T = T := by
              unfold completion at hT
              rw [support_map] at hT
              obtain ⟨t, _, rfl⟩ := hT
              funext c
              simp only [tableExtending]
              cases out.2.known c <;> rfl
            rcases small_pointwiseF keyOutput fixed highs remaining prepared hprepared known hk (ρ 0) adversary Q
              out hout T hTe h with h1 | h2 | h3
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
  have hsplit : ∑' out, Pr{let r ← run}[r = out] * (((endValue pay out.2 + finalValue param data tgA prepared.2 [] out) +
        finalA4 K data.root out.1.1 out.1.2.1 out.2) +
        Pr{let T ← completion out.2.known}[PairHit model T out.2]) =
      ((∑' out, Pr{let r ← run}[r = out] * endValue pay out.2 +
        ∑' out, Pr{let r ← run}[r = out] * finalValue param data tgA prepared.2 [] out) +
        ∑' out, Pr{let r ← run}[r = out] * finalA4 K data.root out.1.1 out.1.2.1 out.2) +
        ∑' out, Pr{let r ← run}[r = out] * Pr{let T ← completion out.2.known}[PairHit model T out.2] := by
    rw [← tsum_add, ← tsum_add, ← tsum_add]
    refine tsum_congr fun out => ?_
    ring
  rw [hsplit]
  -- the pair rows: a query at the canonical input of a pair row with hidden leaf values
  have hpairHit : ∑' out, Pr{let r ← run}[r = out] *
      Pr{let T ← completion out.2.known}[PairHit model T out.2] ≤ (x : ℝ≥0∞) * ν * ν := by
    exact pairGuess_costGame tgA prepared.2 model param data param candidateActive (pairLabel remaining)
      (sampleModel_parse keyOutput highs (remaining := remaining)) hMi hMo
      (sampleModel_pair keyOutput highs remaining) (fun y hy => (plain_msg keyOutput highs y hy).2)
      (fun index lay budget s hs out hout =>
        layerSearch_state keyOutput fixed highs remaining prepared hprepared tgA index lay budget s hs out hout)
      verifierHashCalls (fun forgery => verify_hashBound _ _ _) (internalize adversary) a x hownM hx known
      (forsPaired_start_above prepared.2 fixed prepared.1 known hk)
      (prepared_not_pair keyOutput fixed highs remaining prepared hprepared) Q
  refine add_le_add ?_ hpairHit
  set Ev := ∑' out, Pr{let r ← run}[r = out] * endValue pay out.2 with hEv
  set Efin := ∑' out, Pr{let r ← run}[r = out] * finalValue param data tgA prepared.2 [] out with hEfin
  set EA4 := ∑' out, Pr{let r ← run}[r = out] * finalA4 K data.root out.1.1 out.1.2.1 out.2 with hEA4
  set cov : ℝ≥0∞ := (x : ℝ≥0∞) * (ENNReal.ofReal (B : ℝ) + φ) + signatureLimit * φ with hcov
  set lm : ℝ≥0∞ := lam Lmax 0 x with hlm
  set nearM : ℝ≥0∞ := ν * ∑ j ∈ Finset.range x, κE j * min 1 ((j : ℝ≥0∞) * (ENNReal.ofReal (c : ℝ) + rateS + ν))
    with hnearM
  set nearF : ℝ≥0∞ := ((x : ℝ≥0∞) * ν) * (x * φ + signatureLimit * φ) with hnearF
  by_cases hKQ : keygenCost ≤ Q
  · -- the payments of the paid queries at the three rates
    set PL := payAdv tgA prepared.2 model (fun z _ y => wLin tgA.digest IsF ρ (.inl y) (z + 1)) param data
      finish M x (Q - keygenCost) start with hPL
    set PP := payAdv tgA prepared.2 model (fun _ _ y => if tgA.digest y then (1 : ℝ≥0∞) else 0) param data
      finish M x (Q - keygenCost) start with hPP
    set PA := payAdv tgA prepared.2 model (fun z _ y => wA4 K κE payB (.inl y) (z + 1)) param data
      finish M x (Q - keygenCost) start with hPA
    -- the graded linear potential with its payments
    have hA3 : Ev + PL ≤ ENNReal.ofReal ((∑ j ∈ Finset.range x, ρ j) / 2 ^ digestBits) := by
      rw [hEv, hrunK hKQ, OracleComp.tsum_prEvent_map_mul]
      exact smallRoute_potentialL keyOutput fixed highs remaining prepared known hprepared hk tgA rfl ρ hρ0 x hN
        verifierHashCalls (fun forgery => verify_hashBound _ _ _) M [] a hownM hx (Q - keygenCost)
    -- the cover potential
    have hcover : Efin ≤ (cov + lm) + b0 * PP := by
      rw [hEfin, hrunK hKQ, OracleComp.tsum_prEvent_map_mul]
      have hgood := goodO_advProg param data wbar b0 Fset x Lmax tgA prepared.2 model
        hparse hdigest (fun p call => hmsg _ (msgInput_digestInput param data.root p.1 p.2 call))
        hfail hfair hQO verifierHashCalls verify_hashBound M [] a x hownM hx hnr' (Q - keygenCost) start [] [] 0 []
        (start_prepared prepared.2 known) (start_pinv param data prepared.2 hclean known)
        (start_minv param data prepared.2 hclean known)
        (fun _ _ _ h => by cases h) (countInvOwn_start prepared.2 hclean known x)
      have hval : startExcessO wbar b0 x ≤ ENNReal.ofReal (B : ℝ) := hval
      have hpot : potO param data wbar b0 Fset tgA prepared.2 Lmax start [] [] [] 0 x ≤ cov + lm := by
        refine le_trans (potO_start_le param data wbar b0 Fset tgA prepared.2 Lmax start x) ?_
        exact add_le_add (add_le_add (mul_le_mul_right (add_le_add hval le_rfl) _) le_rfl) le_rfl
      exact le_trans (le_trans (le_of_eq (tsum_congr fun out => rfl)) hgood) (add_le_add hpot le_rfl)
    -- the contact bound A4
    have hA4 : EA4 ≤ (nearM + nearF) + lm + PA := by
      rw [hEA4, hrunK hKQ, OracleComp.tsum_prEvent_map_mul]
      have hinv := inv_start keyOutput fixed highs remaining prepared known (ρ 0) hk
      have hbd := a4F_bound K data wbar κE Fset model hMp hMi hMo hparse hmsg hclean hfail x hfair hQO
        (payB := payB) (fun y => arm_splitF (κ y)) M hnr' a hownM hx known hinv (Q - keygenCost)
      refine le_trans (le_trans (le_of_eq (tsum_congr fun out => rfl)) hbd) ?_
      refine add_le_add (add_le_add ?_ le_rfl) le_rfl
      have hsum := start_sum_leW hfair.le_one x φ _ hnear κE (fun j => ENNReal.ofReal_le_one.2 (hκ1 j))
      refine le_trans (mul_le_mul_right hsum _) (le_of_eq ?_)
      rw [hnearM, hnearF]
      ring
    -- every paid query pays the contact potential and the cover baseline out of the graded payments
    have hentry : ∀ z (s : State) (y : HashInput), z ≤ x →
        wA4 K κE payB (.inl y) (z + 1) + b0 * (if tgA.digest y then (1 : ℝ≥0∞) else 0) ≤
          wLin tgA.digest IsF ρ (.inl y) (z + 1) := by
      intro z _ y hz
      simp only [wA4, wLin, Nat.add_sub_cancel]
      by_cases hF : IsFleafIn K.p y
      · have hnd : ¬IsMsgInput y := by
          obtain ⟨f, rfl⟩ := hF
          exact fun hd => msg_ne_fleaf hd rfl
        have hnd' : ¬tgA.digest y := hnd
        have hF' : IsF y := hF
        simp only [hF, hF', hnd, hnd', ite_true, ite_false, add_zero, zero_add, mul_zero]
        have h := arm_paysF (ρ z) 0 (κ z) (hκ1 _) (by simpa using hκ _ hz)
        rw [payment_eq, sub_zero] at h
        exact h
      · have hF' : ¬IsF y := hF
        by_cases hd : IsMsgInput y
        · have hd' : tgA.digest y := hd
          simp only [hF, hF', hd, hd', ite_true, ite_false, add_zero, zero_add, mul_one]
          rw [hb0, payment_eq, ← mul_add]
          exact mul_le_mul_right (hdrop _ hz) _
        · have hd' : ¬tgA.digest y := hd
          simp [hF, hF', hd, hd']
    have hcomb : PA + b0 * PP ≤ PL :=
      payAdv_comb tgA prepared.2 model b0 _ _ _ param data finish M x hentry (Q - keygenCost) start
    calc (Ev + Efin) + EA4
        ≤ (Ev + ((cov + lm) + b0 * PP)) + ((nearM + nearF) + lm + PA) :=
          add_le_add (add_le_add le_rfl hcover) hA4
      _ = (Ev + (PA + b0 * PP)) + cov + (nearM + nearF) + 2 * lm := by ring
      _ ≤ (Ev + PL) + cov + (nearM + nearF) + 2 * lm := by gcongr
      _ ≤ _ := by gcongr
  · -- the aborted run: no forgery, only the start value of the linear potential
    have hEv0 : Ev ≤ ENNReal.ofReal ((∑ j ∈ Finset.range x, ρ j) / 2 ^ digestBits) := by
      rw [hEv, hrunA hKQ, OracleComp.tsum_prEvent_pure_mul]
      have h0 := K.endValue_le start 0
      refine h0.trans (le_of_eq_of_le (pot_start K known (hρ0 0) 0) ?_)
      simp
    have hEfin0 : Efin = 0 := by
      rw [hEfin, hrunA hKQ, OracleComp.tsum_prEvent_pure_mul]
      rfl
    have hEA40 : EA4 = 0 := by
      rw [hEA4, hrunA hKQ, OracleComp.tsum_prEvent_pure_mul]
      rfl
    rw [hEfin0, hEA40, add_zero, add_zero]
    refine hEv0.trans ?_
    rw [add_assoc, add_assoc]
    exact le_self_add

end SampleL

section Close

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option maxRecDepth 100000 in
/-- The seed-free experiment at the adversary's own count: the average of `sample_boundL` over the samples;
the last term, `x ν²`, is the price of the pair rows. -/
theorem small_seedFree_boundL (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ) (hown : adversary.OwnBound a) (hx : a + verifierHashCalls ≤ x)
    (ρ : ℕ → ℝ) (hρ0 : ∀ j, 0 ≤ ρ j)
    (hN : ∀ y < x, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
    (ρc : ℝ) (κ : ℕ → ℝ) (hκ0 : ∀ j, 0 ≤ κ j) (hκ1 : ∀ j, κ j ≤ 1)
    (hκ : ∀ y ≤ x, 2 - ρ y +
      2 * (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ κ y)
    (hdrop : ∀ y ≤ x, dropK (fun j => ENNReal.ofReal (κ j)) y + ENNReal.ofReal ρc ≤ ENNReal.ofReal (ρ y))
    (B cN : ℚ)
    (hfair : x + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf x + (2 * H0.scanM - 1) ≤ 2 ^ digestBits)
    (hval : startExcessO (H0.wbarOf x) (ENNReal.ofReal (ρc / 2 ^ digestBits)) x ≤ ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf x) x ≤ ENNReal.ofReal (cN : ℝ)) :
    Pr{let r ← seedFreeExperiment (internalize adversary) Q}[Win r] ≤
      (smallMainL ρ κ x B cN + 2 * lam (H0.LmaxOf x) 0 x) + smallFailF x * expectedFail +
        (x : ℝ≥0∞) * ν * ν := by
  refine le_trans (seedFree_le_stopped adversary Q aboveList) (le_trans ?_ (le_of_eq (add_right_comm _ _ _)))
  set A := smallMainL ρ κ x B cN + 2 * lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν with hA
  set C := smallFailF x with hC
  have hsample : ∀ keyOutput fixed highs remaining prepared,
      prepared ∈ support (preparation keyOutput fixed highs remaining) →
      ∀ known ∈ support (exposeR (aboveList prepared.1)
        (knownOf fixed)),
      Pr{let r ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
          (erase (trace (richProgram (internalize adversary) Q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining)))) known prepared.2}[(HiddenReveal.StopOr RichWin) r] ≤
        A + C * failMass (failSet prepared.1) := by
    intro keyOutput fixed highs remaining prepared hprepared known hk
    refine le_trans (sample_boundL hb adversary hnr Q hQ a x hown hx keyOutput fixed highs remaining
      prepared hprepared known hk ρ hρ0 hN ρc κ hκ0 hκ1 hκ hdrop B cN hfair hval hnear) (le_of_eq ?_)
    rw [hA, hC]
    unfold smallMainL smallFailF
    ring
  simp only [OracleComp.prEvent_bind_eq_tsum]
  refine le_trans (tsum_bound_le _ _ A C (fun keyOutput => ∑' fixed, Pr{let r ← ($ᵗ HiddenGraph.Table :
    ProbComp HiddenGraph.Table)}[r = fixed] *
    ∑' highs, Pr{let r ← ($ᵗ CoordinateHighs : ProbComp CoordinateHighs)}[r = highs] *
    ∑' remaining, Pr{let r ← ($ᵗ RemainingOutputs : ProbComp RemainingOutputs)}[r = remaining] *
    ∑' prepared, Pr{let r ← preparation keyOutput fixed highs remaining}[r = prepared] *
      failMass (failSet prepared.1)) fun keyOutput _ => ?_) le_rfl
  refine tsum_bound_le _ _ A C _ fun fixed _ => ?_
  refine tsum_bound_le _ _ A C _ fun highs _ => ?_
  refine tsum_bound_le _ _ A C _ fun remaining _ => ?_
  refine tsum_bound_le _ _ A C _ fun prepared hprepared => ?_
  refine le_trans (tsum_bound_le _ _ A C (fun _ => failMass (failSet prepared.1))
    fun known hk => hsample keyOutput fixed highs remaining prepared hprepared known hk) ?_
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

end Close

end leanSphincs.Security.ForsPotential
