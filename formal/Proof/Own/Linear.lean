module

public import Proof.SmallBudget.Linear.Level
public import Proof.Own.Pay
public import Proof.Own.SignFlat

@[expose] public section

/-! The graded linear potential of the small-budget route at the adversary's own count. The potential is read at
a level that only the paid queries lower: those of the adversary and of the final verification. A signing call
keeps the level and does not raise the potential: its message-digest queries are of no WOTS or FORS shape and
of no first-order kind, its encoding searches replay the prepared ones, and a reveal keeps the potential in
expectation. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : M.incoming = Address.inputCoordinate)

include hMp in
/-- A message-digest query does not raise the potential at a fixed level: cached, it changes nothing; fresh,
its input is of no WOTS or FORS shape and of no first-order kind. -/
theorem digest_flat (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none) (y : ℕ) {x : HashInput}
    (hd : ForsSigner.IsMsgInput x) (s : St) (hinv : K.Inv s) :
    ∑' r, Pr{let z ← ordinaryStep M x s.known s}[z = r] * K.pot y r.2 ≤ K.pot y s := by
  have hp : M.parse x = none := by
    rw [hMp]
    exact parse_msg_none _ _ x hd
  rw [← costStep_ordinary, costStep_inl, lazyStep_unparsed M x s hp]
  rcases unparsedStep_cases M x s.known s with hstep | ⟨answer, hstep⟩
  swap
  · rw [hstep, OracleComp.tsum_prEvent_pure_mul]
  rw [hstep]
  cases hc : s.cache x with
  | some u => rw [readOutside_cached x s u hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      have hi := initial_none_of_fresh K.initial s hinv.prepared x hc
      have h := K.step_other y hc hi (fun l _ => ⟨fun i h => ?_, fun i v h => ?_⟩)
        (fun l msg ctr _ hm h => msg_ne_enc hd hm h) (fun f h => msg_ne_fleaf hd h)
      · rwa [K.kindUnit_none (hmsg x hd), mul_zero, add_zero] at h
      · obtain ⟨st, pay, -, h⟩ := h
        exact msg_ne_chain hd h
      · obtain ⟨st, -, h⟩ := h
        exact msg_ne_chain hd h

variable (tg' : Targeting HashInput HashOutput Coordinate) (hdig : tg'.digest = ForsSigner.IsMsgInput)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  {ρ : ℕ → ℝ} (hρ : ∀ j, 0 ≤ ρ j) {total : ℕ}
  (hN : ∀ y < total, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
  (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
  (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none)

include hMp hMi hdig hρ hN hsec hmsg in
/-- A paid query met with `y` units left takes the level to `y - 1` and pays `wLin`. -/
theorem paid_step (x : HashInput) (y : ℕ) (hy : 1 ≤ y) (s : St) (hinv : K.Inv s) :
    ∑' r, Pr{let z ← ordinaryStep M x s.known s}[z = r] * K.potL ρ total (y - 1) r.2 +
      wLin tg'.digest (IsFleafIn K.p) ρ (.inl x) (y - 1 + 1) ≤ K.potL ρ total y s := by
  have h := K.stepL M hMp hMi tg' hdig hρ hN hsec hmsg (.inl (.inr (.inl x))) y s hinv hy
  rw [costStep_ordinary] at h
  have h' : ∑' r, Pr{let z ← ordinaryStep M x s.known s}[z = r] * K.potL ρ total (y - 1) r.2 +
      (wLin tg'.digest (IsFleafIn K.p) ρ (.inl x) y + 0) ≤ K.potL ρ total y s := h
  rw [add_zero] at h'
  rw [Nat.sub_add_cancel hy]
  exact h'

include hMp hMi hdig hρ hN hsec hmsg in
/-- A paid query of a cost program from the level `y`, the rest of the program being bounded from the level
`y - 1`. -/
theorem paid_query (x : HashInput) (y : ℕ) (hy : 1 ≤ y) (s : St) (hinv : K.Inv s) (budget : ℕ) {β : Type}
    (next : HashOutput → OracleComp CostSpec β) (E : HashOutput → ForsPotential.PayFn)
    (hnext : ∀ r ∈ support (ordinaryStep M x s.known s), K.Inv r.2 →
      ∑' out, Pr{let z ← interp tg' initial M (next r.1) (budget - 1) r.2}[z = out] * endValue K.payoff out.2 +
        E r.1 (budget - 1) r.2 ≤ K.potL ρ total (y - 1) r.2) :
    ∑' out, Pr{let z ← (interp tg' initial M
        (liftM (CostSpec.query (.inl (.inr (.inl x)))) >>= next) budget s)}[z = out] * endValue K.payoff out.2 +
      ForsPotential.payQuery M (fun _ => wLin tg'.digest (IsFleafIn K.p) ρ (.inl x) (y - 1 + 1)) x E budget s ≤
        K.potL ρ total y s := by
  rw [interp_ordinary]
  simp only [ForsPotential.payQuery]
  split_ifs with hbud
  · rw [OracleComp.tsum_prEvent_bind_mul]
    set pay := wLin tg'.digest (IsFleafIn K.p) ρ (.inl x) (y - 1 + 1) with hpay
    calc _ = ∑' r, Pr{let z ← ordinaryStep M x s.known s}[z = r] *
            (∑' out, Pr{let z ← interp tg' initial M (next r.1) (budget - 1) r.2}[z = out] *
              endValue K.payoff out.2 + E r.1 (budget - 1) r.2) + pay := by
          rw [add_comm pay, ← add_assoc]
          congr 1
          rw [← tsum_add]
          refine tsum_congr fun r => ?_
          rw [OracleComp.tsum_prEvent_map_mul, mul_add]
      _ ≤ ∑' r, Pr{let z ← ordinaryStep M x s.known s}[z = r] * K.potL ρ total (y - 1) r.2 + pay := by
          refine add_le_add (tsum_le_tsum fun r => ?_) le_rfl
          by_cases hr : r ∈ support (ordinaryStep M x s.known s)
          · refine mul_le_mul_right (hnext r hr ?_) _
            rw [← costStep_ordinary] at hr
            exact K.inv_step M hMp hMi (.inl (.inr (.inl x))) s hinv r hr
          · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
      _ ≤ _ := K.paid_step M hMp hMi tg' hdig hρ hN hsec hmsg x y hy s hinv
  · rw [OracleComp.tsum_prEvent_pure_mul, add_zero]
    exact K.endValue_le_potL ρ total y s

include hMp hMi hdig hρ hN hsec hmsg in
/-- A lifted hash computation of at most `n` queries, all paid, from a level `y ≥ n`, at the end of a run. -/
theorem hash_potL {α β : Type} (g : α → β) (c : OracleComp HashSpec α) :
    ∀ (n y budget : ℕ) (s : St), HashBound c n → n ≤ y → K.Inv s →
      ∑' out, Pr{let z ← (interp tg' initial M
          ((liftM c : OracleComp CostSpec α) >>= fun v => pure (g v)) budget s)}[z = out] *
            endValue K.payoff out.2 +
        ForsPotential.payHash M (fun z _ x => wLin tg'.digest (IsFleafIn K.p) ρ (.inl x) (z + 1)) c
          (fun _ _ _ _ => 0) y budget s ≤ K.potL ρ total y s := by
  induction c using OracleComp.inductionOn with
  | pure a =>
      intro n y budget s _ _ hinv
      rw [liftM_pure, pure_bind, interp_pure, OracleComp.tsum_prEvent_pure_mul, ForsPotential.payHash_pure]
      simp only [add_zero]
      exact K.endValue_le_potL ρ total y s
  | query_bind x next ih =>
      intro n y budget s hb hn hinv
      obtain ⟨hn1, hnext⟩ := (hashBound_query_bind x next n).1 hb
      rw [ForsPotential.payHash_query_bind, liftM_bind, bind_assoc]
      exact K.paid_query M hMp hMi tg' hdig initial hρ hN hsec hmsg x y (hn1.trans hn) s hinv budget
        (fun u => (liftM (next u) : OracleComp CostSpec α) >>= fun v => pure (g v)) _
        fun r _ hinvr => ih r.1 (n - 1) (y - 1) (budget - 1) r.2 (hnext r.1) (by omega) hinvr

variable (parameter : PublicParameter) (data : PublicData)

include hMp hMi hdig hρ hN hsec hmsg in
/-- The game of an adversary at its own count: from a level `y` that covers its own queries and those of the
verification, the expected payoff and the payments of the paid queries are at most the potential at the level
`y`, for every interpreter budget, provided a signing call does not raise the potential at a fixed level. -/
theorem adv_potL
    (hsign : ∀ y m, Flat tg' initial M K.Inv (K.potL ρ total y) (signCostSource parameter data m))
    (vh : ℕ) (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify
      (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature : OracleComp HashSpec Bool) vh)
    (Mx : OracleComp (OracleWorld + SigningSpec) SignedMessage) :
    ∀ (L : QueryLog SigningSpec) (a y budget : ℕ) (s : St), OwnBound Mx a → a + vh ≤ y → K.Inv s →
      ∑' out, Pr{let z ← interp tg' initial M (ForsPotential.advProg parameter data Mx L) budget s}[z = out] *
          endValue K.payoff out.2 +
        ForsPotential.payAdv tg' initial M
          (fun z _ x => wLin tg'.digest (IsFleafIn K.p) ρ (.inl x) (z + 1)) parameter data
          (fun forgery => Concrete.verify ⟨data.root, parameter⟩ forgery.message forgery.signature)
          Mx y budget s ≤ K.potL ρ total y s := by
  induction Mx using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y budget s _ hy hinv
      rw [ForsPotential.advProg_pure, ForsPotential.payAdv_pure]
      exact K.hash_potL M hMp hMi tg' hdig initial hρ hN hsec hmsg
        (fun verified => (forgery, L, verified)) _ vh y budget s (hverify forgery) (by omega) hinv
  | query_bind input next ih =>
      intro L a y budget s hM hy hinv
      rcases input with (draw | x) | m
      · rw [ForsPotential.advProg_draw, ForsPotential.payAdv_draw, interp_draw,
          OracleComp.tsum_prEvent_bind_mul]
        simp only [ForsPotential.payDraw]
        rw [← tsum_add]
        calc _ = ∑' v, Pr{let z ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[z = v] *
              (∑' out, Pr{let z ← (interp tg' initial M (ForsPotential.advProg parameter data (next v) L)
                  budget s)}[z = out] * endValue K.payoff out.2 +
                ForsPotential.payAdv tg' initial M
                  (fun z _ x => wLin tg'.digest (IsFleafIn K.p) ρ (.inl x) (z + 1)) parameter data
                  (fun forgery => Concrete.verify ⟨data.root, parameter⟩ forgery.message forgery.signature)
                  (next v) y budget s) := tsum_congr fun v => (mul_add _ _ _).symm
          _ ≤ ∑' v, Pr{let z ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[z = v] *
              K.potL ρ total y s :=
            tsum_le_tsum fun v => mul_le_mul_right
              (ih v L a y budget s ((ownBound_draw draw next a).1 hM v) hy hinv) _
          _ ≤ _ := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
      · obtain ⟨ha, hnext⟩ := (ownBound_hash x next a).1 hM
        rw [ForsPotential.advProg_hash, ForsPotential.payAdv_hash]
        exact K.paid_query M hMp hMi tg' hdig initial hρ hN hsec hmsg x y (by omega) s hinv budget _ _
          fun r _ hinvr => ih r.1 L (a - 1) (y - 1) (budget - 1) r.2 (hnext r.1) (by omega) hinvr
      · rw [ForsPotential.advProg_sign, ForsPotential.payAdv_sign, interp_bind,
          OracleComp.tsum_prEvent_bind_mul]
        simp only [ForsPotential.paySign]
        rw [← tsum_add]
        refine le_trans (tsum_le_tsum fun o => ?_) (hsign y m budget s hinv)
        rw [← mul_add]
        by_cases ho : o ∈ support (interp tg' initial M (signCostSource parameter data m) budget s)
        · refine mul_le_mul_right ?_ _
          have hso := interp_inv tg' initial M K.Inv (fun input s hs => K.inv_step M hMp hMi input s hs) _
            budget s hinv o ho
          obtain ⟨⟨result, reveals, entries, touches⟩, state'⟩ := o
          cases result with
          | none =>
              simp only [interpThen, Option.elim]
              rw [OracleComp.tsum_prEvent_pure_mul, add_zero]
              exact K.endValue_le_potL ρ total y state'
          | some r =>
              simp only [interpThen, Option.elim]
              rw [OracleComp.tsum_prEvent_map_mul]
              have hown : OwnBound (next r) a := (ownBound_sign m next a).1 hM r
              have hih := ih r (L ++ [⟨m, r⟩]) a y (budget - traceCost entries) state' hown hy hso
              exact hih
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho, zero_mul, zero_mul]

end Model

end Ctx

section Sample

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (known : Knowledge Coordinate)

/-- A signing call at a fixed level of the graded potential of a sample: for every interpreter budget, every
level and every state of the invariant, the expected potential after the call, ended or aborted, is at most
the potential before it. -/
theorem sign_potL (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate) (ρ : ℕ → ℝ) (total y : ℕ) (m : Message) :
    Flat tg prepared.2 (sampleModel keyOutput highs remaining)
      (ctxA keyOutput fixed highs remaining prepared known (ρ 0)).Inv
      ((ctxA keyOutput fixed highs remaining prepared known (ρ 0)).potL ρ total y)
      (signCostSource (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) m) := by
  set K := ctxA keyOutput fixed highs remaining prepared known (ρ 0) with hK
  have hMp : (sampleModel keyOutput highs remaining).parse = HiddenGraph.parse K.p (candidateActive) :=
    sampleModel_parse keyOutput highs (remaining := remaining)
  have hMi := sampleModel_incoming keyOutput highs (remaining := remaining)
  by_cases hy : y ≤ total
  · have hpot : K.potL ρ total y = (K.withRho (avgR ρ y)).pot y := by
      funext s
      unfold Ctx.potL
      rw [ite_eq_left hy]
    rw [hpot]
    exact ForsPotential.flat_sign_sample keyOutput fixed highs remaining prepared hprepared tg
      (fun input s hs => K.inv_step (sampleModel keyOutput highs remaining) hMp hMi input s hs)
      (fun s hs => hs.prepared)
      (fun x hx s hs => (K.withRho (avgR ρ y)).digest_flat (sampleModel keyOutput highs remaining) hMp
        (ctxA_msg keyOutput fixed highs remaining prepared known (ρ 0)) y hx s (hs.withRho _))
      (fun c s _ => (K.withRho (avgR ρ y)).sample_mean y s c) m
  · intro budget s _
    have htop : K.potL ρ total y s = ⊤ := by
      unfold Ctx.potL
      rw [ite_eq_right hy]
    rw [htop]
    exact le_top

/-- The graded linear potential on the small-budget route at the adversary's own count: for an adversary of at
most `a` own hash queries and a verification of at most `vh`, with `a + vh ≤ total`, and for every interpreter
budget, the expected payoff and the payments `wLin` of the paid queries are at most `Σ_{y < total} ρ_y / 2^D`.
The signer's queries are not paid. -/
theorem smallRoute_potentialL
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (hknown : known ∈ support (exposeR (aboveList prepared.1) (knownOf fixed)))
    (tg : Targeting HashInput HashOutput Coordinate) (hdigest : tg.digest = ForsSigner.IsMsgInput)
    (ρ : ℕ → ℝ) (hρ : ∀ j, 0 ≤ ρ j) (total : ℕ)
    (hN : ∀ y < total, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
    (vh : ℕ) (hverify : ∀ forgery : SignedMessage, HashBound (Concrete.verify
      (⟨(sampleData keyOutput fixed highs remaining).root, truncateHash keyOutput⟩ : PublicKey)
      forgery.message forgery.signature : OracleComp HashSpec Bool) vh)
    (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a : ℕ)
    (hM : OwnBound M a) (hy : a + vh ≤ total) (budget : ℕ) :
    ∑' out, Pr{let x ← (interp tg prepared.2 (sampleModel keyOutput highs remaining)
          (ForsPotential.advProg (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) M L)
          budget (DebtState.start prepared.2 known))}[x = out] *
        endValue (payoffA keyOutput fixed highs remaining prepared known (ρ 0)) out.2 +
      ForsPotential.payAdv tg prepared.2 (sampleModel keyOutput highs remaining)
        (fun z _ x => wLin tg.digest (IsFleafIn (truncateHash keyOutput)) ρ (.inl x) (z + 1))
        (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
        (fun forgery => Concrete.verify
          ⟨(sampleData keyOutput fixed highs remaining).root, truncateHash keyOutput⟩
          forgery.message forgery.signature) M total budget (DebtState.start prepared.2 known) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range total, ρ j) / 2 ^ digestBits) := by
  set K := ctxA keyOutput fixed highs remaining prepared known (ρ 0) with hK
  have hMp : (sampleModel keyOutput highs remaining).parse = HiddenGraph.parse K.p (candidateActive) :=
    sampleModel_parse keyOutput highs (remaining := remaining)
  have hMi := sampleModel_incoming keyOutput highs (remaining := remaining)
  have h := K.adv_potL (sampleModel keyOutput highs remaining) hMp hMi tg hdigest prepared.2 hρ hN
    (ctxA_sec keyOutput fixed highs remaining prepared known (ρ 0))
    (ctxA_msg keyOutput fixed highs remaining prepared known (ρ 0))
    (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
    (fun y m => sign_potL keyOutput fixed highs remaining prepared known hprepared tg ρ total y m)
    vh hverify M L a total budget (DebtState.start prepared.2 known) hM hy
    (inv_start keyOutput fixed highs remaining prepared known (ρ 0) hknown)
  refine h.trans (le_of_eq ?_)
  unfold Ctx.potL
  rw [ite_eq_left le_rfl]
  have hs := pot_start (K.withRho (avgR ρ total)) known (avgR_nonneg hρ total) total
  rw [Ctx.withRho_rho, mul_comm, avgR_mul] at hs
  exact hs

end Sample

end leanSphincs.Security.PotentialA
