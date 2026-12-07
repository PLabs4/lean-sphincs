module

public import leanSphincs.Proof.SmallBudget.Linear.Run
public import leanSphincs.Proof.SmallBudget.Linear.Start

@[expose] public section

/-! The linear potential of the small-budget route pays, besides the digest baseline, a fixed
amount at every FORS leaf query (the hash of a FORS secret). A FORS leaf query, fresh or cached, at
a known or an unknown secret, costs the potential at most `2^-D` (a guess, or the contact weight of
a fresh query without guess record; a recorded contact is not paid by this potential), while the
rate decreases by at least `ρ 2^-D`. So each FORS leaf query leaves `(ρ - 1) 2^-D`, which the
potential pays out.

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]


/-- The FORS leaf inputs of a public parameter: hashes of a FORS secret. -/
def IsFleafIn (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ f : PotentialA.FIn, input = f.input parameter

end leanSphincs.Security.HiddenBridge

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-- The slack of one FORS leaf query: `1 + (ρ - 1) ≤ ρ`. -/
theorem arith_fleaf {ρf ρ x : ℝ} (hN : NumericS ρf ρ x) : 1 + ENNReal.ofReal (ρ - 1) ≤ ENNReal.ofReal ρ := by
  have hd : 0 ≤ ρ - 1 := by linarith [hN.low]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hd]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))


namespace Ctx

variable (K : Ctx)

section Arith

variable {ρf xr : ℝ} (hN : NumericS ρf K.ρ xr)
include hN

theorem one_add_slack_le_rate (s : St) : 1 + ENNReal.ofReal (K.ρ - 1) ≤ K.rate s :=
  (arith_fleaf hN).trans (K.rate_ge_rho hN s)

/-- **A fresh FORS leaf query leaves the slack.** -/
theorem arithFF (s : St) {f : FIn} {g : ℝ≥0∞} (hg : g ≤ 1) (hrec : g = 0 ∨ Recd s f) :
    g + (if Recd s f then 0 else 1) + ENNReal.ofReal (K.ρ - 1) ≤ K.rate s := by
  have hle : g + (if Recd s f then 0 else 1) ≤ 1 := by
    by_cases hr : Recd s f
    · rw [ite_eq_left hr, add_zero]
      exact hg
    · rw [hrec.resolve_right hr, ite_eq_right hr, zero_add]
  exact (add_le_add hle le_rfl).trans (K.one_add_slack_le_rate hN s)

end Arith

/-! ### FORS leaf queries leave the slack -/

section Fresh

variable {σ xr : ℝ} (hN : NumericS K.ρ σ xr) (y' : ℕ)
  (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)

include hN in
/-- A fresh FORS leaf query pays its guess and the slack. -/
theorem fresh_fleafF {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) {f : FIn}
    (hxF : x = f.input K.p) (hk : K.tg.kind x = .none) {g : ℝ≥0∞} (hg : g ≤ 1) (hrec : g = 0 ∨ Recd s f) :
    ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * g + ν * ENNReal.ofReal (σ - 1) ≤
      K.pot y' s + ν * (K.withRho σ).rate s := by
  have hi := initial_none_of_fresh K.initial s hinv.prepared x hx
  have h := K.step_fleaf y' hx hi hxF hk
  have ha := (K.withRho σ).arithFF hN s hg hrec
  calc ∑' r, Pr{let y ← readOutside x s}[y = r] * K.pot y' r.2 + ν * g + ν * ENNReal.ofReal (σ - 1)
      ≤ K.pot y' s + ν * (if Recd s f then 0 else 1) + ν * g + ν * ENNReal.ofReal (σ - 1) :=
        add_le_add (add_le_add h le_rfl) le_rfl
    _ = K.pot y' s + ν * (g + (if Recd s f then 0 else 1) + ENNReal.ofReal (σ - 1)) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ha bot_le)

include hN hsec in
/-- **A guess at a fresh FORS leaf query** pays the guess, the answer and the slack. -/
theorem guess_freshF {s : St} (hinv : K.Inv s) {x : HashInput} (hx : s.cache x = none) (q : Address × Digest)
    (hp : HiddenGraph.parse K.p (candidateActive) x = some q) (hk : s.known q.1.inputCoordinate = none)
    (hF : IsFleafIn K.p x) :
    ∑' r, Pr{let y ← readOutside x (s.record (q.1.inputCoordinate, q.2))}[y = r] * K.pot y' r.2 +
      ν * ENNReal.ofReal (σ - 1) ≤ K.pot y' s + ν * (K.withRho σ).rate s := by
  obtain ⟨rfl, -⟩ := (parse_some_iff _ _ x q).1 hp
  obtain ⟨addr, v⟩ := q
  obtain ⟨f₀, hxF⟩ := hF
  have hinv₁ := hinv.record (addr.inputCoordinate, v)
  have hx₁ : (s.record (addr.inputCoordinate, v)).cache (HiddenGraph.input K.p (addr, v)) = none := hx
  cases addr with
  | chain lay tree leaf chain step =>
      exfalso
      have hd := (domain_eq_of_input hxF trivial trivial).1
      cases hd
  | fleaf index κ leaf =>
      have hKF : ∀ f : FIn, ((Address.fleaf index κ leaf).inputCoordinate, v) = (f.inC, f.v) →
          K.FE s f → ((Address.fleaf index κ leaf).inputCoordinate, v) ∈ s.guesses := by
        intro f hg hfe
        exfalso
        obtain ⟨w, hfr⟩ := hfe
        rw [fin_eq_of_inC hg] at hfr
        have h1 := hfr.1
        change s.cache (HiddenGraph.input K.p (Address.fleaf _ _ _, _)) = some w at h1
        rw [hx] at h1
        cases h1
      have hkind := hsec _ (Or.inr ⟨index, κ, leaf, v, rfl⟩)
      rw [input_fleaf] at hx₁ ⊢
      have main := K.fresh_fleafF hN y' hinv₁ hx₁ rfl hkind le_rfl (Or.inr List.mem_cons_self)
      have hrec := K.pot_record y' s ((Address.fleaf index κ leaf).inputCoordinate, v) hk hKF
      have hrate := (K.withRho σ).rate_record s ((Address.fleaf index κ leaf).inputCoordinate, v)
      rw [mul_one] at main
      refine (ENNReal.add_le_add_iff_right ν_ne_top).1 ?_
      calc ∑' r, Pr{let x ← (readOutside ((FIn.mk index κ leaf v).input K.p)
              (s.record ((Address.fleaf index κ leaf).inputCoordinate, v)))}[x = r] * K.pot y' r.2 +
            ν * ENNReal.ofReal (σ - 1) + ν
          = ∑' r, Pr{let x ← (readOutside ((FIn.mk index κ leaf v).input K.p)
              (s.record ((Address.fleaf index κ leaf).inputCoordinate, v)))}[x = r] * K.pot y' r.2 + ν +
            ν * ENNReal.ofReal (σ - 1) := by ring
        _ ≤ K.pot y' (s.record ((Address.fleaf index κ leaf).inputCoordinate, v)) +
              ν * (K.withRho σ).rate (s.record ((Address.fleaf index κ leaf).inputCoordinate, v)) := main
        _ ≤ K.pot y' s + ν + ν * (K.withRho σ).rate s := by rw [hrate]; exact add_le_add hrec le_rfl
        _ = _ := by ring

end Fresh

/-- **A guess at a cached FORS leaf query** pays the guess and the slack. -/
theorem guess_cachedF {σ xr : ℝ} (hN : NumericS K.ρ σ xr) (y' : ℕ) {s : St} (hinv : K.Inv s)
    {x : HashInput} {u : HashOutput} (hc : s.cache x = some u) (q : Address × Digest)
    (hp : HiddenGraph.parse K.p (candidateActive) x = some q) (hk : s.known q.1.inputCoordinate = none) :
    K.pot y' (s.record (q.1.inputCoordinate, q.2)) + ν * ENNReal.ofReal (σ - 1) ≤
      K.pot y' s + ν * (K.withRho σ).rate s := by
  obtain ⟨rfl, -⟩ := (parse_some_iff _ _ x q).1 hp
  have hKF : ∀ f : FIn, (q.1.inputCoordinate, q.2) = (f.inC, f.v) → K.FE s f →
      (q.1.inputCoordinate, q.2) ∈ s.guesses := by
    intro f hg hfe
    obtain ⟨addr, v⟩ := q
    cases addr with
    | chain lay tree' leaf' chain step =>
        have := congrArg Prod.fst hg
        cases this
    | fleaf index κ leaf =>
        obtain ⟨w, hfr⟩ := hfe
        rw [fin_eq_of_inC hg] at hfr
        exact hinv.guessed _ w _ hfr hp hk
  calc K.pot y' (s.record (q.1.inputCoordinate, q.2)) + ν * ENNReal.ofReal (σ - 1)
      ≤ K.pot y' s + ν + ν * ENNReal.ofReal (σ - 1) := add_le_add (K.pot_record y' s _ hk hKF) le_rfl
    _ = K.pot y' s + ν * (1 + ENNReal.ofReal (σ - 1)) := by ring
    _ ≤ K.pot y' s + ν * (K.withRho σ).rate s :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ((K.withRho σ).one_add_slack_le_rate hN s) bot_le)

/-- A step that keeps the state pays the slack from the rate. -/
theorem pot_same_slack {σ xr : ℝ} (hN : NumericS K.ρ σ xr) (y' : ℕ) (s : St) :
    K.pot y' s + ν * ENNReal.ofReal (σ - 1) ≤ K.pot y' s + ν * (K.withRho σ).rate s := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ bot_le)
  exact le_trans le_add_self ((K.withRho σ).one_add_slack_le_rate hN s)

/-! ### One step -/

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : M.incoming = Address.inputCoordinate) (hMo : M.outgoing = Address.outputCoordinate)

include hMp hMi in
/-- **A FORS leaf query at two rates** pays the slack `(σ - 1) 2^-D` of the rate `σ` of its unit, fresh or
cached, at a known or an unknown secret. -/
theorem stepFleafBytes {σ xr : ℝ} (hN : NumericS K.ρ σ xr) (y' : ℕ)
    (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
    (bytes : HashInput) (hF : IsFleafIn K.p bytes) (s : St) (hinv : K.Inv s) :
    ∑' r, Pr{let x ← costStep M (.inl (.inr (.inl bytes))) s}[x = r] * K.pot y' r.2 +
      ν * ENNReal.ofReal (σ - 1) ≤ K.pot y' s + ν * (K.withRho σ).rate s := by
  have hsame := K.pot_same_slack hN y' s
  obtain ⟨f, hxF⟩ := hF
  have hkF : K.tg.kind bytes = .none := hsec _ (Or.inr ⟨f.index, f.κ, f.leaf, f.v, hxF⟩)
  rw [costStep_inl]
  cases hp : M.parse bytes with
  | none =>
      rw [lazyStep_unparsed M bytes s hp]
      cases hc : s.cache bytes with
      | some u =>
          rw [readOutside_cached bytes s u hc, OracleComp.tsum_prEvent_pure_mul]
          exact hsame
      | none =>
          have h := K.fresh_fleafF hN y' hinv hc hxF hkF (g := 0) bot_le (Or.inl rfl)
          rw [mul_zero, add_zero] at h
          exact h
  | some q =>
      have hq : HiddenGraph.parse K.p (candidateActive) bytes = some q := by rw [← hMp, hp]
      cases hk : s.known (M.incoming q.1) with
      | none =>
          rw [lazyStep_guess M bytes s q hp hk, hMi]
          rw [hMi] at hk
          cases hc : s.cache bytes with
          | some u =>
              have hc' : (s.record (q.1.inputCoordinate, q.2)).cache bytes = some u := hc
              rw [readOutside_cached bytes _ u hc', OracleComp.tsum_prEvent_pure_mul]
              exact K.guess_cachedF hN y' hinv hc q hq hk
          | none => exact K.guess_freshF hN y' hsec hinv hc q hq hk ⟨f, hxF⟩
      | some canonical =>
          by_cases heq : q.2 = canonical
          · rw [lazyStep_canonical M bytes s q hp canonical hk heq, OracleComp.tsum_prEvent_map_mul]
            calc ∑' r, Pr{let x ← sampleCoordinate (M.outgoing q.1) s}[x = r] * K.pot y' r.2 +
                  ν * ENNReal.ofReal (σ - 1)
                ≤ K.pot y' s + ν * ENNReal.ofReal (σ - 1) :=
                  add_le_add (K.sample_mean y' s _) le_rfl
              _ ≤ _ := hsame
          · rw [lazyStep_other M bytes s q hp canonical hk heq]
            cases hc : s.cache bytes with
            | some u =>
                rw [readOutside_cached bytes s u hc, OracleComp.tsum_prEvent_pure_mul]
                exact hsame
            | none =>
                have h := K.fresh_fleafF hN y' hinv hc hxF hkF (g := 0) bot_le (Or.inl rfl)
                rw [mul_zero, add_zero] at h
                exact h


include hMp hMi in
/-- **A FORS leaf query** pays the slack `(ρ - 1) 2^-D`, fresh or cached, at a known or an
unknown secret. -/
theorem stepFleaf {total : ℕ} (hN : Numeric K.ρ ((total : ℝ) / 2 ^ digestBits))
    (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
    (bytes : HashInput) (hF : IsFleafIn K.p bytes) (budget : ℕ) (s : St) (hinv : K.Inv s) (hcost : 1 ≤ budget) :
    ∑' r, Pr{let x ← costStep M (.inl (.inr (.inl bytes))) s}[x = r] * K.potCap total (budget - 1) r.2 +
      ν * ENNReal.ofReal (K.ρ - 1) ≤ K.potCap total budget s := by
  unfold potCap
  by_cases hb : budget ≤ total
  swap
  · rw [ite_eq_right hb]
    exact le_top
  rw [ite_eq_left hb]
  have hpot : ∀ r : HashOutput × St,
      (if budget - 1 ≤ total then K.pot (budget - 1) r.2 else ⊤) = K.pot (budget - 1) r.2 :=
    fun r => ite_eq_left ((Nat.sub_le _ _).trans hb)
  simp only [hpot]
  obtain ⟨y', rfl⟩ : ∃ y', budget = y' + 1 := ⟨budget - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := K.stepFleafBytes M hMp hMi hN.toS y' hsec bytes hF s hinv
  rwa [withRho_self, ← pot_succ] at h

theorem digestCount_fleaf (tg' : Targeting HashInput HashOutput Coordinate)
    (hdig : tg'.digest = ForsSigner.IsMsgInput) (bytes : HashInput) (hF : IsFleafIn K.p bytes) :
    digestCount tg' (recorded (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl bytes)))) =
      0 := by
  have hnm : ¬ForsSigner.IsMsgInput bytes := by
    obtain ⟨f, rfl⟩ := hF
    exact fun hd => msg_ne_fleaf hd rfl
  have h := digestCount_bytes tg' bytes
  rw [hdig, ite_eq_right hnm] at h
  exact_mod_cast h

include hMp hMi hMo in
/-- **One step with both payments.** -/
theorem stepF (tg' : Targeting HashInput HashOutput Coordinate) (hdig : tg'.digest = ForsSigner.IsMsgInput)
    {total : ℕ} (hN : Numeric K.ρ ((total : ℝ) / 2 ^ digestBits))
    (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
    (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none)
    (input : (SourceCostSpec HashInput HashOutput Coordinate).Domain) (budget : ℕ) (s : St) (hinv : K.Inv s)
    (hcost : sourceCost input ≤ budget) :
    ∑' r, Pr{let x ← costStep M input s}[x = r] * K.potCap total (budget - sourceCost input) r.2 +
      ENNReal.ofReal (K.ρ / 2 ^ digestBits) * digestCount tg' (recorded input) +
      ENNReal.ofReal ((K.ρ - 1) / 2 ^ digestBits) * fleafCount (IsFleafIn K.p) (recorded input) ≤
        K.potCap total budget s := by
  by_cases hF : ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ IsFleafIn K.p bytes
  · obtain ⟨bytes, rfl, hF⟩ := hF
    have hc1 : sourceCost (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl bytes))) = 1 :=
      rfl
    rw [hc1] at hcost ⊢
    rw [K.digestCount_fleaf tg' hdig bytes hF, Nat.cast_zero, mul_zero, add_zero, fleafCount_recorded_inl,
      ite_eq_left hF, mul_one, payment_eq]
    exact K.stepFleaf M hMp hMi hN hsec bytes hF budget s hinv hcost
  · have hfc : fleafCount (IsFleafIn K.p) (recorded input) = 0 :=
      fleafCount_recorded_eq_zero _ input fun bytes h hb => hF ⟨bytes, h, hb⟩
    rw [hfc, Nat.cast_zero, mul_zero, add_zero]
    exact K.step M hMp hMi hMo tg' hdig hN hsec hmsg input budget s hinv hcost

end Model

end Ctx

section Sample

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (known : Knowledge Coordinate) (ρ : ℝ)

/-- **Linear potential on the small-budget route, paying every FORS leaf query.** Besides the
digest baseline `ρ / 2^D`, every FORS leaf query of the trace (fresh or cached) is paid
`(ρ - 1) / 2^D`. -/
theorem smallRoute_potentialF
    (hknown : known ∈ support (exposeR (aboveList prepared.1)
      (knownOf fixed)))
    (tg : Targeting HashInput HashOutput Coordinate) (hdigest : tg.digest = ForsSigner.IsMsgInput)
    (total : ℕ) (hN : Numeric ρ ((total : ℝ) / 2 ^ digestBits))
    {α : Type} (comp : OracleComp (SourceCostSpec HashInput HashOutput Coordinate) α) :
    ∑' out, Pr{let x ← interp tg prepared.2 (sampleModel keyOutput highs) comp total (DebtState.start prepared.2 known)}[x = out] *
      (endValue (payoffA keyOutput fixed highs remaining prepared known ρ) out.2 +
        ENNReal.ofReal (ρ / 2 ^ digestBits) * digestCount tg out.1.2.2.1 +
        ENNReal.ofReal ((ρ - 1) / 2 ^ digestBits) *
          fleafCount (IsFleafIn (truncateHash keyOutput)) out.1.2.2.1) ≤
      ENNReal.ofReal (ρ * total / 2 ^ digestBits) := by
  set K := ctxA keyOutput fixed highs remaining prepared known ρ with hK
  have hMp : (sampleModel keyOutput highs).parse = HiddenGraph.parse K.p (candidateActive) :=
    sampleModel_parse keyOutput highs
  have hMi := sampleModel_incoming keyOutput highs
  have hMo := sampleModel_outgoing keyOutput highs
  have h := interp_potential2 tg prepared.2 (sampleModel keyOutput highs) (IsFleafIn K.p) K.Inv
    (K.potCap total) K.payoff (ENNReal.ofReal (K.ρ / 2 ^ digestBits))
    (ENNReal.ofReal ((K.ρ - 1) / 2 ^ digestBits))
    (fun budget state _ => K.endValue_le_cap total budget state)
    (fun input budget state hinv hcost => K.stepF (sampleModel keyOutput highs) hMp hMi hMo tg hdigest hN
      (ctxA_sec keyOutput fixed highs remaining prepared known ρ)
      (ctxA_msg keyOutput fixed highs remaining prepared known ρ) input budget state hinv hcost)
    (fun input state hinv => K.inv_step (sampleModel keyOutput highs) hMp hMi input state hinv)
    comp total (DebtState.start prepared.2 known)
    (inv_start keyOutput fixed highs remaining prepared known ρ hknown)
  refine h.trans (le_of_eq ?_)
  unfold Ctx.potCap
  rw [ite_eq_left le_rfl]
  exact pot_start K known (show (0 : ℝ) ≤ ρ by linarith [hN.low]) total

end Sample

end leanSphincs.Security.PotentialA
