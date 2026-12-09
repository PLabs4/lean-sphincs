module

public import Proof.SmallBudget.Linear.Run
public import Proof.SmallBudget.Linear.Start

@[expose] public section

/-! The linear potential of the small-budget route also pays a fixed amount at every FORS leaf query: such a
query costs the potential at most `2^-D` while the rate drops by at least `ρ 2^-D` (`D = digestBits`, 144). -/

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

theorem arithFF (s : St) {f : FIn} {g : ℝ≥0∞} (hg : g ≤ 1) (hrec : g = 0 ∨ Recd s f) :
    g + (if Recd s f then 0 else 1) + ENNReal.ofReal (K.ρ - 1) ≤ K.rate s := by
  have hle : g + (if Recd s f then 0 else 1) ≤ 1 := by
    by_cases hr : Recd s f
    · rw [ite_eq_left hr, add_zero]
      exact hg
    · rw [hrec.resolve_right hr, ite_eq_right hr, zero_add]
  exact (add_le_add hle le_rfl).trans (K.one_add_slack_le_rate hN s)

end Arith

section Fresh

variable {σ xr : ℝ} (hN : NumericS K.ρ σ xr) (y' : ℕ)
  (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)

include hN in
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

theorem pot_same_slack {σ xr : ℝ} (hN : NumericS K.ρ σ xr) (y' : ℕ) (s : St) :
    K.pot y' s + ν * ENNReal.ofReal (σ - 1) ≤ K.pot y' s + ν * (K.withRho σ).rate s := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ bot_le)
  exact le_trans le_add_self ((K.withRho σ).one_add_slack_le_rate hN s)

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : M.incoming = Address.inputCoordinate) (hMo : M.outgoing = Address.outputCoordinate)

include hMp hMi in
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
      rcases unparsedStep_cases M bytes s.known s with hstep | ⟨answer, hstep⟩
      · rw [hstep]
        cases hc : s.cache bytes with
        | some u =>
            rw [readOutside_cached bytes s u hc, OracleComp.tsum_prEvent_pure_mul]
            exact hsame
        | none =>
            have h := K.fresh_fleafF hN y' hinv hc hxF hkF (g := 0) bot_le (Or.inl rfl)
            rw [mul_zero, add_zero] at h
            exact h
      · rw [hstep, OracleComp.tsum_prEvent_pure_mul]
        exact hsame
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

end Model

end Ctx

end leanSphincs.Security.PotentialA
