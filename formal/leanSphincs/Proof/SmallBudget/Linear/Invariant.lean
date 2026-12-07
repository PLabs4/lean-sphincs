module

public import leanSphincs.Proof.SmallBudget.Linear.FreshAnswer

@[expose] public section

/-! The invariant of the linear potential, the steps that do not store a fresh answer (reveals,
canonical continuations, guesses at cached inputs, cached reads), and the closing arithmetic of
each input class under the numeric conditions.

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-- The numeric conditions on the plain rate `ρ`, for `x = total / 2^D`. Their constants are those of the
WOTS+C code: a codeword has at most `numChains - 1` unit neighbours at one chain and
`neighborBound = numChains (numChains - 1)` in all (1,260, 38 and 36 for the 36 chains of the key). -/
structure Numeric (ρ x : ℝ) : Prop where
  low : 3 / 2 ≤ ρ
  high : ρ ≤ 2
  enc : 1 + (neighborBound : ℝ) * (2 - ρ) * x ≤ ρ
  contact : 1 + ((numChains : ℝ) + 2) * x ≤ ρ
  small : (numChains : ℝ) * x ≤ 1

/-- One unit per unit of budget fits under the plain rate. -/
theorem Numeric.one_add_le {ρ x : ℝ} (h : Numeric ρ x) (hx : 0 ≤ x) : 1 + x ≤ ρ := by
  have hv0 : (0 : ℝ) ≤ (numChains : ℝ) := Nat.cast_nonneg _
  nlinarith [h.contact, mul_nonneg hv0 hx]

/-- **The numeric conditions from their values at a chain bound `v ≥ numChains`**: the constants
`v (v - 1)`, `v + 2`, `v` of the checkers (`checkSmallFD`) in place of those of the code. -/
theorem Numeric.of_chainBound {v : ℕ} (hv : numChains ≤ v) {ρ x : ℝ} (hx : 0 ≤ x) (hlow : 3 / 2 ≤ ρ)
    (hhigh : ρ ≤ 2) (henc : 1 + ((v * (v - 1) : ℕ) : ℝ) * (2 - ρ) * x ≤ ρ)
    (hcontact : 1 + ((v + 2 : ℕ) : ℝ) * x ≤ ρ) (hsmall : (v : ℝ) * x ≤ 1) : Numeric ρ x where
  low := hlow
  high := hhigh
  enc := by
    have hnb : ((neighborBound : ℕ) : ℝ) ≤ ((v * (v - 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.mul_le_mul hv (Nat.sub_le_sub_right hv 1))
    have h2 : 0 ≤ (2 - ρ) * x := mul_nonneg (by linarith) hx
    have h3 : (neighborBound : ℝ) * ((2 - ρ) * x) ≤ ((v * (v - 1) : ℕ) : ℝ) * ((2 - ρ) * x) :=
      mul_le_mul_of_nonneg_right hnb h2
    calc 1 + (neighborBound : ℝ) * (2 - ρ) * x = 1 + (neighborBound : ℝ) * ((2 - ρ) * x) := by ring
      _ ≤ 1 + ((v * (v - 1) : ℕ) : ℝ) * ((2 - ρ) * x) := by linarith
      _ = 1 + ((v * (v - 1) : ℕ) : ℝ) * (2 - ρ) * x := by ring
      _ ≤ ρ := henc
  contact := by
    have hc : (numChains : ℝ) + 2 ≤ ((v + 2 : ℕ) : ℝ) := by
      have : ((numChains + 2 : ℕ) : ℝ) ≤ ((v + 2 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      simpa using this
    have h3 : ((numChains : ℝ) + 2) * x ≤ ((v + 2 : ℕ) : ℝ) * x := mul_le_mul_of_nonneg_right hc hx
    linarith
  small := by
    have hc : (numChains : ℝ) ≤ (v : ℝ) := Nat.cast_le.2 hv
    have h3 : (numChains : ℝ) * x ≤ (v : ℝ) * x := mul_le_mul_of_nonneg_right hc hx
    linarith

theorem ν_eq_ofReal : ν = ENNReal.ofReal ((2 : ℝ) ^ digestBits)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp [ν]

theorem budget_ofReal (y : ℕ) : (y : ℝ≥0∞) * ν = ENNReal.ofReal ((y : ℝ) / 2 ^ digestBits) := by
  rw [ν_eq_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_eq_mul_inv]

theorem budget_le_x {y total : ℕ} (hy : y ≤ total) :
    (y : ℝ≥0∞) * ν ≤ ENNReal.ofReal ((total : ℝ) / 2 ^ digestBits) := by
  rw [budget_ofReal]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast hy) (by positivity))

theorem payment_eq (ρ : ℝ) : ENNReal.ofReal (ρ / 2 ^ digestBits) = ν * ENNReal.ofReal ρ := by
  rw [ν_eq_ofReal, div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity)]

theorem mul_ofReal_le {Y : ℝ≥0∞} {x c : ℝ} (hY : Y ≤ ENNReal.ofReal x) (hx : 0 ≤ x) (_hc : 0 ≤ c) :
    Y * ENNReal.ofReal c ≤ ENNReal.ofReal (x * c) := by
  rw [ENNReal.ofReal_mul hx]
  exact mul_le_mul_of_nonneg_right hY bot_le

section Arith

variable {ρ x : ℝ} (hN : Numeric ρ x) (hx : 0 ≤ x) {Y : ℝ≥0∞} (hY : Y ≤ ENNReal.ofReal x)
include hN hx hY

theorem arith_contact : 1 + Y * (ENNReal.ofReal (2 - ρ) + numChains) ≤ ENNReal.ofReal ρ := by
  have hv0 : (0 : ℝ) ≤ (numChains : ℝ) := Nat.cast_nonneg _
  have h64 : ENNReal.ofReal (2 - ρ) + (numChains : ℝ≥0∞) = ENNReal.ofReal ((numChains : ℝ) + 2 - ρ) := by
    rw [← ENNReal.ofReal_natCast (numChains), ← ENNReal.ofReal_add (by linarith [hN.high]) hv0]
    congr 1
    ring
  rw [h64]
  calc 1 + Y * ENNReal.ofReal ((numChains : ℝ) + 2 - ρ) ≤
        ENNReal.ofReal 1 + ENNReal.ofReal (x * ((numChains : ℝ) + 2 - ρ)) :=
        add_le_add (by simp) (mul_ofReal_le hY hx (by linarith [hN.high]))
    _ = ENNReal.ofReal (1 + x * ((numChains : ℝ) + 2 - ρ)) := (ENNReal.ofReal_add (by norm_num)
        (mul_nonneg hx (by linarith [hN.high]))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [hN.contact, hN.low])

theorem arith_small : numChains * Y ≤ 1 := by
  calc (numChains : ℝ≥0∞) * Y ≤ ENNReal.ofReal (numChains : ℝ) * ENNReal.ofReal x := by
        rw [ENNReal.ofReal_natCast]
        exact mul_le_mul_of_nonneg_left hY bot_le
    _ = ENNReal.ofReal ((numChains : ℝ) * x) := (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hN.small
    _ = 1 := by simp

theorem arith_enc : 1 + Y * (neighborBound * ENNReal.ofReal (2 - ρ)) ≤ ENNReal.ofReal ρ := by
  have hv0 : (0 : ℝ) ≤ (neighborBound : ℝ) := Nat.cast_nonneg _
  have h : (neighborBound : ℝ≥0∞) * ENNReal.ofReal (2 - ρ) = ENNReal.ofReal ((neighborBound : ℝ) * (2 - ρ)) := by
    rw [ENNReal.ofReal_mul hv0, ENNReal.ofReal_natCast]
  have h2 : (0 : ℝ) ≤ (neighborBound : ℝ) * (2 - ρ) := mul_nonneg hv0 (by linarith [hN.high])
  rw [h]
  calc 1 + Y * ENNReal.ofReal ((neighborBound : ℝ) * (2 - ρ)) ≤
        ENNReal.ofReal 1 + ENNReal.ofReal (x * ((neighborBound : ℝ) * (2 - ρ))) :=
        add_le_add (by simp) (mul_ofReal_le hY hx h2)
    _ = ENNReal.ofReal (1 + x * ((neighborBound : ℝ) * (2 - ρ))) := (ENNReal.ofReal_add (by norm_num)
        (mul_nonneg hx h2)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [hN.enc])

end Arith

/-- **The numeric conditions with two rates**: the rate `σ` that pays the current unit of budget and the
rate `ρ` of the remaining units, which an event that arms the potential raises to two (`ρ = σ` gives
`Numeric`). The level potential (`Run.lean`) takes for `ρ` the mean of the rates of the units below the
current one and for `σ` the rate of the current unit, so that the arming of `y` remaining units costs
`Σ_{j < y} (2 - ρ_j)` and not `y (2 - σ)`. -/
structure NumericS (ρ σ x : ℝ) : Prop where
  low : 3 / 2 ≤ σ
  high : σ ≤ 2
  flow : 3 / 2 ≤ ρ
  fhigh : ρ ≤ 2
  enc : 1 + (neighborBound : ℝ) * (2 - ρ) * x ≤ σ
  contact : 1 + ((numChains : ℝ) + 2) * x ≤ σ
  small : (numChains : ℝ) * x ≤ 1

/-- **The conditions at two rates from their values at a chain bound `v ≥ numChains`.** -/
theorem NumericS.of_chainBound {v : ℕ} (hv : numChains ≤ v) {ρ σ x : ℝ} (hx : 0 ≤ x) (hlow : 3 / 2 ≤ σ)
    (hhigh : σ ≤ 2) (hflow : 3 / 2 ≤ ρ) (hfhigh : ρ ≤ 2)
    (henc : 1 + ((v * (v - 1) : ℕ) : ℝ) * (2 - ρ) * x ≤ σ)
    (hcontact : 1 + ((v + 2 : ℕ) : ℝ) * x ≤ σ) (hsmall : (v : ℝ) * x ≤ 1) : NumericS ρ σ x where
  low := hlow
  high := hhigh
  flow := hflow
  fhigh := hfhigh
  enc := by
    have hnb : ((neighborBound : ℕ) : ℝ) ≤ ((v * (v - 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.mul_le_mul hv (Nat.sub_le_sub_right hv 1))
    have h2 : 0 ≤ (2 - ρ) * x := mul_nonneg (by linarith) hx
    have h3 : (neighborBound : ℝ) * ((2 - ρ) * x) ≤ ((v * (v - 1) : ℕ) : ℝ) * ((2 - ρ) * x) :=
      mul_le_mul_of_nonneg_right hnb h2
    calc 1 + (neighborBound : ℝ) * (2 - ρ) * x = 1 + (neighborBound : ℝ) * ((2 - ρ) * x) := by ring
      _ ≤ 1 + ((v * (v - 1) : ℕ) : ℝ) * ((2 - ρ) * x) := by linarith
      _ = 1 + ((v * (v - 1) : ℕ) : ℝ) * (2 - ρ) * x := by ring
      _ ≤ σ := henc
  contact := by
    have hc : (numChains : ℝ) + 2 ≤ ((v + 2 : ℕ) : ℝ) := by
      have : ((numChains + 2 : ℕ) : ℝ) ≤ ((v + 2 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      simpa using this
    have h3 : ((numChains : ℝ) + 2) * x ≤ ((v + 2 : ℕ) : ℝ) * x := mul_le_mul_of_nonneg_right hc hx
    linarith
  small := by
    have hc : (numChains : ℝ) ≤ (v : ℝ) := Nat.cast_le.2 hv
    have h3 : (numChains : ℝ) * x ≤ (v : ℝ) * x := mul_le_mul_of_nonneg_right hc hx
    linarith

theorem Numeric.toS {ρ x : ℝ} (h : Numeric ρ x) : NumericS ρ ρ x :=
  ⟨h.low, h.high, h.low, h.high, h.enc, h.contact, h.small⟩

/-- The conditions at the rate `σ` of the current unit alone. -/
theorem NumericS.cur {ρ σ x : ℝ} (h : NumericS ρ σ x) (hx : 0 ≤ x) : 1 + x ≤ σ := by
  have hv0 : (0 : ℝ) ≤ (numChains : ℝ) := Nat.cast_nonneg _
  nlinarith [h.contact, mul_nonneg hv0 hx]

section ArithS

variable {ρ σ x : ℝ} (hN : NumericS ρ σ x) (hx : 0 ≤ x) {Y : ℝ≥0∞} (hY : Y ≤ ENNReal.ofReal x)
include hN hx hY

theorem arith_contactS : 1 + Y * (ENNReal.ofReal (2 - ρ) + numChains) ≤ ENNReal.ofReal σ := by
  have hv0 : (0 : ℝ) ≤ (numChains : ℝ) := Nat.cast_nonneg _
  have h64 : ENNReal.ofReal (2 - ρ) + (numChains : ℝ≥0∞) = ENNReal.ofReal ((numChains : ℝ) + 2 - ρ) := by
    rw [← ENNReal.ofReal_natCast (numChains), ← ENNReal.ofReal_add (by linarith [hN.fhigh]) hv0]
    congr 1
    ring
  rw [h64]
  calc 1 + Y * ENNReal.ofReal ((numChains : ℝ) + 2 - ρ) ≤
        ENNReal.ofReal 1 + ENNReal.ofReal (x * ((numChains : ℝ) + 2 - ρ)) :=
        add_le_add (by simp) (mul_ofReal_le hY hx (by linarith [hN.fhigh]))
    _ = ENNReal.ofReal (1 + x * ((numChains : ℝ) + 2 - ρ)) := (ENNReal.ofReal_add (by norm_num)
        (mul_nonneg hx (by linarith [hN.fhigh]))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [hN.contact, hN.flow])

theorem arith_smallS : numChains * Y ≤ 1 := by
  calc (numChains : ℝ≥0∞) * Y ≤ ENNReal.ofReal (numChains : ℝ) * ENNReal.ofReal x := by
        rw [ENNReal.ofReal_natCast]
        exact mul_le_mul_of_nonneg_left hY bot_le
    _ = ENNReal.ofReal ((numChains : ℝ) * x) := (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hN.small
    _ = 1 := by simp

theorem arith_encS : 1 + Y * (neighborBound * ENNReal.ofReal (2 - ρ)) ≤ ENNReal.ofReal σ := by
  have hv0 : (0 : ℝ) ≤ (neighborBound : ℝ) := Nat.cast_nonneg _
  have h : (neighborBound : ℝ≥0∞) * ENNReal.ofReal (2 - ρ) = ENNReal.ofReal ((neighborBound : ℝ) * (2 - ρ)) := by
    rw [ENNReal.ofReal_mul hv0, ENNReal.ofReal_natCast]
  have h2 : (0 : ℝ) ≤ (neighborBound : ℝ) * (2 - ρ) := mul_nonneg hv0 (by linarith [hN.fhigh])
  rw [h]
  calc 1 + Y * ENNReal.ofReal ((neighborBound : ℝ) * (2 - ρ)) ≤
        ENNReal.ofReal 1 + ENNReal.ofReal (x * ((neighborBound : ℝ) * (2 - ρ))) :=
        add_le_add (by simp) (mul_ofReal_le hY hx h2)
    _ = ENNReal.ofReal (1 + x * ((neighborBound : ℝ) * (2 - ρ))) := (ENNReal.ofReal_add (by norm_num)
        (mul_nonneg hx h2)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [hN.enc])

end ArithS

theorem one_le_ofReal {ρ : ℝ} (h : 1 ≤ ρ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ρ := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

theorem ofReal_le_two {ρ : ℝ} (h : ρ ≤ 2) : ENNReal.ofReal ρ ≤ 2 := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal h


namespace Ctx

variable (K : Ctx)

/-! ### The invariant -/

/-- Coordinates known from the start with fixed values: the chain values at and above the
prepared word of a retained key. A FORS leaf row has no such value. -/
def Anchor (c : Coordinate) : Prop := AboveWord K.R c

/-- **Invariant.** The prepared cache is kept, the anchors hold their values, and every fresh
parsed input whose incoming coordinate is still unexposed carries its guess record. -/
structure Inv (s : St) : Prop where
  prepared : Prepared K.initial s
  anchored : ∀ c, K.Anchor c → s.known c = some (K.F c)
  guessed : ∀ x u q, K.Fr s x u → HiddenGraph.parse K.p (candidateActive) x = some q →
    s.known q.1.inputCoordinate = none → (q.1.inputCoordinate, q.2) ∈ s.guesses

variable {K} in
theorem Inv.expose {s : St} (h : K.Inv s) (c : Coordinate) (v : Digest) (hc : s.known c = none) :
    K.Inv (s.expose c v) where
  prepared := h.prepared
  anchored c' hc' := by
    have hne : c' ≠ c := by
      rintro rfl
      rw [h.anchored c' hc'] at hc
      cases hc
    have hk : (s.expose c v).known c' = s.known c' := by simp [DebtState.expose, hne]
    rw [hk]
    exact h.anchored c' hc'
  guessed x u q hfr hp hk := by
    refine h.guessed x u q hfr hp ?_
    by_cases hne : q.1.inputCoordinate = c
    · rw [hne]
      exact hc
    · have hk' : (s.expose c v).known q.1.inputCoordinate = s.known q.1.inputCoordinate := by
        simp [DebtState.expose, hne]
      rw [← hk']
      exact hk

variable {K} in
theorem Inv.record {s : St} (h : K.Inv s) (g : Coordinate × Digest) : K.Inv (s.record g) where
  prepared := h.prepared
  anchored := h.anchored
  guessed x u q hfr hp hk := List.mem_cons_of_mem _ (h.guessed x u q hfr hp hk)

variable {K} in
theorem Inv.store {s : St} (h : K.Inv s) (x : HashInput) (u : HashOutput) (hx : s.cache x = none)
    (hguess : ∀ q, HiddenGraph.parse K.p (candidateActive) x = some q →
      s.known q.1.inputCoordinate = none → (q.1.inputCoordinate, q.2) ∈ s.guesses) :
    K.Inv (s.store x u) where
  prepared := prepared_store K.initial s h.prepared x u hx
  anchored := h.anchored
  guessed y w q hfr hp hk := by
    have hi := initial_none_of_fresh K.initial s h.prepared x hx
    rcases (K.fr_store u hx hi).1 hfr with hfr | ⟨rfl, -⟩
    · exact h.guessed y w q hfr hp hk
    · exact hguess q hp hk

/-! ### Steps without a fresh answer -/

theorem pot_succ (y : ℕ) (s : St) : K.pot (y + 1) s = K.pot y s + ν * K.rate s := by
  unfold pot
  push_cast
  ring

theorem pot_mono {y y' : ℕ} (h : y ≤ y') (s : St) : K.pot y s ≤ K.pot y' s := by
  unfold pot
  gcongr

/-- The context at another plain rate (every other field kept). -/
def withRho (σ : ℝ) : Ctx := { K with ρ := σ }

@[simp] theorem withRho_rho (σ : ℝ) : (K.withRho σ).ρ = σ := rfl

theorem withRho_self : K.withRho K.ρ = K := rfl

/-! Everything but the rates is the same at another plain rate. -/
theorem withRho_Bad (σ : ℝ) : (K.withRho σ).Bad = K.Bad := rfl
theorem withRho_BadLeaf (σ : ℝ) : (K.withRho σ).BadLeaf = K.BadLeaf := rfl
theorem withRho_AAns (σ : ℝ) : (K.withRho σ).AAns = K.AAns := rfl
theorem withRho_Marker (σ : ℝ) : (K.withRho σ).Marker = K.Marker := rfl
theorem withRho_ContactB (σ : ℝ) : (K.withRho σ).ContactB = K.ContactB := rfl
theorem withRho_Armed (σ : ℝ) : (K.withRho σ).Armed = K.Armed := rfl
theorem withRho_contactCount (σ : ℝ) : (K.withRho σ).contactCount = K.contactCount := rfl
theorem withRho_kindUnit (σ : ℝ) : (K.withRho σ).kindUnit = K.kindUnit := rfl

theorem withRho_withRho (σ τ : ℝ) : (K.withRho σ).withRho τ = K.withRho τ := rfl

/-- One more unit of budget at the rate `σ` of the current unit, after `y` units at the mean rate `ρ`,
is `y + 1` units at the mean rate `ρ' = (y ρ + σ) / (y + 1)`. -/
theorem pot_level_succ {ρ σ ρ' : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (y : ℕ)
    (hmean : (y : ℝ) * ρ + σ = ((y : ℝ) + 1) * ρ') (s : St) :
    (K.withRho ρ).pot y s + ν * (K.withRho σ).rate s ≤ (K.withRho ρ').pot (y + 1) s := by
  set base := K.done s + K.pend s + K.latent s + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) with hbase
  set V := (numChains : ℝ≥0∞) * K.contactCount s with hV
  have hP : ∀ (a : ℝ) (n : ℕ), (K.withRho a).pot n s = base + ((n : ℝ≥0∞) * ν) * (K.withRho a).rate s :=
    fun _ _ => rfl
  have hR : ∀ a : ℝ, (K.withRho a).rate s = (if K.Armed s then 2 else ENNReal.ofReal a) + V := fun a => by
    rw [hV]
    rfl
  have hv : (y : ℝ≥0∞) * ENNReal.ofReal ρ + ENNReal.ofReal σ = ((y : ℝ≥0∞) + 1) * ENNReal.ofReal ρ' := by
    rw [show (y : ℝ≥0∞) = ENNReal.ofReal (y : ℝ) from (ENNReal.ofReal_natCast y).symm,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) hσ, hmean,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_one]
  rw [hP, hP, hR, hR, hR]
  push_cast
  split_ifs
  · apply le_of_eq
    ring
  · apply le_of_eq
    calc base + (y : ℝ≥0∞) * ν * (ENNReal.ofReal ρ + V) + ν * (ENNReal.ofReal σ + V)
        = base + ν * ((y : ℝ≥0∞) * ENNReal.ofReal ρ + ENNReal.ofReal σ) + ((y : ℝ≥0∞) + 1) * ν * V := by ring
      _ = _ := by rw [hv]; ring

theorem vrate_ge (hρ : K.ρ ≤ 2) (s : St) : ENNReal.ofReal K.ρ ≤ K.vrate s := by
  unfold vrate
  split_ifs
  · exact ofReal_le_two hρ
  · exact le_rfl

theorem vrate_le_rate (s : St) : K.vrate s ≤ K.rate s := by
  unfold rate
  exact le_self_add

/-- A cached read: the step pays the digest baseline from the rate. -/
theorem pot_same (hρ : K.ρ ≤ 2) (_hρ1 : 1 ≤ K.ρ) (y : ℕ) (s : St) (d : ℝ≥0∞) (hd : d ≤ 1) :
    K.pot y s + ν * (d * ENNReal.ofReal K.ρ) ≤ K.pot (y + 1) s := by
  rw [K.pot_succ]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ bot_le)
  calc d * ENNReal.ofReal K.ρ ≤ 1 * ENNReal.ofReal K.ρ := mul_le_mul_of_nonneg_right hd bot_le
    _ = ENNReal.ofReal K.ρ := one_mul _
    _ ≤ _ := (K.vrate_ge hρ s).trans (K.vrate_le_rate s)

variable {K} in
theorem Inv.withRho {s : St} (h : K.Inv s) (σ : ℝ) : (K.withRho σ).Inv s :=
  ⟨h.prepared, h.anchored, h.guessed⟩

theorem bad_expose (s : St) (c : Coordinate) (v : Digest) (hc : s.known c = none) :
    K.Bad (s.expose c v) → K.Bad s ∨ v ∈ debts K.tg K.initial s c := by
  rintro (hr | hw)
  · rcases (realized_expose K.tg K.initial s c v hc).1 hr with hr | hv
    · exact Or.inl (Or.inl hr)
    · exact Or.inr hv
  · exact Or.inl (Or.inr hw)

theorem sum_nu_digest : ∑ _v : Digest, ν = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_digest_ennreal, mul_comm, ν_mul_space]

theorem sum_nu_ite (t : Digest) : ∑ v : Digest, ν * (if t = v then (1 : ℝ≥0∞) else 0) = ν := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ t, ite_eq_left (Finset.mem_univ _)]

theorem cw_congr1 {s s' : St} (f : FIn) (hfr : ∀ u, K.Fr s' (f.input K.p) u ↔ K.Fr s (f.input K.p) u)
    (hk : s'.known f.outC = s.known f.outC) : K.cw s' f = K.cw s f := by
  have hFC : K.FC s' f ↔ K.FC s f := by simp only [FC, hfr, hk]
  have hLat : K.Lat s' f ↔ K.Lat s f := by simp only [Lat, FE, hfr, hk]
  simp only [cw, hFC, hLat]

theorem cw_expose_ne (s : St) (c : Coordinate) (v : Digest) (f : FIn) (hf : f.outC ≠ c) :
    K.cw (s.expose c v) f = K.cw s f :=
  K.cw_congr1 f (fun _ => Iff.rfl) (by simp [DebtState.expose, hf])

/-- **Exposure keeps a contact weight in the mean.** -/
theorem mean_cw (s : St) (c : Coordinate) (hc : s.known c = none) (f : FIn) :
    ∑ v : Digest, ν * K.cw (s.expose c v) f = K.cw s f := by
  by_cases hf : f.outC = c
  · have hFC : ¬K.FC s f := fun ⟨_, w, _, hw, _⟩ => by rw [hf, hc] at hw; cases hw
    have hkv : ∀ v, (s.expose c v).known f.outC = some v := fun v => by
      rw [hf]
      simp [DebtState.expose]
    have hLat' : ∀ v, ¬K.Lat (s.expose c v) f := fun v hl => by
      have h3 := hl.2
      rw [hkv v] at h3
      cases h3
    by_cases hfe : K.FE s f
    · obtain ⟨u, hu⟩ := hfe
      have hLat : K.Lat s f := ⟨⟨u, hu⟩, by rw [hf, hc]⟩
      have hcw : K.cw s f = ν := by simp only [cw, hFC, hLat, ite_false, ite_true]
      have hcw' : ∀ v, K.cw (s.expose c v) f = if truncateHash u = v then 1 else 0 := fun v => by
        have hFC' : K.FC (s.expose c v) f ↔ truncateHash u = v := by
          constructor
          · rintro ⟨u', w, hu', hw, ht⟩
            have hfr : K.Fr s (f.input K.p) u' := hu'
            have heq : u' = u := by
              have h1 := hfr.1
              have h2 := hu.1
              rw [h1] at h2
              exact Option.some.inj h2
            rw [hkv v] at hw
            cases hw
            rw [← heq]
            exact ht
          · intro ht
            exact ⟨u, v, hu, hkv v, ht⟩
        by_cases ht : truncateHash u = v
        · simp only [cw, hFC'.2 ht, ite_true, ht]
        · simp only [cw, (not_congr hFC').2 ht, hLat' v, ite_false, ht]
      rw [hcw]
      simp only [hcw']
      exact sum_nu_ite _
    · have h0 : K.cw s f = 0 := by
        have h2 : ¬K.Lat s f := fun hl => hfe hl.1
        simp only [cw, hFC, h2, ite_false]
      have h0' : ∀ v, K.cw (s.expose c v) f = 0 := fun v => by
        have h1 : ¬K.FC (s.expose c v) f := fun ⟨u, w, hu, _⟩ => hfe ⟨u, hu⟩
        simp only [cw, h1, hLat' v, ite_false]
      simp only [h0, h0', mul_zero, Finset.sum_const_zero]
  · simp only [K.cw_expose_ne s c _ f hf]
    rw [← Finset.sum_mul, sum_nu_digest, one_mul]

/-- Exposure keeps the product of the weights of FORS leaf queries writing different coordinates in
the mean. -/
theorem mean_cw2 (s : St) (c : Coordinate) (hc : s.known c = none) (f g : FIn) (hfg : f.outC ≠ g.outC) :
    ∑ v : Digest, ν * (K.cw (s.expose c v) f * K.cw (s.expose c v) g) = K.cw s f * K.cw s g := by
  by_cases hg : g.outC = c
  · have hf : f.outC ≠ c := fun h => hfg (h.trans hg.symm)
    simp only [K.cw_expose_ne s c _ f hf]
    calc ∑ v : Digest, ν * (K.cw s f * K.cw (s.expose c v) g) = K.cw s f * ∑ v : Digest, ν * K.cw (s.expose c v) g := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by rw [K.mean_cw s c hc g]
  · simp only [K.cw_expose_ne s c _ g hg]
    calc ∑ v : Digest, ν * (K.cw (s.expose c v) f * K.cw s g) = (∑ v : Digest, ν * K.cw (s.expose c v) f) * K.cw s g := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by rw [K.mean_cw s c hc f]

theorem mean_ng (s : St) (c : Coordinate) (hc : s.known c = none) :
    ∑ v : Digest, ν * K.ng (s.expose c v) = K.ng s := by
  unfold ng
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hr : Recd s f
  · have h' : ∀ v, Recd (s.expose c v) f := fun _ => hr
    simp only [h', hr, ite_true, mul_zero, Finset.sum_const_zero]
  · have h' : ∀ v, ¬Recd (s.expose c v) f := fun _ => hr
    simp only [h', hr, ite_false]
    exact K.mean_cw s c hc f

/-- **Reveal.** Sampling an unexposed coordinate settles its debts with exactly their share, and
keeps every contact weight in the mean. -/
theorem pot_expose_mean (y : ℕ) (s : St) (c : Coordinate) (hc : s.known c = none) :
    ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * K.pot y (s.expose c v) ≤ K.pot y s := by
  set E := ((debts K.tg K.initial s c).encard : ℝ≥0∞) * ν with hE
  have hlhs : ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * K.pot y (s.expose c v) =
      ∑ v : Digest, ν * K.pot y (s.expose c v) := by
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun v _ => by rw [probOutput_digest]
  rw [hlhs]
  have hUA : ∀ v, K.UAset (s.expose c v) = K.UAset s := fun _ => rfl
  have hV : ∀ v, K.vrate (s.expose c v) = K.vrate s := fun _ => rfl
  have hCC : ∀ v, K.contactCount (s.expose c v) = K.contactCount s := fun _ => rfl
  have hpoint : ∀ v, K.pot y (s.expose c v) ≤
      (K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) + K.pend (s.expose c v) +
        K.latent (s.expose c v) + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
        (y : ℝ≥0∞) * ν * (K.vrate s + numChains * K.contactCount s) := by
    intro v
    have hD := K.done_le (s := s) (s' := s.expose c v) (v ∈ debts K.tg K.initial s c) (K.bad_expose s c v hc)
    have hD' : K.done (s.expose c v) ≤ K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0 :=
      hD.trans (add_le_add le_rfl (by split_ifs <;> simp_all [-SampleableType.prEvent_uniformSample]))
    unfold pot rate
    rw [hUA, hV, hCC]
    exact add_le_add (add_le_add (add_le_add (add_le_add hD' le_rfl) le_rfl) le_rfl) le_rfl
  have hP : ∀ v, K.pend (s.expose c v) + E = K.pend s := fun v => (K.pend_expose s c v hc).symm
  have hind : ∑ v : Digest, ν * (if v ∈ debts K.tg K.initial s c then (1 : ℝ≥0∞) else 0) = E := by
    rw [← Finset.mul_sum]
    have := meanD_ite (fun v => v ∈ debts K.tg K.initial s c) (1 : ℝ≥0∞)
    rw [meanD] at this
    rw [this, mul_one, hE, mul_comm]
    rfl
  have hconst : ∀ a : ℝ≥0∞, ∑ _v : Digest, ν * a = a := fun a => by
    rw [← Finset.sum_mul, sum_nu_digest, one_mul]
  have hpend : ∑ v : Digest, ν * K.pend (s.expose c v) + E = K.pend s := by
    calc ∑ v : Digest, ν * K.pend (s.expose c v) + E = ∑ v : Digest, ν * (K.pend (s.expose c v) + E) := by
          rw [Finset.sum_congr rfl fun v _ => mul_add ν _ E, Finset.sum_add_distrib, hconst]
      _ = ∑ v : Digest, ν * K.pend s := Finset.sum_congr rfl fun v _ => by rw [hP v]
      _ = _ := hconst _
  have hdone : ∑ v : Digest, ν * (K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) = K.done s + E := by
    rw [Finset.sum_congr rfl fun v _ => mul_add ν _ _, Finset.sum_add_distrib, hconst, hind]
  have hlat : ∑ v : Digest, ν * K.latent (s.expose c v) = K.latent s := by
    unfold latent
    exact K.mean_ng s c hc
  calc ∑ v : Digest, ν * K.pot y (s.expose c v)
      ≤ ∑ v : Digest, ν * ((K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) + K.pend (s.expose c v) +
        K.latent (s.expose c v) + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
        (y : ℝ≥0∞) * ν * (K.vrate s + numChains * K.contactCount s)) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpoint v) bot_le
    _ = ∑ v : Digest, ν * (K.done s + if v ∈ debts K.tg K.initial s c then 1 else 0) +
        ∑ v : Digest, ν * K.pend (s.expose c v) + ∑ v : Digest, ν * K.latent (s.expose c v) +
        ∑ _v : Digest, ν * (ν / 2 * ((K.UAset s).encard : ℝ≥0∞)) +
        ∑ _v : Digest, ν * ((y : ℝ≥0∞) * ν * (K.vrate s + numChains * K.contactCount s)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = K.pot y s := by
        rw [hdone, hlat, hconst, hconst]
        unfold pot rate
        rw [← hpend]
        ring

/-- A guess record that is no new record of a fresh FORS leaf query keeps the FORS aggregates. -/
theorem fors_record (s : St) (g : Coordinate × Digest)
    (h : ∀ f : FIn, g = (f.inC, f.v) → K.FE s f → g ∈ s.guesses) :
    K.ng (s.record g) = K.ng s ∧ K.latent (s.record g) = K.latent s := by
  have hcw : ∀ f, K.cw (s.record g) f = K.cw s f := fun f => K.cw_congr1 f (fun _ => Iff.rfl) rfl
  have hR : ∀ f, K.cw s f ≠ 0 → (Recd (s.record g) f ↔ Recd s f) := fun f hf => by
    have hfe : K.FE s f := by
      by_contra hne
      exact hf (K.cw_of_not_fe hne)
    simp only [Recd, DebtState.record, List.mem_cons]
    constructor
    · rintro (heq | hm)
      · rw [heq]
        exact h f heq.symm hfe
      · exact hm
    · exact Or.inr
  have hng : K.ng (s.record g) = K.ng s := by
    unfold ng
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hcw f]
    by_cases hf : K.cw s f = 0
    · simp [hf]
    · simp only [hR f hf]
  exact ⟨hng, by simp only [latent, hng]⟩

/-- A guess record keeps the rate. -/
theorem rate_record (s : St) (g : Coordinate × Digest) : K.rate (s.record g) = K.rate s := rfl

theorem pot_record (y : ℕ) (s : St) (g : Coordinate × Digest) (hg : s.known g.1 = none)
    (hF : ∀ f : FIn, g = (f.inC, f.v) → K.FE s f → g ∈ s.guesses) :
    K.pot y (s.record g) ≤ K.pot y s + ν := by
  obtain ⟨-, hlat⟩ := K.fors_record s g hF
  have hD : K.done (s.record g) ≤ K.done s := by
    have := K.done_le (s := s) (s' := s.record g) False (by
      rintro (hr | hw)
      · exact Or.inl (Or.inl ((realized_record K.tg K.initial s g hg).1 hr))
      · exact Or.inl (Or.inr hw))
    simpa using this
  have hR : K.rate (s.record g) = K.rate s := K.rate_record s g
  have hUA : K.UAset (s.record g) = K.UAset s := rfl
  unfold pot
  rw [hR, hUA, hlat]
  calc K.done (s.record g) + K.pend (s.record g) + K.latent s + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
        (y : ℝ≥0∞) * ν * K.rate s
      ≤ K.done s + (K.pend s + ν) + K.latent s + ν / 2 * ((K.UAset s).encard : ℝ≥0∞) +
          (y : ℝ≥0∞) * ν * K.rate s := by
        gcongr
        exact K.pend_record s g
    _ = _ := by ring

end Ctx

end leanSphincs.Security.PotentialA
