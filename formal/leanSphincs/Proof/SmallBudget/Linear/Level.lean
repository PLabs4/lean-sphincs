module

public import leanSphincs.Proof.SmallBudget.Linear.ForsSteps

@[expose] public section

/-! **The linear potential at graded rates.** The rate of a unit of budget may depend on how many units
remain after it: the unit met with `y + 1` units left (the level `y`) is charged `ρ_y / 2^D`. The potential
with `y` units left is the potential of `Potential.lean` at the mean rate `ρ̄_y` of the levels below `y`
(`avgR`), so that an event that arms the potential costs `Σ_{j < y} (2 - ρ_j)` for the remaining units, and the
query of the level `y` is paid at its own rate `ρ_y` (`NumericS (ρ̄_y) (ρ_y)`, `pot_level_succ`). A query of the
level `y` pays `ρ_y / 2^D` at a message-digest input and `(ρ_y - 1) / 2^D` at a FORS leaf input
(`wLin`), and the start is `Σ_{j < q} ρ_j / 2^D`. With every `ρ_j = ρ` this is `smallRoute_potentialF`.

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-- The mean of the rates of the first `y` levels (the rate of the level `0` for `y = 0`). -/
noncomputable def avgR (ρ : ℕ → ℝ) (y : ℕ) : ℝ :=
  if y = 0 then ρ 0 else (∑ j ∈ Finset.range y, ρ j) / y

theorem avgR_mul (ρ : ℕ → ℝ) (y : ℕ) : (y : ℝ) * avgR ρ y = ∑ j ∈ Finset.range y, ρ j := by
  unfold avgR
  split_ifs with h
  · subst h
    simp
  · have : (y : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem avgR_succ (ρ : ℕ → ℝ) (y : ℕ) : (y : ℝ) * avgR ρ y + ρ y = ((y : ℝ) + 1) * avgR ρ (y + 1) := by
  rw [avgR_mul, show ((y : ℝ) + 1) = ((y + 1 : ℕ) : ℝ) by push_cast; ring, avgR_mul, Finset.sum_range_succ]

theorem avgR_nonneg {ρ : ℕ → ℝ} (h : ∀ j, 0 ≤ ρ j) (y : ℕ) : 0 ≤ avgR ρ y := by
  unfold avgR
  split_ifs
  · exact h 0
  · exact div_nonneg (Finset.sum_nonneg fun j _ => h j) (Nat.cast_nonneg _)

/-- The payments of the graded potential: a query met with `y` units left (the level `y - 1`) pays
`ρ_{y-1} / 2^D` at a message-digest input and `(ρ_{y-1} - 1) / 2^D` at a FORS leaf input. -/
noncomputable def wLin (digest IsF : HashInput → Prop) (ρ : ℕ → ℝ) : Entry HashInput → ℕ → ℝ≥0∞
  | .inl x, y => (if digest x then ν * ENNReal.ofReal (ρ (y - 1)) else 0) +
      (if IsF x then ν * ENNReal.ofReal (ρ (y - 1) - 1) else 0)
  | .inr _, _ => 0

namespace Ctx

variable (K : Ctx)

/-- **The graded potential**, infinite above the total budget. -/
noncomputable def potL (ρ : ℕ → ℝ) (total y : ℕ) (s : St) : ℝ≥0∞ :=
  if y ≤ total then (K.withRho (avgR ρ y)).pot y s else ⊤

theorem potL_succ {ρ : ℕ → ℝ} (hρ : ∀ j, 0 ≤ ρ j) {total y : ℕ} (hy : y + 1 ≤ total) (s : St) :
    (K.withRho (avgR ρ y)).pot y s + ν * (K.withRho (ρ y)).rate s ≤ K.potL ρ total (y + 1) s := by
  unfold potL
  rw [ite_eq_left hy]
  exact K.pot_level_succ (avgR_nonneg hρ y) (hρ y) y (avgR_succ ρ y) s

theorem potL_mono {ρ : ℕ → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (total : ℕ) (s : St) :
    ∀ {y y' : ℕ}, y ≤ y' → K.potL ρ total y s ≤ K.potL ρ total y' s := by
  intro y y' h
  induction y', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
      refine ih.trans ?_
      by_cases hn : n + 1 ≤ total
      · have h1 : K.potL ρ total n s = (K.withRho (avgR ρ n)).pot n s := by
          unfold potL
          rw [ite_eq_left (by omega)]
        rw [h1]
        exact le_self_add.trans (K.potL_succ hρ hn s)
      · unfold potL
        rw [ite_eq_right hn]
        exact le_top

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : M.incoming = Address.inputCoordinate) (hMo : M.outgoing = Address.outputCoordinate)

include hMp hMi hMo in
/-- **One step of the graded potential with its payments.** -/
theorem stepL (tg' : Targeting HashInput HashOutput Coordinate) (hdig : tg'.digest = ForsSigner.IsMsgInput)
    {ρ : ℕ → ℝ} (hρ : ∀ j, 0 ≤ ρ j) {total : ℕ}
    (hN : ∀ y < total, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
    (hsec : ∀ x, SecondOrderInput K.p K.R x → K.tg.kind x = .none)
    (hmsg : ∀ x, ForsSigner.IsMsgInput x → K.tg.kind x = .none)
    (input : (SourceCostSpec HashInput HashOutput Coordinate).Domain) (budget : ℕ) (s : St) (hinv : K.Inv s)
    (hcost : sourceCost input ≤ budget) :
    ∑' r, Pr{let x ← costStep M input s}[x = r] * K.potL ρ total (budget - sourceCost input) r.2 +
      wlog (wLin tg'.digest (IsFleafIn K.p) ρ) budget (recorded input) ≤ K.potL ρ total budget s := by
  by_cases hb : budget ≤ total
  swap
  · unfold potL
    rw [ite_eq_right hb]
    exact le_top
  rcases input with (draw | (bytes | c)) | amount
  · simp only [recorded, wlog, add_zero]
    rw [costStep_inl, lazyStep_draw, OracleComp.tsum_prEvent_map_mul]
    simp only [sourceCost, Nat.sub_zero]
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
  · have hc1 : sourceCost (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl bytes))) = 1 :=
      rfl
    rw [hc1] at hcost ⊢
    obtain ⟨y', rfl⟩ : ∃ y', budget = y' + 1 := ⟨budget - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    set K' := K.withRho (avgR ρ y') with hK'
    have hpot : ∀ r : HashOutput × St, K.potL ρ total y' r.2 = K'.pot y' r.2 := fun r => by
      unfold potL
      rw [ite_eq_left (by omega)]
    simp only [hpot]
    have hNy : NumericS K'.ρ (ρ y') ((y' : ℝ) / 2 ^ digestBits) := hN y' (by omega)
    have hxr : (0 : ℝ) ≤ (y' : ℝ) / 2 ^ digestBits := by positivity
    have hY : (y' : ℝ≥0∞) * ν ≤ ENNReal.ofReal ((y' : ℝ) / 2 ^ digestBits) := le_of_eq (budget_ofReal y')
    have hinv' : K'.Inv s := hinv.withRho _
    have hsucc := K.potL_succ hρ (y := y') (total := total) hb s
    have hw : wlog (wLin tg'.digest (IsFleafIn K.p) ρ) (y' + 1)
        (recorded (D := HashInput) (R := HashOutput) (ι := Coordinate) (.inl (.inr (.inl bytes)))) =
        (if tg'.digest bytes then ν * ENNReal.ofReal (ρ y') else 0) +
          (if IsFleafIn K.p bytes then ν * ENNReal.ofReal (ρ y' - 1) else 0) := by
      simp [recorded, wlog, wLin]
    rw [hw]
    by_cases hF : IsFleafIn K.p bytes
    · have hnd : ¬tg'.digest bytes := by
        rw [hdig]
        obtain ⟨f, rfl⟩ := hF
        exact fun hd => msg_ne_fleaf hd rfl
      rw [ite_eq_right hnd, ite_eq_left hF, zero_add]
      have h := K'.stepFleafBytes M hMp hMi hNy y' hsec bytes hF s hinv'
      exact h.trans hsucc
    · rw [ite_eq_right hF, add_zero]
      have h := K'.stepBytes M hMp hMi tg' hdig hNy hxr hY hsec hmsg bytes s hinv'
      rw [digestCount_bytes, payment_eq] at h
      refine le_trans (le_of_eq ?_) (h.trans hsucc)
      congr 1
      split_ifs <;> simp
  · simp only [recorded, wlog, add_zero]
    rw [costStep_inl, lazyStep_reveal]
    simp only [sourceCost, Nat.sub_zero]
    simp only [potL, ite_eq_left hb]
    exact (K.withRho (avgR ρ budget)).sample_mean budget s c
  · simp only [recorded, wlog, wLin, add_zero]
    change ∑' r, Pr{let x ← ((pure ((), s) : ProbComp _))}[x = r] * _ ≤ _
    rw [OracleComp.tsum_prEvent_pure_mul]
    exact K.potL_mono hρ total s (Nat.sub_le _ _)

end Model

theorem payoff_withRho (σ : ℝ) : (K.withRho σ).payoff = K.payoff := rfl

theorem endValue_le_potL (ρ : ℕ → ℝ) (total y : ℕ) (s : St) : endValue K.payoff s ≤ K.potL ρ total y s := by
  unfold potL
  split_ifs
  · rw [← K.payoff_withRho (avgR ρ y)]
    exact (K.withRho (avgR ρ y)).endValue_le s y
  · exact le_top

end Ctx

section Sample

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (known : Knowledge Coordinate)

/-- **The graded linear potential on the small-budget route.** With the rates `ρ_y` of the levels
(`NumericS (ρ̄_y) (ρ_y) (y / 2^D)` below the total budget), the expected payoff and the payments `wLin` of the
trace are at most `Σ_{y < total} ρ_y / 2^D`. -/
theorem smallRoute_potentialL
    (hknown : known ∈ support (exposeR (aboveList prepared.1)
      (knownOf fixed)))
    (tg : Targeting HashInput HashOutput Coordinate) (hdigest : tg.digest = ForsSigner.IsMsgInput)
    (ρ : ℕ → ℝ) (hρ : ∀ j, 0 ≤ ρ j) (total : ℕ)
    (hN : ∀ y < total, NumericS (avgR ρ y) (ρ y) ((y : ℝ) / 2 ^ digestBits))
    {α : Type} (comp : OracleComp (SourceCostSpec HashInput HashOutput Coordinate) α) :
    ∑' out, Pr{let x ← interp tg prepared.2 (sampleModel keyOutput highs) comp total (DebtState.start prepared.2 known)}[x = out] *
      (endValue (payoffA keyOutput fixed highs remaining prepared known (ρ 0)) out.2 +
        wlog (wLin tg.digest (IsFleafIn (truncateHash keyOutput)) ρ) total out.1.2.2.1) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range total, ρ j) / 2 ^ digestBits) := by
  set K := ctxA keyOutput fixed highs remaining prepared known (ρ 0) with hK
  have hMp : (sampleModel keyOutput highs).parse = HiddenGraph.parse K.p (candidateActive) :=
    sampleModel_parse keyOutput highs
  have hMi := sampleModel_incoming keyOutput highs
  have hMo := sampleModel_outgoing keyOutput highs
  have h := interp_potentialW tg prepared.2 (sampleModel keyOutput highs) K.Inv (K.potL ρ total) K.payoff
    (wLin tg.digest (IsFleafIn K.p) ρ)
    (fun budget state _ => K.endValue_le_potL ρ total budget state)
    (fun input budget state hinv hcost => K.stepL (sampleModel keyOutput highs) hMp hMi hMo tg hdigest hρ hN
      (ctxA_sec keyOutput fixed highs remaining prepared known (ρ 0))
      (ctxA_msg keyOutput fixed highs remaining prepared known (ρ 0)) input budget state hinv hcost)
    (fun input state hinv => K.inv_step (sampleModel keyOutput highs) hMp hMi input state hinv)
    comp total (DebtState.start prepared.2 known)
    (inv_start keyOutput fixed highs remaining prepared known (ρ 0) hknown)
  refine h.trans (le_of_eq ?_)
  unfold Ctx.potL
  rw [ite_eq_left le_rfl]
  have hs := pot_start (K.withRho (avgR ρ total)) known (avgR_nonneg hρ total) total
  rw [Ctx.withRho_rho, mul_comm, avgR_mul] at hs
  exact hs

end Sample

end leanSphincs.Security.PotentialA
