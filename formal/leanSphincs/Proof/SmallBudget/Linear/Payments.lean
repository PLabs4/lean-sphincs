module

public import leanSphincs.Proof.LazyRun.Interpreter

@[expose] public section

section

/-! Bookkeeping for linear potentials on the interpreted comparison: the number of message-digest
queries of a trace, and the expected final payoff of a state once its unexposed coordinates are
completed. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- Number of message-digest queries of a trace. -/
noncomputable def digestCount (entries : List (Entry D)) : ℕ :=
  (entries.filter fun entry => match entry with
    | .inl input => decide (tg.digest input)
    | .inr _ => false).length

omit [Fintype ι] [SampleableType R] in
theorem digestCount_append (first second : List (Entry D)) :
    digestCount tg (first ++ second) = digestCount tg first + digestCount tg second := by
  simp [digestCount, List.filter_append]

/-- Expected final payoff of a state, once its unexposed coordinates are completed. -/
noncomputable def endValue (payoff : (ι → Digest) → DebtState D R ι → ℝ≥0∞) (state : DebtState D R ι) :
    ℝ≥0∞ :=
  ∑' table, Pr{let x ← completion state.known}[x = table] * payoff table state

end leanSphincs.Security.HiddenDebt

end

section

/-! A linear potential on the interpreted comparison with two payments: a fixed amount per
message-digest query, and a fixed amount per query whose input lies in a second class (later, the
FORS leaf inputs, counted whether fresh or cached). If every step keeps the potential in
expectation while making both payments, the potential at the start bounds the expected final
payoff plus all payments of the run. Interpreted runs have total mass one. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- Number of queries of a trace whose input satisfies `IsFleaf`. -/
noncomputable def fleafCount (IsFleaf : D → Prop) (entries : List (Entry D)) : ℕ :=
  (entries.filter fun entry => match entry with
    | .inl input => decide (IsFleaf input)
    | .inr _ => false).length

theorem fleafCount_append (IsFleaf : D → Prop) (first second : List (Entry D)) :
    fleafCount IsFleaf (first ++ second) = fleafCount IsFleaf first + fleafCount IsFleaf second := by
  simp [fleafCount, List.filter_append]

@[simp]
theorem fleafCount_nil (IsFleaf : D → Prop) : fleafCount IsFleaf ([] : List (Entry D)) = 0 := rfl

@[simp]
theorem fleafCount_cons_inr (IsFleaf : D → Prop) (amount : ℕ) (entries : List (Entry D)) :
    fleafCount IsFleaf (.inr amount :: entries) = fleafCount IsFleaf entries := by
  simp [fleafCount]

theorem fleafCount_cons_inl (IsFleaf : D → Prop) (input : D) (entries : List (Entry D)) :
    (fleafCount IsFleaf (.inl input :: entries) : ℝ≥0∞) =
      (if IsFleaf input then 1 else 0) + fleafCount IsFleaf entries := by
  by_cases h : IsFleaf input
  · simp [fleafCount, h, add_comm]
  · simp [fleafCount, h]

theorem fleafCount_recorded_inl (IsFleaf : D → Prop) (input : D) :
    (fleafCount IsFleaf (recorded (D := D) (R := R) (ι := ι) (.inl (.inr (.inl input)))) : ℝ≥0∞) =
      if IsFleaf input then 1 else 0 := by
  change (fleafCount IsFleaf [.inl input] : ℝ≥0∞) = _
  have h := fleafCount_cons_inl IsFleaf input []
  simpa using h

/-- Steps other than ordinary queries record no input of the class. -/
theorem fleafCount_recorded_eq_zero (IsFleaf : D → Prop) (input : (SourceCostSpec D R ι).Domain)
    (h : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬IsFleaf bytes) :
    fleafCount IsFleaf (recorded input) = 0 := by
  rcases input with (draw | (bytes | coordinate)) | amount
  · rfl
  · have hb := h bytes rfl
    simp [fleafCount, recorded, hb]
  · rfl
  · simp [fleafCount, recorded]

/-- Interpreted runs lose no mass. -/
theorem interp_mass {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) (budget : ℕ)
    (state : DebtState D R ι) :
    ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] = 1 := by
  simp

/-- **Linear potential with two payments on the interpreter.** -/
theorem interp_potential2 {α : Type} (IsFleaf : D → Prop) (Inv : DebtState D R ι → Prop)
    (Φ : ℕ → DebtState D R ι → ℝ≥0∞) (payoff : (ι → Digest) → DebtState D R ι → ℝ≥0∞) (pay pay2 : ℝ≥0∞)
    (hfinal : ∀ budget state, Inv state → endValue payoff state ≤ Φ budget state)
    (hstep : ∀ (input : (SourceCostSpec D R ι).Domain) budget state, Inv state → sourceCost input ≤ budget →
      ∑' result, Pr{let x ← costStep model input state}[x = result] * Φ (budget - sourceCost input) result.2 +
        pay * digestCount tg (recorded input) + pay2 * fleafCount IsFleaf (recorded input) ≤ Φ budget state)
    (hinv : ∀ input state, Inv state → ∀ result ∈ support (costStep model input state), Inv result.2)
    (computation : OracleComp (SourceCostSpec D R ι) α) :
    ∀ budget state, Inv state →
      ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] *
        (endValue payoff out.2 + pay * digestCount tg out.1.2.2.1 + pay2 * fleafCount IsFleaf out.1.2.2.1) ≤
          Φ budget state := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state hstate
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
      simpa [digestCount, fleafCount] using hfinal budget state hstate
  | query_bind input next ih =>
      intro budget state hstate
      rw [interp_query_bind]
      split_ifs with hcost
      · rw [OracleComp.tsum_prEvent_bind_mul]
        set c : ℝ≥0∞ := pay * digestCount tg (recorded input) + pay2 * fleafCount IsFleaf (recorded input)
          with hc
        calc ∑' result, Pr{let x ← (costStep model input state)}[x = result] *
              ∑' out, Pr{let x ← ((fun out => ((out.1.1, revealed input ++ out.1.2.1,
                  recorded input ++ out.1.2.2.1, touch tg initial state input ++ out.1.2.2.2), out.2)) <$>
                interp tg initial model (next result.1) (budget - sourceCost input) result.2)}[x = out] *
                (endValue payoff out.2 + pay * digestCount tg out.1.2.2.1 + pay2 * fleafCount IsFleaf out.1.2.2.1)
            ≤ ∑' result, Pr{let x ← (costStep model input state)}[x = result] *
                (Φ (budget - sourceCost input) result.2 + c) := by
              refine tsum_le_tsum fun result => ?_
              by_cases hr : result ∈ support (costStep model input state)
              · refine mul_le_mul_right ?_ _
                rw [OracleComp.tsum_prEvent_map_mul]
                simp only [digestCount_append, fleafCount_append, Nat.cast_add]
                calc ∑' out, Pr{let x ← (interp tg initial model (next result.1) (budget - sourceCost input)
                        result.2)}[x = out] *
                      (endValue payoff out.2 + pay * ((digestCount tg (recorded input) : ℝ≥0∞) +
                        digestCount tg out.1.2.2.1) + pay2 * ((fleafCount IsFleaf (recorded input) : ℝ≥0∞) +
                        fleafCount IsFleaf out.1.2.2.1))
                    = ∑' out, Pr{let x ← (interp tg initial model (next result.1) (budget - sourceCost input)
                          result.2)}[x = out] *
                        (endValue payoff out.2 + pay * digestCount tg out.1.2.2.1 +
                          pay2 * fleafCount IsFleaf out.1.2.2.1) +
                      (∑' out, Pr{let x ← (interp tg initial model (next result.1)
                        (budget - sourceCost input) result.2)}[x = out]) * c := by
                      rw [← ENNReal.tsum_mul_right, ← tsum_add]
                      refine tsum_congr fun out => ?_
                      rw [hc]
                      ring
                  _ ≤ Φ (budget - sourceCost input) result.2 + 1 * c :=
                      add_le_add (ih result.1 _ _ (hinv input state hstate result hr))
                        (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl)
                  _ = _ := by rw [one_mul]
              · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
          _ = ∑' result, Pr{let x ← (costStep model input state)}[x = result] * Φ (budget - sourceCost input) result.2 +
                (∑' result, Pr{let x ← (costStep model input state)}[x = result]) * c := by
              rw [← ENNReal.tsum_mul_right, ← tsum_add]
              refine tsum_congr fun result => ?_
              ring
          _ ≤ ∑' result, Pr{let x ← (costStep model input state)}[x = result] * Φ (budget - sourceCost input) result.2 +
                1 * c := add_le_add le_rfl (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl)
          _ ≤ _ := by
              rw [one_mul, hc, ← add_assoc]
              exact hstep input budget state hstate hcost
      · rw [OracleComp.tsum_prEvent_pure_mul]
        simpa [digestCount, fleafCount] using hfinal budget state hstate

/-! ### Payments that depend on the remaining budget -/

/-- **Weighted entries of a trace**: an entry met with `y` units of budget left pays `w entry y`; the next
entry is met with `y - entryCost entry` units. -/
noncomputable def wlog (w : Entry D → ℕ → ℝ≥0∞) : ℕ → List (Entry D) → ℝ≥0∞
  | _, [] => 0
  | y, e :: es => w e y + wlog w (y - entryCost e) es

theorem wlog_append (w : Entry D → ℕ → ℝ≥0∞) :
    ∀ (y : ℕ) (a b : List (Entry D)), wlog w y (a ++ b) = wlog w y a + wlog w (y - traceCost a) b
  | y, [], b => by simp [wlog, traceCost]
  | y, e :: a, b => by
      have hc : y - traceCost (e :: a) = y - entryCost e - traceCost a := by
        simp only [traceCost, List.map_cons, List.sum_cons]
        omega
      rw [List.cons_append, wlog, wlog, wlog_append w (y - entryCost e) a b, add_assoc, hc]

theorem traceCost_recorded (input : (SourceCostSpec D R ι).Domain) :
    traceCost (recorded input) = sourceCost input := by
  rcases input with (draw | (bytes | c)) | amount <;> simp [recorded, sourceCost, traceCost, entryCost]

/-- **Linear potential with payments that depend on the remaining budget.** Each step pays the weights
of the entries it records, at the budget before it. -/
theorem interp_potentialW {α : Type} (Inv : DebtState D R ι → Prop)
    (Φ : ℕ → DebtState D R ι → ℝ≥0∞) (payoff : (ι → Digest) → DebtState D R ι → ℝ≥0∞)
    (w : Entry D → ℕ → ℝ≥0∞)
    (hfinal : ∀ budget state, Inv state → endValue payoff state ≤ Φ budget state)
    (hstep : ∀ (input : (SourceCostSpec D R ι).Domain) budget state, Inv state → sourceCost input ≤ budget →
      ∑' result, Pr{let x ← costStep model input state}[x = result] * Φ (budget - sourceCost input) result.2 +
        wlog w budget (recorded input) ≤ Φ budget state)
    (hinv : ∀ input state, Inv state → ∀ result ∈ support (costStep model input state), Inv result.2)
    (computation : OracleComp (SourceCostSpec D R ι) α) :
    ∀ budget state, Inv state →
      ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] *
        (endValue payoff out.2 + wlog w budget out.1.2.2.1) ≤ Φ budget state := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state hstate
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
      simpa [wlog] using hfinal budget state hstate
  | query_bind input next ih =>
      intro budget state hstate
      rw [interp_query_bind]
      split_ifs with hcost
      · rw [OracleComp.tsum_prEvent_bind_mul]
        set c : ℝ≥0∞ := wlog w budget (recorded input) with hc
        calc ∑' result, Pr{let x ← (costStep model input state)}[x = result] *
              ∑' out, Pr{let x ← ((fun out => ((out.1.1, revealed input ++ out.1.2.1,
                  recorded input ++ out.1.2.2.1, touch tg initial state input ++ out.1.2.2.2), out.2)) <$>
                interp tg initial model (next result.1) (budget - sourceCost input) result.2)}[x = out] *
                (endValue payoff out.2 + wlog w budget out.1.2.2.1)
            ≤ ∑' result, Pr{let x ← (costStep model input state)}[x = result] *
                (Φ (budget - sourceCost input) result.2 + c) := by
              refine tsum_le_tsum fun result => ?_
              by_cases hr : result ∈ support (costStep model input state)
              · refine mul_le_mul_right ?_ _
                rw [OracleComp.tsum_prEvent_map_mul]
                simp only [wlog_append, traceCost_recorded]
                calc ∑' out, Pr{let x ← (interp tg initial model (next result.1) (budget - sourceCost input)
                        result.2)}[x = out] *
                      (endValue payoff out.2 + (wlog w budget (recorded input) +
                        wlog w (budget - sourceCost input) out.1.2.2.1))
                    = ∑' out, Pr{let x ← (interp tg initial model (next result.1) (budget - sourceCost input)
                          result.2)}[x = out] *
                        (endValue payoff out.2 + wlog w (budget - sourceCost input) out.1.2.2.1) +
                      (∑' out, Pr{let x ← (interp tg initial model (next result.1)
                        (budget - sourceCost input) result.2)}[x = out]) * c := by
                      rw [← ENNReal.tsum_mul_right, ← tsum_add]
                      refine tsum_congr fun out => ?_
                      rw [hc]
                      ring
                  _ ≤ Φ (budget - sourceCost input) result.2 + 1 * c :=
                      add_le_add (ih result.1 _ _ (hinv input state hstate result hr))
                        (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl)
                  _ = _ := by rw [one_mul]
              · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
          _ = ∑' result, Pr{let x ← (costStep model input state)}[x = result] * Φ (budget - sourceCost input) result.2 +
                (∑' result, Pr{let x ← (costStep model input state)}[x = result]) * c := by
              rw [← ENNReal.tsum_mul_right, ← tsum_add]
              refine tsum_congr fun result => ?_
              ring
          _ ≤ ∑' result, Pr{let x ← (costStep model input state)}[x = result] * Φ (budget - sourceCost input) result.2 +
                1 * c := add_le_add le_rfl (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl)
          _ ≤ _ := by
              rw [one_mul, hc]
              exact hstep input budget state hstate hcost
      · rw [OracleComp.tsum_prEvent_pure_mul]
        simpa [wlog] using hfinal budget state hstate

/-- Weights compared at the budgets a trace from `y` can meet (at most `y`). -/
theorem wlog_le_of_le {w w' : Entry D → ℕ → ℝ≥0∞} :
    ∀ (y : ℕ), (∀ e z, z ≤ y → w e z ≤ w' e z) → ∀ log : List (Entry D), wlog w y log ≤ wlog w' y log
  | _, _, [] => le_rfl
  | y, h, e :: es => by
      rw [wlog, wlog]
      exact add_le_add (h e y le_rfl)
        (wlog_le_of_le (y - entryCost e) (fun e' z hz => h e' z (hz.trans (Nat.sub_le _ _))) es)

theorem wlog_add (w w' : Entry D → ℕ → ℝ≥0∞) :
    ∀ (y : ℕ) (log : List (Entry D)), wlog (fun e z => w e z + w' e z) y log = wlog w y log + wlog w' y log
  | _, [] => by simp [wlog]
  | y, e :: es => by
      rw [wlog, wlog, wlog, wlog_add w w' (y - entryCost e) es]
      ring

/-- A fixed amount per message-digest query. -/
noncomputable def digestW (tg : Targeting D R ι) (b : ℝ≥0∞) : Entry D → ℕ → ℝ≥0∞
  | .inl x, _ => if tg.digest x then b else 0
  | .inr _, _ => 0

/-- A fixed amount per message-digest query of a trace. -/
theorem wlog_digest (tg : Targeting D R ι) (b : ℝ≥0∞) :
    ∀ (y : ℕ) (log : List (Entry D)),
      wlog (digestW tg b) y log =
        b * (digestCount tg log : ℝ≥0∞)
  | _, [] => by simp [wlog, digestCount]
  | y, .inl x :: es => by
      rw [wlog, wlog_digest tg b (y - entryCost (.inl x)) es]
      by_cases h : tg.digest x
      · simp [digestW, digestCount, h, mul_add, add_comm]
      · simp [digestW, digestCount, h]
  | y, .inr a :: es => by
      rw [wlog, wlog_digest tg b (y - entryCost (.inr a)) es]
      simp [digestW, digestCount]

end leanSphincs.Security.HiddenDebt



end
