module

public import leanSphincs.Proof.Reduction.UntilSeed

@[expose] public section

/-!
# Two computations that agree until a marked query

`AgreeUntil marked c₁ c₂`: the two computations make the same queries and return the same value
along every path, up to the first query that `marked` selects, after which they may differ. The
relation is preserved by binding, by the simulation of the queries with two handlers that agree off
the marked queries and start a marked query with a marked query, and by capping a budget.

`probEvent_costRun_le₂` is the comparison of `Stop.probEvent_costRun_le` for two such computations:
changing both the answer function on the marked inputs and the computation after a marked query
costs at most the probability that the run queries a marked input.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Agree

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- Two computations that agree until a marked query: the same value, or the same first query with
continuations that agree for every answer, or the same first query, marked, with any
continuations. -/
inductive AgreeUntil (marked : ι → Prop) : {α : Type} → OracleComp spec α → OracleComp spec α → Prop
  | ret {α : Type} (a : α) : AgreeUntil marked (pure a) (pure a)
  | stop {α : Type} (t : ι) (ht : marked t) (k₁ k₂ : spec.Range t → OracleComp spec α) :
      AgreeUntil marked (liftM (spec.query t) >>= k₁) (liftM (spec.query t) >>= k₂)
  | step {α : Type} (t : ι) (k₁ k₂ : spec.Range t → OracleComp spec α)
      (h : ∀ u, AgreeUntil marked (k₁ u) (k₂ u)) :
      AgreeUntil marked (liftM (spec.query t) >>= k₁) (liftM (spec.query t) >>= k₂)

variable {marked : ι → Prop}

theorem AgreeUntil.refl {α : Type} (c : OracleComp spec α) : AgreeUntil marked c c := by
  induction c using OracleComp.inductionOn with
  | pure a => exact .ret a
  | query_bind t k ih => exact .step t k k ih

theorem AgreeUntil.bind {α β : Type} {c₁ c₂ : OracleComp spec α} {k₁ k₂ : α → OracleComp spec β}
    (h : AgreeUntil marked c₁ c₂) (hk : ∀ a, AgreeUntil marked (k₁ a) (k₂ a)) :
    AgreeUntil marked (c₁ >>= k₁) (c₂ >>= k₂) := by
  induction h with
  | ret a => simpa only [pure_bind] using hk a
  | stop t ht m₁ m₂ =>
      rw [bind_assoc, bind_assoc]
      exact .stop t ht _ _
  | step t m₁ m₂ _ ih =>
      rw [bind_assoc, bind_assoc]
      exact .step t _ _ fun u => ih u

theorem AgreeUntil.bind_left {α β : Type} (c : OracleComp spec α) {k₁ k₂ : α → OracleComp spec β}
    (hk : ∀ a, AgreeUntil marked (k₁ a) (k₂ a)) : AgreeUntil marked (c >>= k₁) (c >>= k₂) :=
  (AgreeUntil.refl c).bind hk

theorem AgreeUntil.map {α β : Type} {c₁ c₂ : OracleComp spec α} (f : α → β)
    (h : AgreeUntil marked c₁ c₂) : AgreeUntil marked (f <$> c₁) (f <$> c₂) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun a => .ret (f a)

/-- A computation that starts with a marked query agrees with any other that starts with it. -/
theorem AgreeUntil.of_start {α : Type} {c₁ c₂ : OracleComp spec α}
    (h : ∃ t, marked t ∧ ∃ k₁ k₂, c₁ = liftM (spec.query t) >>= k₁ ∧ c₂ = liftM (spec.query t) >>= k₂) :
    AgreeUntil marked c₁ c₂ := by
  obtain ⟨t, ht, k₁, k₂, rfl, rfl⟩ := h
  exact .stop t ht k₁ k₂


theorem AgreeUntil.mono {marked₂ : ι → Prop} (hm : ∀ t, marked t → marked₂ t) {α : Type}
    {c₁ c₂ : OracleComp spec α} (h : AgreeUntil marked c₁ c₂) : AgreeUntil marked₂ c₁ c₂ := by
  induction h with
  | ret a => exact .ret a
  | stop t ht k₁ k₂ => exact .stop t (hm t ht) k₁ k₂
  | step t k₁ k₂ _ ih => exact .step t k₁ k₂ ih

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {marked' : ι' → Prop}

/-- Simulating with two handlers: off the marked queries their computations agree until a marked
query, and a marked query starts with a marked query. -/
theorem AgreeUntil.simulate {h₁ h₂ : QueryImpl spec (OracleComp spec')}
    (hstop : ∀ t, marked t → ∃ j, marked' j ∧ ∃ m₁ m₂,
      h₁ t = liftM (spec'.query j) >>= m₁ ∧ h₂ t = liftM (spec'.query j) >>= m₂)
    (hstep : ∀ t, ¬marked t → AgreeUntil marked' (h₁ t) (h₂ t))
    {α : Type} {A₁ A₂ : OracleComp spec α} (hA : AgreeUntil marked A₁ A₂) :
    AgreeUntil marked' (simulateQ h₁ A₁) (simulateQ h₂ A₂) := by
  induction hA with
  | ret a =>
      rw [simulateQ_pure, simulateQ_pure]
      exact .ret _
  | stop t ht k₁ k₂ =>
      obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t ht
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, e₁, e₂,
        bind_assoc, bind_assoc]
      exact .stop j hj _ _
  | step t k₁ k₂ _ ih =>
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
      by_cases ht : marked t
      · obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t ht
        rw [e₁, e₂, bind_assoc, bind_assoc]
        exact .stop j hj _ _
      · exact (hstep t ht).bind fun u => ih u

/-- Simulating with two stateful handlers: off the marked queries their runs agree until a marked
query, and a marked query starts with a marked query. -/
theorem AgreeUntil.simulateQ_state {σ : Type} (h₁ h₂ : QueryImpl spec (StateT σ (OracleComp spec')))
    (hstop : ∀ t s, marked t → ∃ j, marked' j ∧ ∃ m₁ m₂,
      (h₁ t).run s = liftM (spec'.query j) >>= m₁ ∧ (h₂ t).run s = liftM (spec'.query j) >>= m₂)
    (hstep : ∀ t s, ¬marked t → AgreeUntil marked' ((h₁ t).run s) ((h₂ t).run s))
    {α : Type} {A₁ A₂ : OracleComp spec α} (hA : AgreeUntil marked A₁ A₂) (s : σ) :
    AgreeUntil marked' ((simulateQ h₁ A₁).run s) ((simulateQ h₂ A₂).run s) := by
  induction hA generalizing s with
  | ret a =>
      simp only [simulateQ_pure, StateT.run_pure]
      exact .ret _
  | stop t ht k₁ k₂ =>
      obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t s ht
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, StateT.run_bind,
        StateT.run_bind, e₁, e₂, bind_assoc, bind_assoc]
      exact .stop j hj _ _
  | step t k₁ k₂ _ ih =>
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, StateT.run_bind,
        StateT.run_bind]
      by_cases ht : marked t
      · obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t s ht
        rw [e₁, e₂, bind_assoc, bind_assoc]
        exact .stop j hj _ _
      · exact (hstep t s ht).bind fun p => ih p.1 p.2

theorem writer_run_bind {ω α β : Type} [EmptyCollection ω] [Append ω]
    (x : WriterT ω (OracleComp spec') α) (f : α → WriterT ω (OracleComp spec') β) :
    (x >>= f).run = x.run >>= fun p => (fun q => (q.1, p.2 ++ q.2)) <$> (f p.1).run := rfl

theorem writer_run_pure {ω α : Type} [EmptyCollection ω] [Append ω] (a : α) :
    (pure a : WriterT ω (OracleComp spec') α).run = pure (a, ∅) := rfl

/-- Simulating with two logging handlers, under the same conditions. -/
theorem AgreeUntil.simulateQ_writer {ω : Type} [EmptyCollection ω] [Append ω] [LawfulAppend ω]
    (h₁ h₂ : QueryImpl spec (WriterT ω (OracleComp spec')))
    (hstop : ∀ t, marked t → ∃ j, marked' j ∧ ∃ m₁ m₂,
      (h₁ t).run = liftM (spec'.query j) >>= m₁ ∧ (h₂ t).run = liftM (spec'.query j) >>= m₂)
    (hstep : ∀ t, ¬marked t → AgreeUntil marked' (h₁ t).run (h₂ t).run)
    {α : Type} {A₁ A₂ : OracleComp spec α} (hA : AgreeUntil marked A₁ A₂) :
    AgreeUntil marked' (simulateQ h₁ A₁).run (simulateQ h₂ A₂).run := by
  induction hA with
  | ret a =>
      rw [simulateQ_pure, simulateQ_pure, writer_run_pure]
      exact .ret _
  | stop t ht k₁ k₂ =>
      obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t ht
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, writer_run_bind,
        writer_run_bind, e₁, e₂, bind_assoc, bind_assoc]
      exact .stop j hj _ _
  | step t k₁ k₂ _ ih =>
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, writer_run_bind,
        writer_run_bind]
      by_cases ht : marked t
      · obtain ⟨j, hj, m₁, m₂, e₁, e₂⟩ := hstop t ht
        rw [e₁, e₂, bind_assoc, bind_assoc]
        exact .stop j hj _ _
      · exact (hstep t ht).bind fun p => (ih p.1).map _

end Generic

/-! ### Cost runs -/

open HiddenCost GraphView Stop

variable [Params]

/-- A marked ordinary input of the cost interface. -/
def CostMarked (marked : HashInput → Prop) (input : CostSpec.Domain) : Prop :=
  ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ marked bytes

/-- Capping the budget keeps the agreement. -/
theorem AgreeUntil.cap {marked : HashInput → Prop} {α : Type} {P₁ P₂ : OracleComp CostSpec α}
    (h : AgreeUntil (CostMarked marked) P₁ P₂) (budget : Nat) :
    AgreeUntil (CostMarked marked) (HiddenCost.cap P₁ budget) (HiddenCost.cap P₂ budget) := by
  induction h generalizing budget with
  | ret a => exact .ret _
  | stop t ht k₁ k₂ =>
      rw [cap_query_bind', cap_query_bind']
      split
      · exact .stop t ht _ _
      · exact .ret _
  | step t k₁ k₂ _ ih =>
      rw [cap_query_bind', cap_query_bind']
      split
      · exact .step t _ _ fun u => ih u _
      · exact .ret _

/-- **Two computations that agree until a marked input.** Changing the answer function on the
marked inputs, and the computation after a marked query, costs at most the probability that the
unchanged run queries a marked input. -/
theorem probEvent_costRun_le₂ {α : Type} (f f₀ : HashInput → HashOutput) (table : HiddenGraph.Table)
    (marked : HashInput → Prop) (hagree : ∀ input, ¬marked input → f input = f₀ input)
    {P₁ P₂ : OracleComp CostSpec α} (hP : AgreeUntil (CostMarked marked) P₁ P₂)
    (event : α × List (Entry HashInput) → Prop) :
    Pr{let x ← costRun f table P₁}[event x] ≤
      Pr{let x ← costRun f₀ table P₂}[event x] +
        Pr{let result ← costRun f₀ table P₂}[Hits marked result.2] := by
  have hstart : ∀ {β : Type} (bytes : HashInput) (k : HashOutput → OracleComp CostSpec β),
      marked bytes →
      Pr{let result ← costRun f₀ table (liftM (CostSpec.query (.inl (.inr (.inl bytes)))) >>= k)}[
        Hits marked result.2] = 1 := by
    intro β bytes k hbytes
    refine OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => ?_
    rw [costRun_query_bind, mem_support_bind_iff] at hresult
    obtain ⟨answer, _, hmap⟩ := hresult
    rw [support_map] at hmap
    obtain ⟨tail, _, rfl⟩ := hmap
    exact ⟨bytes, by simp [recorded], hbytes⟩
  induction hP generalizing event with
  | ret a => simp [costRun_pure]
  | stop t ht k₁ k₂ =>
      obtain ⟨bytes, rfl, hbytes⟩ := ht
      rw [hstart bytes k₂ hbytes]
      exact (prEvent_le_one _).trans le_add_self
  | step t k₁ k₂ _ ih =>
      by_cases ht : CostMarked marked t
      · obtain ⟨bytes, rfl, hbytes⟩ := ht
        rw [hstart bytes k₂ hbytes]
        exact (prEvent_le_one _).trans le_add_self
      · have hsame : fixedCostP f table t = fixedCostP f₀ table t := by
          rcases t with (draw | (bytes | coordinate)) | amount
          · rfl
          · simp only [fixedCostP]
            rw [hagree bytes (fun h => ht ⟨bytes, rfl, h⟩)]
          · rfl
          · rfl
        have hnot : ∀ bytes, t = .inl (.inr (.inl bytes)) → ¬marked bytes :=
          fun bytes heq h => ht ⟨bytes, heq, h⟩
        rw [costRun_query_bind, costRun_query_bind, hsame]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        rw [← tsum_add]
        refine tsum_le_tsum (fun answer => ?_)
        rw [← mul_add]
        refine mul_le_mul' le_rfl ?_
        have h := ih answer (event ∘ fun result : α × List (Entry HashInput) =>
          (result.1, recorded (D := HashInput) (R := HashOutput) (ι := HiddenGraph.Coordinate) t ++ result.2))
        simp only [hits_append_recorded marked t _ hnot]
        simpa only [Function.comp_def] using h

/-- **Hitting a marked input.** Two computations that agree until a marked input, under two answer
functions that agree off the marked inputs, query a marked input with the same probability. -/
theorem probEvent_hits_eq₂ {α : Type} (f f₀ : HashInput → HashOutput) (table : HiddenGraph.Table)
    (marked : HashInput → Prop) (hagree : ∀ input, ¬marked input → f input = f₀ input)
    {P₁ P₂ : OracleComp CostSpec α} (hP : AgreeUntil (CostMarked marked) P₁ P₂) :
    Pr{let result ← costRun f table P₁}[Hits marked result.2] =
      Pr{let result ← costRun f₀ table P₂}[Hits marked result.2] := by
  have hstart : ∀ {β : Type} (g : HashInput → HashOutput) (bytes : HashInput)
      (k : HashOutput → OracleComp CostSpec β), marked bytes →
      Pr{let result ← costRun g table (liftM (CostSpec.query (.inl (.inr (.inl bytes)))) >>= k)}[
        Hits marked result.2] = 1 := by
    intro β g bytes k hbytes
    refine OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => ?_
    rw [costRun_query_bind, mem_support_bind_iff] at hresult
    obtain ⟨answer, _, hmap⟩ := hresult
    rw [support_map] at hmap
    obtain ⟨tail, _, rfl⟩ := hmap
    exact ⟨bytes, by simp [recorded], hbytes⟩
  induction hP with
  | ret a => simp [costRun_pure]
  | stop t ht k₁ k₂ =>
      obtain ⟨bytes, rfl, hbytes⟩ := ht
      rw [hstart f bytes k₁ hbytes, hstart f₀ bytes k₂ hbytes]
  | step t k₁ k₂ _ ih =>
      by_cases ht : CostMarked marked t
      · obtain ⟨bytes, rfl, hbytes⟩ := ht
        rw [hstart f bytes k₁ hbytes, hstart f₀ bytes k₂ hbytes]
      · have hsame : fixedCostP f table t = fixedCostP f₀ table t := by
          rcases t with (draw | (bytes | coordinate)) | amount
          · rfl
          · simp only [fixedCostP]
            rw [hagree bytes (fun h => ht ⟨bytes, rfl, h⟩)]
          · rfl
          · rfl
        have hnot : ∀ bytes, t = .inl (.inr (.inl bytes)) → ¬marked bytes :=
          fun bytes heq h => ht ⟨bytes, heq, h⟩
        rw [costRun_query_bind, costRun_query_bind, hsame]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        refine tsum_congr fun answer => ?_
        congr 1
        have hhit : ∀ entries, Hits marked (recorded (D := HashInput) (R := HashOutput)
            (ι := HiddenGraph.Coordinate) t ++ entries) ↔ Hits marked entries :=
          fun entries => hits_append_recorded marked t entries hnot
        simp only [hhit]
        exact ih answer

end leanSphincs.Security.Agree
