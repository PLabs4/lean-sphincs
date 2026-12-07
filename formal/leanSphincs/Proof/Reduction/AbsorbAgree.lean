module

public import leanSphincs.Proof.Reduction.AgreeUntil
public import leanSphincs.Proof.Reduction.CostProgram
public import leanSphincs.Proof.Reduction.Absorb

@[expose] public section

/-!
# Two absorbed adversaries agree until a marked query

The absorbed adversary (`Absorb.absorb`) answers its SHAKE256 queries from a table, after a
Keccak-256 query on the same input. Two tables that differ only at marked short inputs (for SUF-CMA:
the inputs that name the seed) give two adversaries that agree until a Keccak-256 query on a marked
input (`absorb_agree`); internalizing them and running them in the deterministic graph-view game keeps
this (`costGameDet_agree`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Absorb

variable [Params]

open Agree Internalize Short HiddenCost GraphView TwoOracles

attribute [local instance] Classical.propDecidable

/-- A Keccak-256 query of an adversary of the one-oracle world on a short marked input. -/
def AdvMarked (marked : HashInput → Prop) : AdvSpec.Domain → Prop
  | .inl (.inr input) => marked input ∧ IsShort input
  | _ => False

/-- A SHAKE256 query of an adversary of the two-oracle world on a short marked input. -/
def ShakeMarked (marked : HashInput → Prop) : (HashWorld + SigningSpec).Domain → Prop
  | .inl (.inr (.inr input)) => marked input ∧ IsShort input
  | _ => False

theorem liftWorld_query_bind {α : Type} (t : OracleWorld.Domain)
    (k : OracleWorld.Range t → OracleComp OracleWorld α) :
    liftWorld (liftM (OracleWorld.query t) >>= k) =
      liftM (AdvSpec.query (.inl t)) >>= fun u => liftWorld (k u) := by
  simp only [liftWorld, simulateQ_bind, simulateQ_spec_query]
  rfl

/-- A computation of the two-oracle world absorbed at two tables that differ only at marked inputs:
the two agree until a Keccak-256 query on a marked input. -/
theorem absorbM_agree (marked : HashInput → Prop) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬marked input.1 → gs₁ input = gs₂ input)
    {β : Type} (main : OracleComp (HashWorld + SigningSpec) β) :
    AgreeUntil (AdvMarked marked) ((simulateQ (absorbAdv gs₁) main).run' ∅)
      ((simulateQ (absorbAdv gs₂) main).run' ∅) := by
  simp only [StateT.run'_eq]
  refine AgreeUntil.map _ (AgreeUntil.simulateQ_state (marked := ShakeMarked marked) _ _ ?_ ?_
    (AgreeUntil.refl _) ∅)
  · intro t st ht
    rcases t with ((draw | (input | input)) | message) <;> simp only [ShakeMarked] at ht
    have hrun : ∀ gs : STab, (absorbAdv gs (.inl (.inr (.inr input)))).run st =
        liftM (AdvSpec.query (.inl (.inr input))) >>= fun _ =>
          liftWorld ((shakeAnswer IsShort gs input).run st) := by
      intro gs
      show liftWorld (absorbShake IsShort gs input st) = _
      simp only [absorbShake]
      exact liftWorld_query_bind (.inr input) _
    exact ⟨.inl (.inr input), ht, _, _, hrun gs₁, hrun gs₂⟩
  · intro t st ht
    have hsame : (absorbAdv gs₁ t).run st = (absorbAdv gs₂ t).run st := by
      rcases t with ((draw | (input | input)) | message)
      · rfl
      · rfl
      · show liftWorld (absorbShake IsShort gs₁ input st) = liftWorld (absorbShake IsShort gs₂ input st)
        simp only [ShakeMarked] at ht
        have hanswer : shakeAnswer IsShort gs₁ input = shakeAnswer IsShort gs₂ input := by
          unfold shakeAnswer
          by_cases hs : IsShort input
          · rw [dite_eq_left hs, dite_eq_left hs, hgs ⟨input, hs⟩ fun h => ht ⟨h, hs⟩]
          · rw [dite_eq_right hs, dite_eq_right hs]
        simp only [absorbShake, hanswer]
      · rfl
    rw [hsame]
    exact AgreeUntil.refl _

/-- **Two absorbed adversaries agree until they query a marked input**, when their tables differ
only at marked inputs. -/
theorem absorb_agree (marked : HashInput → Prop) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬marked input.1 → gs₁ input = gs₂ input)
    (adversary : Game.Adversary) (pk : PublicKey) :
    AgreeUntil (AdvMarked marked) ((absorb gs₁ adversary).main pk) ((absorb gs₂ adversary).main pk) :=
  absorbM_agree marked gs₁ gs₂ hgs (adversary.main pk)

/-- Internalizing keeps the agreement: a marked query is short, so it is forwarded. -/
theorem internalizeM_agree (marked : HashInput → Prop) {β : Type} {M₁ M₂ : OracleComp AdvSpec β}
    (h : AgreeUntil (AdvMarked marked) M₁ M₂) :
    AgreeUntil (AdvMarked marked) ((simulateQ internalImpl M₁).run' ∅)
      ((simulateQ internalImpl M₂).run' ∅) := by
  simp only [StateT.run'_eq]
  refine AgreeUntil.map _ (AgreeUntil.simulateQ_state _ _ ?_ (fun _ _ _ => AgreeUntil.refl _) h ∅)
  intro t s ht
  rcases t with ((draw | input) | message) <;> simp only [AdvMarked] at ht
  have hshort : IsShort input := ht.2
  have hrun : (internalImpl (.inl (.inr input))).run s =
      liftM (AdvSpec.query (.inl (.inr input))) >>= fun u => pure (u, s) := by
    show (if IsShort input then forward (.inl (.inr input)) else privateRead input) s = _
    rw [ite_eq_left hshort, forward, map_eq_bind_pure_comp]
    rfl
  exact ⟨.inl (.inr input), ht, _, _, hrun, hrun⟩

theorem internalize_agree (marked : HashInput → Prop) {B₁ B₂ : Adversary} {pk : PublicKey}
    (h : AgreeUntil (AdvMarked marked) (B₁.main pk) (B₂.main pk)) :
    AgreeUntil (AdvMarked marked) ((internalize B₁).main pk) ((internalize B₂).main pk) :=
  internalizeM_agree marked h

/-- The deterministic graph-view game keeps the agreement, for a cost marker that contains the
adversary's marked inputs. -/
theorem interactionDet_agree (advMarked marked : HashInput → Prop)
    (hsub : ∀ input, advMarked input → marked input) (parameter : PublicParameter)
    (data : PublicData) (rnd : Det.RTable) {β : Type} {M₁ M₂ : OracleComp AdvSpec β}
    (h : AgreeUntil (AdvMarked advMarked) M₁ M₂) :
    AgreeUntil (CostMarked marked) (simulateQ (Det.costInteractionDet parameter data rnd) M₁).run
      (simulateQ (Det.costInteractionDet parameter data rnd) M₂).run := by
  refine AgreeUntil.simulateQ_writer _ _ ?_ (fun _ _ => AgreeUntil.refl _) h
  intro t ht
  rcases t with ((draw | input) | message) <;> simp only [AdvMarked] at ht
  have hrun : (Det.costInteractionDet parameter data rnd (.inl (.inr input))).run =
      liftM (CostSpec.query (.inl (.inr (.inl input)))) >>= fun u => pure (u, ∅) := by
    show (liftM (ordinaryCostSource (.inr input)) :
      WriterT (QueryLog SigningSpec) (OracleComp CostSpec) _).run = _
    rw [WriterT.run_liftM, ordinaryCostSource, map_eq_bind_pure_comp]
    rfl
  exact ⟨.inl (.inr (.inl input)), ⟨input, rfl, hsub input ht.1⟩, _, _, hrun, hrun⟩

theorem costRestDet_agree (advMarked marked : HashInput → Prop)
    (hsub : ∀ input, advMarked input → marked input) (parameter : PublicParameter)
    (data : PublicData) (rnd : Det.RTable) {B₁ B₂ : Adversary}
    (h : AgreeUntil (AdvMarked advMarked) (B₁.main ⟨data.root, parameter⟩) (B₂.main ⟨data.root, parameter⟩)) :
    AgreeUntil (CostMarked marked) (Det.costRestDet parameter data rnd B₁)
      (Det.costRestDet parameter data rnd B₂) := by
  unfold Det.costRestDet
  exact AgreeUntil.bind (interactionDet_agree advMarked marked hsub parameter data rnd h)
    (fun _ => AgreeUntil.refl _)

theorem costGameDet_agree (advMarked marked : HashInput → Prop)
    (hsub : ∀ input, advMarked input → marked input) (parameter : PublicParameter)
    (data : PublicData) (rnd : Det.RTable) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬advMarked input.1 → gs₁ input = gs₂ input)
    (adversary : Game.Adversary) (budget : Nat) :
    AgreeUntil (CostMarked marked)
      (cap (Det.costGameDet parameter data rnd (internalize (absorb gs₁ adversary))) budget)
      (cap (Det.costGameDet parameter data rnd (internalize (absorb gs₂ adversary))) budget) := by
  refine AgreeUntil.cap ?_ budget
  unfold Det.costGameDet
  exact AgreeUntil.bind_left _ fun _ => costRestDet_agree advMarked marked hsub parameter data rnd
    (internalize_agree advMarked (absorb_agree advMarked gs₁ gs₂ hgs adversary _))

/-! ### Key generation at two tables -/

/-- A SHAKE256 query on a marked input. -/
def HashesMarked (marked : HashInput → Prop) : HashesSpec.Domain → Prop
  | .inr input => marked input
  | .inl _ => False

/-- A computation over the two hash oracles read at two tables that differ only at marked inputs:
the two agree until a Keccak-256 query on a marked input (the query of a SHAKE256 call). -/
theorem tableImpl_agree (marked : HashInput → Prop) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬marked input.1 → gs₁ input = gs₂ input)
    {α : Type} (x : OracleComp HashesSpec α) :
    AgreeUntil marked (simulateQ (@Natural.tableImpl _ (tableOf gs₁)) x)
      (simulateQ (@Natural.tableImpl _ (tableOf gs₂)) x) := by
  refine AgreeUntil.simulate (marked := HashesMarked marked) ?_ ?_ (AgreeUntil.refl x)
  · intro t ht
    rcases t with input | input <;> simp only [HashesMarked] at ht
    exact ⟨input, ht, _, _, rfl, rfl⟩
  · intro t ht
    rcases t with input | input
    · exact AgreeUntil.refl _
    · simp only [HashesMarked] at ht
      have hfn : (tableOf gs₁).fn input = (tableOf gs₂).fn input := by
        show (if h : IsShort input then gs₁ ⟨input, h⟩ else 0) =
          (if h : IsShort input then gs₂ ⟨input, h⟩ else 0)
        by_cases hs : IsShort input
        · rw [dite_eq_left hs, dite_eq_left hs, hgs ⟨input, hs⟩ ht]
        · rw [dite_eq_right hs, dite_eq_right hs]
      show AgreeUntil marked (@tableQuery _ (tableOf gs₁) input) (@tableQuery _ (tableOf gs₂) input)
      simp only [tableQuery, hfn]
      exact AgreeUntil.refl _

/-- Key generation at two tables that differ only at marked inputs. -/
theorem keygen_agree (marked : HashInput → Prop) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬marked input.1 → gs₁ input = gs₂ input)
    (seed : MasterSeed) :
    AgreeUntil marked
      (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _ (@shakeTableQuery _ (tableOf gs₁)) seed)
      (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _ (@shakeTableQuery _ (tableOf gs₂)) seed) := by
  rw [← @Natural.simulateQ_tableImpl_keygenFromSeed _ (tableOf gs₁),
    ← @Natural.simulateQ_tableImpl_keygenFromSeed _ (tableOf gs₂)]
  exact tableImpl_agree marked gs₁ gs₂ hgs _

/-- A Keccak-256 computation lifted to the cost interface keeps the agreement. -/
theorem liftHash_agree (marked : HashInput → Prop) {α : Type} {x₁ x₂ : OracleComp HashSpec α}
    (h : AgreeUntil marked x₁ x₂) :
    AgreeUntil (CostMarked marked) (liftM x₁ : OracleComp CostSpec α) (liftM x₂) := by
  induction h with
  | ret a => exact .ret a
  | stop t ht k₁ k₂ =>
      rw [liftM_bind, liftM_bind]
      exact AgreeUntil.stop (spec := CostSpec) (Sum.inl (Sum.inr (Sum.inl t))) ⟨t, rfl, ht⟩ _ _
  | step t k₁ k₂ _ ih =>
      rw [liftM_bind, liftM_bind]
      exact AgreeUntil.step (spec := CostSpec) (Sum.inl (Sum.inr (Sum.inl t))) _ _ ih

end leanSphincs.Security.Absorb
