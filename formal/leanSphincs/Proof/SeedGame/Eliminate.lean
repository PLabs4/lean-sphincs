module

public import leanSphincs.Proof.SeedGame.Absorb
public import leanSphincs.Proof.Reduction.SeedElimination

@[expose] public section

/-!
# Proof of seed: eliminating the seed

The seed game in the graph view of `Reduction/SeedElimination`. The honest parties are the
seed-free graph-view key and signer (`costInteractionDet`), and the final test is key generation from
the candidate under the ordinary answers and a table of SHAKE256 answers. As for SUF-CMA, the
SHAKE256 queries are absorbed (`SeedGame/Absorb`), the secrets that the honest parties read off the
table at the seed are exchanged with independent material (`Absorb.evalDist_swap`), and the game then
agrees with its seed-free form until a query names the seed. The advantage is at most the seed-free
capped win plus `2 q / 2^256`, for a query on the hidden seed or on `SK.prf`
(`seedAdvantage_le_seedFree`). In the seed-free run the adversary and the final key generation read
the same uniform table `gs`, independent of the material.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame

variable [Params]

open Security Det Concrete Completeness Prefix HiddenGraph SeedCoupling GraphView Reduce Stop
  HiddenCost SeedModel Graph Assembly Eager Absorb Agree Internalize Short

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

section Table

variable [ShakeTable]

/-- The seed game after key generation in the graph view: the interaction with the seed-free signer,
then key generation from the candidate. -/
noncomputable def seedCostRest (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : One.Adversary) : OracleComp CostSpec Bool := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (candidate, _log) ← (simulateQ (costInteractionDet parameter data rnd) (adversary.main pk)).run
  let keys ← liftM (Seeded.keygenFromSeed candidate :
    OracleComp HashSpec (PublicKey × Seeded.SecretKey))
  return decide (keys.1 = pk)

/-- The seed game in the graph view: key generation is one tick of its hash cost. -/
noncomputable def seedCostGame (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : One.Adversary) : OracleComp CostSpec Bool := do
  HiddenCost.tick Prefix.keygenHashCost
  seedCostRest parameter data rnd adversary

theorem fixedCostSource_seedRest (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : One.Adversary) :
    simulateQ (fixedCostSource f table) (seedCostRest parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (do
        let pk : PublicKey := ⟨data.root, parameter⟩
        let ((candidate, _log) : MasterSeed × QueryLog SigningSpec) ←
          (simulateQ (QueryImpl.ofLift OracleWorld
            (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
            signingOracle ⟨seed, parameter, data.root, prf⟩) (adversary.main pk)).run
        One.check pk candidate) := by
  simp only [seedCostRest, One.check, simulateQ_bind, simulateQ_pure,
    QueryImpl.simulateQ_writerTMapBase_run,
    fixedCostSource_interactionDet f parameter seed data table hdata htable prf rnd hrnd,
    fixedCostSource_lift_hash]

/-- Fixed-oracle equality for the whole seed game, with its original hash budget. -/
theorem seedCostGame_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (hparameter : evalWithAnswerFn f (deriveParameter seed : OracleComp HashSpec PublicParameter) =
      parameter)
    (prf : HashOutput) (hprf : evalWithAnswerFn f (derivePrf seed : OracleComp HashSpec HashOutput) = prf)
    (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : One.Adversary) :
    simulateQ (fixedCostSource f table) (seedCostGame parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (One.gameAfterSeed adversary seed) := by
  simp only [seedCostGame, One.gameAfterSeed, simulateQ_bind, fixedCostSource_tick]
  rw [fixedWorldCost_keygen_graph f parameter seed data hdata hparameter prf hprf]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    ← PMF.monad_pure_eq_pure, pure_bind]
  rw [fixedCostSource_seedRest f parameter seed data table hdata htable prf rnd hrnd]
  simp only [simulateQ_bind, WriterT.run_bind]

/-- Every sample of the internalized seed game equals its graph-view cost game, when the table of
SHAKE256 answers agrees with the material at the seed. -/
theorem sample_seedCostGame (adversary : One.Adversary) (material : Material) (seed : MasterSeed)
    (prf : HashOutput) (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable)
    (htable : TableAgreement seed material) :
    (simulateQ (fixedRom (extend (preparedCache material seed prf answers)
          (plant prf (SeedModel.parameter material) table rnd)))
        (countHashQueries (One.gameAfterSeed adversary seed))) =ᵈ
      ((simulateQ (GraphView.fixedCostSource
          (sampleFn material seed prf answers (plant prf (SeedModel.parameter material) table rnd))
          (sampleCoordinates material seed prf answers
            (plant prf (SeedModel.parameter material) table rnd)))
        (seedCostGame (SeedModel.parameter material)
          (GraphView.publicData (labelsOf material answers) (highsOf rnd)) rnd
          adversary)).run) := by
  set table' := plant prf (SeedModel.parameter material) table rnd
  rw [show (extend (preparedCache material seed prf answers) table') =
      sampleFn material seed prf answers table' from rfl]
  refine (evalDist_fixedRom_eq_fixedHashWorld _ _).trans ?_
  rw [fixedHashWorld_countHashQueries,
    seedCostGame_correct (sampleFn material seed prf answers table') (SeedModel.parameter material)
      seed (GraphView.publicData (labelsOf material answers) (highsOf rnd))
      (sampleCoordinates material seed prf answers table')
      (GraphView.publicData_correct _ _ _ _ (sample_consistent material seed prf answers table' htable)
        (sample_boundary material seed prf answers table' htable) _)
      (GraphView.coordinates_correct _ _ _ _ (sample_consistent material seed prf answers table' htable))
      (sample_parameter material seed prf answers table') prf
      (by simp only [derivePrf, Completeness.eval_oracleHash]
          exact sample_prf material seed prf answers table')
      rnd (fun message => sampleFn_randomizer material seed prf answers table rnd message)]

end Table

/-- The graph-view seed game of the adversary absorbed at the table `gs`, whose final key generation
reads `gs`. -/
noncomputable def seedGameAt (adversary : Adversary) (gs : STab) (parameter : PublicParameter)
    (data : PublicData) (rnd : RTable) : OracleComp CostSpec Bool :=
  @seedCostGame _ (tableOf gs) parameter data rnd (One.internalize (absorbSeed gs adversary))

/-- One seed-free capped run of the seed game: the adversary's answers are `graphFn`, which programs
the honest graph and nothing of the seed, and its SHAKE256 answers and those of the final key
generation are the table `gs`. -/
noncomputable def seedRun (adversary : Adversary) (gs : STab) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    ProbComp (Option Bool × List (Entry HashInput)) :=
  costRun (graphFn material answers table) (graphCoordinates material answers)
    (cap (seedGameAt adversary gs (SeedModel.parameter material)
      (publicData (labelsOf material answers) (highsOf rnd)) rnd) q)

/-- **Two tables, one game.** The graph-view seed games at two tables that differ only at marked
short inputs agree until a query on a marked input. -/
theorem seedGameAt_agree (marked : HashInput → Prop) (adversary : Adversary) (gs₁ gs₂ : STab)
    (hgs : ∀ input : TwoOracles.ShortIn IsShort, ¬marked input.1 → gs₁ input = gs₂ input)
    (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (budget : Nat) :
    AgreeUntil (CostMarked marked) (cap (seedGameAt adversary gs₁ parameter data rnd) budget)
      (cap (seedGameAt adversary gs₂ parameter data rnd) budget) := by
  refine AgreeUntil.cap ?_ budget
  unfold seedGameAt seedCostGame seedCostRest
  refine AgreeUntil.bind_left _ fun _ => ?_
  refine AgreeUntil.bind (interactionDet_agree marked marked (fun _ h => h) parameter data rnd
    (internalizeM_agree marked (absorbM_agree marked gs₁ gs₂ hgs _))) fun output => ?_
  exact (liftHash_agree marked (keygen_agree marked gs₁ gs₂ hgs output.1)).bind fun _ => .ret _

/-- The fixed-function counted seed game of one sample, at the table `gs` read by the honest parties,
the absorbed adversary and the final key generation. -/
noncomputable def sampleSeedGame (adversary : Adversary) (gs : STab) (material : Material)
    (seed : MasterSeed) (prf : HashOutput) (answers : CanonicalGraphLabels) (table : Eager.Table) :
    ProbComp (Bool × Nat) :=
  simulateQ (fixedRom (extend (preparedCache material seed prf answers) table))
    (countHashQueries (@One.gameAfterSeed _ (tableOf gs) (One.internalize (absorbSeed gs adversary)) seed))

/-- One sample: the capped win of the seed game at the exchanged table is at most the seed-free
capped win at the table `gs` plus naming the seed or `SK.prf`. -/
theorem per_sample (adversary : Adversary) (gs : STab) (q : Nat) (material : Material)
    (keys : MasterSeed × HashOutput)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    Pr{let result ← sampleSeedGame adversary (sampleTable gs material keys.1) material keys.1 keys.2 answers
          (plant keys.2 (SeedModel.parameter material) table rnd)}[result.1 = true ∧ result.2 ≤ q] ≤
      Pr{let x ← seedRun adversary gs q material answers table rnd}[Win x] +
        Pr{let result ← seedRun adversary gs q material answers table rnd}[Hits (Marked keys) result.2] := by
  let : ShakeTable := tableOf (sampleTable gs material keys.1)
  have htable : TableAgreement keys.1 material := swapOut_agreement keys.1 gs material
  set table' := plant keys.2 (SeedModel.parameter material) table rnd
  have hrun := (sample_seedCostGame (One.internalize (absorbSeed (sampleTable gs material keys.1) adversary))
    material keys.1 keys.2 answers table rnd htable).trans (evalDist_fixedCostSource _ _ _)
  rw [sampleSeedGame, hrun.prEvent_eq, prEvent_map]
  refine le_trans (le_of_eq ?_) (le_trans (probEvent_costRun_le_cap
    (sampleFn material keys.1 keys.2 answers table')
    (sampleCoordinates material keys.1 keys.2 answers table')
    (seedGameAt adversary (sampleTable gs material keys.1) (SeedModel.parameter material)
     
      (publicData (labelsOf material answers) (highsOf rnd)) rnd)
    q (fun value => value = true)) ?_)
  · rfl
  · rw [sampleCoordinates_eq _ _ _ _ _ htable]
    exact probEvent_costRun_le₂ (sampleFn material keys.1 keys.2 answers table')
      (graphFn material answers table)
      (graphCoordinates material answers) (Marked keys)
      (sampleFn_plant_agree material keys answers table rnd)
      (seedGameAt_agree (Marked keys) adversary _ gs
        (fun input h => swapOut_other keys.1 _ gs material.2 input fun hs => h (Or.inl hs)) _ _ rnd q) Win

attribute [local irreducible] experiment One.experiment sampleMasterSeed

noncomputable local instance eliminateLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- The seed-free experiment of the seed game: a uniform table of SHAKE256 answers, independent of
the material. -/
noncomputable def seedFreeExperiment (adversary : Adversary) (q : Nat) :
    ProbComp (Option Bool × List (Entry HashInput)) := do
  let gs ← ($ᵗ STab : ProbComp STab)
  let material ← sampleMaterial
  let answers ← $ᵗ CanonicalGraphLabels
  let rnd ← $ᵗ RTable
  let table ← $ᵗ Eager.Table
  seedRun adversary gs q material answers table rnd

/-- The rest of a sample after the material, `SK.prf` and the seed. -/
noncomputable def swapBodySeed (adversary : Adversary) (gs : STab) (m1 : HashOutput)
    (outs : SecretOutputs) (prf : HashOutput) (seed : MasterSeed) : ProbComp (Bool × Nat) := do
  let answers ← $ᵗ CanonicalGraphLabels
  let table ← $ᵗ Eager.Table
  sampleSeedGame adversary gs (m1, outs) seed prf answers table

/-- **The exchange**, for the seed game. -/
theorem evalDist_experiment_swapSeed (adversary : Adversary) :
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      @One.experiment _ (tableOf gs) (One.internalize (absorbSeed gs adversary))) =ᵈ
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let material ← sampleMaterial
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      let seed ← sampleMasterSeed
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      sampleSeedGame adversary (sampleTable gs material seed) material seed prf answers table) := by
  refine EvalDistEq.trans (my := do
      let gs ← ($ᵗ STab : ProbComp STab)
      let m1 ← sampleKeyOutputs
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      let seed ← sampleMasterSeed
      swapBodySeed adversary gs m1 (swapIn seed (truncateHash m1) gs outs) prf seed) ?_ ?_
  · refine EvalDistEq.bind_right _ fun gs => ?_
    refine (@One.evalDist_experiment_fixedW _ (tableOf gs) (absorbSeed gs adversary)
      (fun seed material => (material.1, swapIn seed (SeedModel.parameter material) gs material.2))
      (fun seed material prf => programCache_swapIn seed _ gs material prf)).trans ?_
    simp only [sampleMaterial, bind_assoc, pure_bind, swapBodySeed, sampleSeedGame,
      SeedModel.parameter, EvalDistEq.refl]
  refine EvalDistEq.trans (my := do
      let m1 ← sampleKeyOutputs
      let seed ← sampleMasterSeed
      let gs ← ($ᵗ STab : ProbComp STab)
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      swapBodySeed adversary gs m1 (swapIn seed (truncateHash m1) gs outs) prf seed)
    (evalDist_reorder _ _ _ _ _ _) ?_
  refine EvalDistEq.trans (my := do
      let m1 ← sampleKeyOutputs
      let seed ← sampleMasterSeed
      let gs ← ($ᵗ STab : ProbComp STab)
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      swapBodySeed adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf seed) ?_ ?_
  · refine EvalDistEq.bind_right _ fun m1 => EvalDistEq.bind_right _ fun seed => ?_
    exact evalDist_swap seed (truncateHash m1)
      (fun gs outs => ($ᵗ HashOutput : ProbComp HashOutput) >>= fun prf =>
        swapBodySeed adversary gs m1 outs prf seed)
  refine EvalDistEq.trans (my := do
      let gs ← ($ᵗ STab : ProbComp STab)
      let m1 ← sampleKeyOutputs
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      let seed ← sampleMasterSeed
      swapBodySeed adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf seed)
    (evalDist_reorder _ _ _ _ _ _).symm ?_
  refine EvalDistEq.bind_right _ fun gs => ?_
  simp only [sampleMaterial, bind_assoc, pure_bind, swapBodySeed, sampleTable, SeedModel.parameter,
    EvalDistEq.refl]

/-- **Seed elimination for the seed game.** The advantage is at most the seed-free capped win plus
`2 q / 2^256` for a query on the hidden seed or on `SK.prf`. -/
theorem seedAdvantage_le_seedFree (adversary : Adversary) (q : Nat)
    (hbound : QueryBound adversary q) :
    advantage adversary ≤
      Pr{let x ← seedFreeExperiment adversary q}[Win x] + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  unfold advantage
  calc
    _ = Pr{let result ← experiment adversary}[result.1 = true ∧ result.2 ≤ q] :=
      prEvent_congr_of_support _ _ _
        (fun result hresult => ⟨fun h => ⟨h, hbound result hresult⟩, And.left⟩)
    _ = Pr{let result ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          @One.experiment _ (tableOf gs) (absorbSeed gs adversary))}[result.1 = true ∧ result.2 ≤ q] :=
      EvalDistEq.prEvent_eq (evalDist_experiment_absorbSeed adversary) _
    _ ≤ Pr{let result ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          @One.experiment _ (tableOf gs) (One.internalize (absorbSeed gs adversary)))}[
            result.1 = true ∧ result.2 ≤ q] :=
      probEvent_bind_mono _ _ _ _ fun gs =>
        @One.budgetedWin_le_internalize _ (tableOf gs) (absorbSeed gs adversary) q
    _ = Pr{let result ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          let material ← sampleMaterial
          let keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          sampleSeedGame adversary (sampleTable gs material keys.1) material keys.1 keys.2 answers
            table)}[result.1 = true ∧ result.2 ≤ q] := by
      refine EvalDistEq.prEvent_eq ((evalDist_experiment_swapSeed adversary).trans ?_) _
      refine EvalDistEq.bind_right _ fun gs => EvalDistEq.bind_right _ fun material => ?_
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      simp only [sampleKeys, bind_assoc, pure_bind, EvalDistEq.refl]
    _ = Pr{let result ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          let material ← sampleMaterial
          let keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          sampleSeedGame adversary (sampleTable gs material keys.1) material keys.1 keys.2 answers
            (plant keys.2 (SeedModel.parameter material) table rnd))}[result.1 = true ∧ result.2 ≤ q] := by
      refine EvalDistEq.prEvent_eq ?_ _
      refine EvalDistEq.bind_right _ fun gs => EvalDistEq.bind_right _ fun material =>
        EvalDistEq.bind_right _ fun keys => EvalDistEq.bind_right _ fun answers => ?_
      exact evalDist_table_split keys.2 (SeedModel.parameter material) _
    _ ≤ Pr{let x ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          let material ← sampleMaterial
          let _keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          seedRun adversary gs q material answers table rnd)}[Win x] +
        Pr{let pair ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          let material ← sampleMaterial
          let keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          (fun result => (keys, result)) <$> seedRun adversary gs q material answers table rnd :
            ProbComp ((MasterSeed × HashOutput) × (Option Bool × List (Entry HashInput))))}[
              Hits (Marked pair.1) pair.2.2] := by
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun gs => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun material => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun keys => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun answers => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun table => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun rnd => ?_
      rw [prEvent_map]
      exact per_sample adversary gs q material keys answers table rnd
    _ ≤ Pr{let x ← seedFreeExperiment adversary q}[Win x] + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
      refine add_le_add (le_of_eq ?_) ?_
      · refine EvalDistEq.prEvent_eq ?_ _
        unfold seedFreeExperiment
        refine EvalDistEq.bind_right _ fun gs => EvalDistEq.bind_right _ fun material => ?_
        refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
        refine EvalDistEq.bind_right _ fun answers => ?_
        exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
      · refine probEvent_bind_le_of _ _ _ _ fun gs => ?_
        refine probEvent_bind_le_of _ _ _ _ fun material => ?_
        rw [(OracleComp.EvalDistEq.bind_bind_swap sampleKeys
          ($ᵗ CanonicalGraphLabels) _).prEvent_eq]
        refine probEvent_bind_le_of _ _ _ _ fun answers => ?_
        rw [(OracleComp.EvalDistEq.bind_bind_swap sampleKeys
          ($ᵗ Eager.Table) _).prEvent_eq]
        refine probEvent_bind_le_of _ _ _ _ fun table => ?_
        rw [(OracleComp.EvalDistEq.bind_bind_swap sampleKeys
          ($ᵗ RTable) _).prEvent_eq]
        refine probEvent_bind_le_of _ _ _ _ fun rnd => ?_
        exact marked_hit_le (seedRun adversary gs q material answers table rnd)
          (fun result => result.2) q (fun result hresult => costRun_cap_cost_le _ _ _ q result hresult)

end leanSphincs.SeedGame
