module

public import leanSphincs.Proof.Reduction.InternalizeGame
public import leanSphincs.Proof.GraphView.Signer

@[expose] public section

/-!
# Proof of seed: the one-oracle game, long inputs, and the fixed-function form

The seed game of the one-oracle world (`One.experiment`), at a table of SHAKE256 answers
(`ShakeTable`): the adversary has the Keccak-256 oracle and the signing oracle, and every party reads
its SHAKE256 answers from the table. `SeedGame/Absorb` shows that the game of the statement is an
average of these games over uniform tables.

The argument of `Reduction/InternalizeGame` for this game: long adversarial hash inputs are
answered privately (`internalize`), which never lowers a budgeted win, and the internalized game
only makes short queries. Its experiment is then an average of fixed-function counted runs over
independent material, `SK.prf`, the seed, graph labels and a uniform table of short inputs.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame.One

variable [Params] [ShakeTable]

open Security Completeness SeedCoupling Short Internalize Det

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-! ### The game in the form the proof uses -/

/-- An adversary of the one-oracle world: from the public key, with randomness, the Keccak-256
oracle and the signing oracle, it outputs a seed. -/
structure Adversary where
  main : PublicKey → OracleComp (OracleWorld + SigningSpec) MasterSeed

/-- The final test: key generation from the candidate gives the public key. -/
noncomputable def check (pk : PublicKey) (candidate : MasterSeed) : OracleComp OracleWorld Bool := do
  let keys ← liftM (Seeded.keygenFromSeed candidate :
    OracleComp HashSpec (PublicKey × Seeded.SecretKey))
  return decide (keys.1 = pk)

/-- The game with the logging signing oracle of `Model/Game.lean`, as the SUF-CMA reduction runs it. -/
noncomputable def gameCore (adversary : Adversary) : OracleComp OracleWorld Bool := do
  let seed ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey))
  let ((candidate, _log) : MasterSeed × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  check pk candidate

/-- The game under the counted random oracle, from an empty cache: the result and the number of hash
queries of the whole run. -/
noncomputable def experiment (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ Security.countedOracle (gameCore adversary)).run.run' ∅

/-- The adversary with every long hash input answered privately. -/
noncomputable def internalize (adversary : Adversary) : Adversary :=
  ⟨fun publicKey => (simulateQ internalImpl (adversary.main publicKey)).run' ∅⟩

/-- The final test of a run: key generation from the candidate. -/
noncomputable def checkPart (publicKey : PublicKey) (output : MasterSeed × QueryLog SigningSpec) :
    OracleComp OracleWorld Bool :=
  check publicKey output.1

theorem OnlyW.check (publicKey : PublicKey) (candidate : MasterSeed) :
    OnlyW (check publicKey candidate) :=
  OnlyW.bind (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed candidate))
    (fun _ => OnlyW.pure' _)

theorem OnlyW.checkPart (publicKey : PublicKey) (output : MasterSeed × QueryLog SigningSpec) :
    OnlyW (checkPart publicKey output) :=
  OnlyW.check publicKey output.1

/-- The game after its master-seed sample. -/
noncomputable def gameAfterSeed (adversary : Adversary) (seed : MasterSeed) :
    OracleComp OracleWorld Bool := do
  let (pk, sk) ← liftM (leanSphincs.Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × leanSphincs.Seeded.SecretKey))
  let ((candidate, _log) : MasterSeed × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  check pk candidate

theorem gameCore_eq_sampling (adversary : Adversary) :
    gameCore adversary = (liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
      gameAfterSeed adversary := rfl

theorem gameAfterSeed_eq (adversary : Adversary) (seed : MasterSeed) :
    gameAfterSeed adversary seed = (liftM (leanSphincs.Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × leanSphincs.Seeded.SecretKey)) :
      OracleComp OracleWorld _) >>= fun keys =>
        leftProgD keys.2 (adversary.main keys.1) >>= checkPart keys.1 := rfl

theorem rest_rel (adversary : Adversary) (keys : PublicKey × leanSphincs.Seeded.SecretKey)
    (short : QueryCache HashSpec) :
    ((fun result => result.1) <$>
        leftRun (leftProgD keys.2 (adversary.main keys.1) >>= checkPart keys.1) (merge short ∅)) =ᵈ
      ((fun result => result.1) <$>
        rightRun (leftProgD keys.2 ((internalize adversary).main keys.1) >>= checkPart keys.1)
          short) := by
  rw [show (internalize adversary).main keys.1 =
      (simulateQ internalImpl (adversary.main keys.1)).run' ∅ from rfl, leftProgD_internal,
    leftRun_bind, rightRun_bind, map_bind, map_bind]
  simp only [rightRun_map, bind_map_left]
  refine evalDist_bind_rel _ _ leftView rightView (blockD_all keys.2 _ short ∅) _ _
    (fun first => (fun second => (second.1.1, first.2.1 + second.1.2)) <$>
      leftRun (checkPart keys.1 first.1) first.2.2) (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    change _ =ᵈ _ <$> leftRun (checkPart keys.1 (first.1.1.1.1, first.1.1.2))
      (merge first.2 first.1.1.1.2)
    rw [leftRun_short _ (OnlyW.checkPart _ _), Functor.map_map]
    rfl

theorem gameAfterSeed_rel (adversary : Adversary) (seed : MasterSeed)
    (short : QueryCache HashSpec) :
    ((fun result => result.1) <$> leftRun (gameAfterSeed adversary seed) (merge short ∅)) =ᵈ
      ((fun result => result.1) <$>
        rightRun (gameAfterSeed (internalize adversary) seed) short) := by
  rw [gameAfterSeed_eq, gameAfterSeed_eq, leftRun_bind, rightRun_bind, map_bind, map_bind]
  refine evalDist_bind_rel _ _ id (fun result => (result.1, merge result.2 ∅))
    (by rw [leftRun_short _ (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)),
          Functor.map_map]
        rfl) _ _
    (fun first => (fun second => (second.1.1, first.1.2 + second.1.2)) <$>
      leftRun (leftProgD first.1.1.2 (adversary.main first.1.1.1) >>= checkPart first.1.1.1)
        first.2)
    (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    have h := (rest_rel adversary first.1.1 first.2).symm
    exact evalDist_map_rel
      (rightRun (leftProgD first.1.1.2 ((internalize adversary).main first.1.1.1) >>=
        checkPart first.1.1.1) first.2)
      (leftRun (leftProgD first.1.1.2 (adversary.main first.1.1.1) >>= checkPart first.1.1.1)
        (merge first.2 ∅))
      (fun result => result.1) (fun result => result.1) h
      (fun inner : Bool × Nat => (inner.1, first.1.2 + inner.2))
      (fun a => (a.1.1, first.1.2 + a.1.2)) (fun a => (a.1.1, first.1.2 + a.1.2))
      (fun _ => rfl) (fun _ => rfl)

theorem experiment_eq_rightRun (adversary : Adversary) :
    experiment adversary = (fun result => result.1) <$> rightRun (gameCore adversary) ∅ := by
  rw [experiment, rightRun, ← simulateQ_countHashQueries]
  rfl

theorem evalDist_experiment_internalize (adversary : Adversary) :
    (experiment (internalize adversary)) =ᵈ
      ((fun result => result.1) <$> leftRun (gameCore adversary) ∅) := by
  rw [experiment_eq_rightRun, gameCore_eq_sampling, gameCore_eq_sampling,
    show leftRun ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
      gameAfterSeed adversary) ∅ = leftRun ((liftM sampleMasterSeed :
        OracleComp OracleWorld MasterSeed) >>= gameAfterSeed adversary) (merge ∅ ∅) by
      rw [merge_empty],
    leftRun_bind, rightRun_bind, map_bind, map_bind]
  symm
  refine evalDist_bind_rel _ _ id (fun result => (result.1, merge result.2 ∅))
    (by rw [leftRun_short _ (OnlyW.liftProb _), Functor.map_map]; rfl) _ _
    (fun first => (fun second => (second.1.1, first.1.2 + second.1.2)) <$>
      leftRun (gameAfterSeed adversary first.1.1) first.2)
    (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    have h := (gameAfterSeed_rel adversary first.1.1 first.2).symm
    exact evalDist_map_rel
      (rightRun (gameAfterSeed (internalize adversary) first.1.1) first.2)
      (leftRun (gameAfterSeed adversary first.1.1) (merge first.2 ∅))
      (fun result => result.1) (fun result => result.1) h
      (fun inner : Bool × Nat => (inner.1, first.1.2 + inner.2))
      (fun a => (a.1.1, first.1.2 + a.1.2)) (fun a => (a.1.1, first.1.2 + a.1.2))
      (fun _ => rfl) (fun _ => rfl)

section Budgeted

attribute [local irreducible] experiment count2 leftRun rightRun sampleMasterSeed

/-- Internalizing long inputs never lowers the probability of a budgeted win. -/
theorem budgetedWin_le_internalize (adversary : Adversary) (q : Nat) :
    Pr{let result ← experiment adversary}[result.1 = true ∧ result.2 ≤ q] ≤
      Pr{let result ←
        experiment (internalize adversary)}[result.1 = true ∧ result.2 ≤ q] := by
  rw [(evalDist_experiment_internalize adversary).prEvent_eq,
    experiment_eq_rightRun, leftRun_eq_split, rightRun_eq_split, prEvent_map, prEvent_map,
    prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun result _ hresult => ⟨hresult.1, ?_⟩
  exact le_trans (Nat.le_add_right _ _) hresult.2

end Budgeted

theorem OnlyW.gameAfterSeed_internalize (adversary : Adversary) (seed : MasterSeed) :
    OnlyW (gameAfterSeed (internalize adversary) seed) := by
  rw [gameAfterSeed_eq]
  refine OnlyW.bind (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)) (fun keys => ?_)
  refine OnlyW.bind ?_ (fun output => OnlyW.checkPart _ _)
  exact OnlyW.gameImplDet keys.2 _ (OnlyAdv.map _ (OnlyAdv.internal _ _))

open SeedModel Graph Assembly Eager in
noncomputable local instance seedLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

open SeedModel Graph Assembly Eager GraphView in
/-- The internalized experiment as an average of fixed-function counted games. -/
theorem evalDist_experiment_fixed (adversary : Adversary) :
    (experiment (internalize adversary)) =ᵈ (do
      let material ← sampleMaterial
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      let seed ← sampleMasterSeed
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      simulateQ (fixedRom (extend (preparedCache material seed prf answers) table))
        (countHashQueries (gameAfterSeed (internalize adversary) seed))) := by
  rw [experiment, gameCore_eq_sampling]
  refine (evalDist_seeded_prepared_counted _).trans ?_
  refine EvalDistEq.bind_right _ (fun material => EvalDistEq.bind_right _ (fun prf =>
    EvalDistEq.bind_right _ (fun seed => ?_)))
  rw [← simulateQ_countHashQueries]
  change (simulateQ romImpl (countHashQueries (gameAfterSeed (internalize adversary) seed))).run'
    (programCache ∅ seed material prf) =ᵈ _
  refine (evalDist_graph_continuation (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) _ (PrunedGraph.active)
    (PrunedGraph.initialLabels (GraphCorrectness.materialSurrogates material))
    _ (material_freshStructural (parameter material) seed material prf)).trans ?_
  refine EvalDistEq.bind_right _ (fun answers => ?_)
  exact evalDist_romImpl_eq_table _
    (OnlyW.counted _ _ (OnlyW.gameAfterSeed_internalize adversary seed)) _

open SeedModel Graph Assembly Eager GraphView in
/-- The internalized experiment as an average of fixed-function counted games, the graph being that
of another material with the same programmed entries. -/
theorem evalDist_experiment_fixedW (adversary : Adversary) (W : MasterSeed → Material → Material)
    (hW : ∀ seed material prf,
      programCache ∅ seed (W seed material) prf = programCache ∅ seed material prf) :
    (experiment (internalize adversary)) =ᵈ (do
      let material ← sampleMaterial
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      let seed ← sampleMasterSeed
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      simulateQ (fixedRom (extend (preparedCache (W seed material) seed prf answers) table))
        (countHashQueries (gameAfterSeed (internalize adversary) seed))) := by
  rw [experiment, gameCore_eq_sampling]
  refine (evalDist_seeded_prepared_counted _).trans ?_
  refine EvalDistEq.bind_right _ (fun material => EvalDistEq.bind_right _ (fun prf =>
    EvalDistEq.bind_right _ (fun seed => ?_)))
  rw [← simulateQ_countHashQueries, ← hW seed material prf]
  change (simulateQ romImpl (countHashQueries (gameAfterSeed (internalize adversary) seed))).run'
    (programCache ∅ seed (W seed material) prf) =ᵈ _
  refine (evalDist_graph_continuation (parameter (W seed material))
    (GraphCorrectness.materialOts (W seed material))
    (GraphCorrectness.materialFts (W seed material)) _
    (PrunedGraph.active)
    (PrunedGraph.initialLabels
      (GraphCorrectness.materialSurrogates (W seed material)))
    _ (material_freshStructural (parameter (W seed material)) seed (W seed material) prf)).trans ?_
  refine EvalDistEq.bind_right _ (fun answers => ?_)
  exact evalDist_romImpl_eq_table _
    (OnlyW.counted _ _ (OnlyW.gameAfterSeed_internalize adversary seed)) _

end leanSphincs.SeedGame.One
