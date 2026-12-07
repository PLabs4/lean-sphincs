module

public import leanSphincs.Proof.SeedGame.Internalize
public import leanSphincs.Proof.Reduction.Absorb
public import leanSphincs.Proof.SeedGame.Statement

@[expose] public section

/-!
# Proof of seed: absorbing the SHAKE256 queries

The seed game of the statement has the two random oracles. As for SUF-CMA (`Reduction/Absorb`), its
experiment is an average, over a uniform table of SHAKE256 answers on the short inputs, of the
experiments of the one-oracle seed game at that table (`One.experiment`), played by the adversary
that answers its own SHAKE256 queries from the table (`absorbSeed`), with the same count of hash
calls (`evalDist_experiment_absorbSeed`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame

variable [Params]

open Security Absorb TwoOracles Natural Internalize Completeness Short

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable
attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- The adversary of the seed game as an adversary of the one-oracle world, which answers its own
SHAKE256 queries from the table `gs` (on the short inputs; from a private lazy table elsewhere),
after one Keccak-256 query on the same input. -/
noncomputable def absorbSeed (gs : STab) (adversary : Adversary) : One.Adversary :=
  ⟨fun publicKey => (simulateQ (absorbAdv gs) (adversary.main publicKey)).run' ∅⟩

/-- The seed game with the logging signing oracle. -/
noncomputable def gameLogged (adversary : Adversary) : OracleComp HashWorld Bool := do
  let s ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed s : OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
  let ((x, _log) : MasterSeed × QueryLog SigningSpec) ←
    (simulateQ (gameImpl₂ sk) (adversary.main pk)).run
  let (pk', _) ← liftM (Seeded.keygenFromSeed x : OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
  return decide (pk' = pk)

/-- Forgetting the log of the logging signing oracle gives the plain one. -/
theorem fst_run_logged (sk : Seeded.SecretKey) {α : Type} (M : OracleComp (HashWorld + SigningSpec) α) :
    Prod.fst <$> (simulateQ (gameImpl₂ sk) M).run = simulateQ (oracles sk) M := by
  induction M using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [simulateQ_bind, WriterT.run_bind, simulateQ_bind, simulateQ_spec_query,
        simulateQ_spec_query, map_bind]
      rcases input with input | message
      · change (liftM (liftM (HashWorld.query input) : OracleComp HashWorld _) :
            WriterT (QueryLog SigningSpec) (OracleComp HashWorld) _).run >>= _ =
          (liftM (HashWorld.query input) : OracleComp HashWorld _) >>= _
        rw [WriterT.run_liftM]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine bind_congr fun answer => ?_
        rw [← ih answer, map_eq_bind_pure_comp]
        rfl
      · change ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp HashWorld)
            fun request => liftM (Seeded.sign sk request :
              OracleComp HashesSpec (Option Signature))) message).run >>= _ =
          (liftM (Seeded.sign sk message : OracleComp HashesSpec (Option Signature)) :
            OracleComp HashWorld _) >>= _
        rw [QueryImpl.run_withLogging_apply, bind_assoc]
        simp only [pure_bind]
        refine bind_congr fun answer => ?_
        rw [Functor.map_map, ← ih answer]

theorem game_eq_logged (adversary : Adversary) : game adversary = gameLogged adversary := by
  unfold game gameLogged
  refine bind_congr fun seed => bind_congr fun keys => ?_
  obtain ⟨pk, sk⟩ := keys
  dsimp only
  rw [← fst_run_logged, bind_map_left]

/-- **The absorbed seed game** is the seed game of the one-oracle world, at the table, of the
absorbed adversary. -/
theorem absorbW_gameLogged (gs : STab) (adversary : Adversary) :
    (simulateQ (absorbW IsShort gs) (gameLogged adversary)).run' ∅ =
      @One.gameCore _ (tableOf gs) (absorbSeed gs adversary) := by
  let := tableOf gs
  simp only [gameLogged, One.gameCore, One.check, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    run_absorbW_liftProb, run_absorbW_keygen, bind_map_left, map_bind,
    simulateQ_pure, StateT.run_pure, map_pure]
  refine bind_congr fun seed => bind_congr fun keys => ?_
  have h := run_absorbW_interaction gs keys.2 (adversary.main keys.1) ∅
  rw [h, bind_map_left]
  simp only [absorbSeed, StateT.run'_eq, simulateQ_map, WriterT.run_map, bind_map_left]
  rfl

/-- **The experiment of the seed game is an average of one-oracle experiments**: over a uniform
table of SHAKE256 answers on the short inputs, of the experiment of the one-oracle seed game at that
table with the absorbed adversary. The win and the count of the hash calls have the same joint law. -/
theorem evalDist_experiment_absorbSeed (adversary : Adversary) :
    experiment adversary =ᵈ
      (do
        let gs ← $ᵗ STab
        @One.experiment _ (tableOf gs) (absorbSeed gs adversary)) := by
  rw [experiment, game_eq_logged]
  refine (evalDist_counted_absorb IsShort _).trans (EvalDistEq.bind_right _ fun gs => ?_)
  rw [absorbW_gameLogged]
  exact EvalDistEq.rfl

end leanSphincs.SeedGame
