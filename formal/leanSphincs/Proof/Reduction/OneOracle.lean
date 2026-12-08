module

public import leanSphincs.Proof.Rom.Game
public import leanSphincs.Proof.Scheme.Table

@[expose] public section

/-!
# The game of the one-oracle world

The SUF-CMA game of `Proof/Rom/Game.lean` with the Keccak-256 oracle alone (`OracleWorld`): the signer
reads its SHAKE256 answers from a table (`ShakeTable`, `Scheme/Table.lean`), and the adversary has no
SHAKE256 oracle. `Reduction/TwoOracles` shows that the game of the statement, with its two random
oracles, is an average over uniform tables of games of this form, played by the adversary that
answers its own SHAKE256 queries from the table (`absorb`). The proofs work on this game.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs

variable [Params]

namespace Security

/-- An adversary of the one-oracle world: from the public key, a computation with uniform
randomness, the Keccak-256 oracle and the signing oracle, which outputs a forgery. -/
structure Adversary where
  main : PublicKey → OracleComp (OracleWorld + SigningSpec) Forgery

/-- The random oracle, a lazily sampled cache of uniform 32-byte answers, with a cost of one per hash
query (repeated queries included); uniform randomness is free. -/
noncomputable def countedOracle :=
  (unifFwdImpl HashSpec + (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))).withAddCost
    (fun | .inl _ => (0 : Nat) | .inr _ => 1)

/-- The signing oracle: `Seeded.sign` with the secret key, logging every request and answer. -/
noncomputable def signingOracle [ShakeTable] (sk : Seeded.SecretKey) :
    QueryImpl SigningSpec (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  QueryImpl.withLogging fun request =>
    liftM (Seeded.sign sk request : OracleComp HashSpec (Option Signature))

/-- The game: a uniform master seed, key generation, the adversary with the signing oracle, and the
verification of its forgery. -/
noncomputable def gameCore [ShakeTable] (adversary : Adversary) : OracleComp OracleWorld Bool := do
  let seed ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey))
  let ((forgery, log) : Forgery × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- The game under the counted random oracle, from an empty cache: whether the adversary won, and
the number of hash queries of the whole run. -/
noncomputable def experiment [ShakeTable] (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (gameCore adversary)).run.run' ∅

end Security

end leanSphincs
