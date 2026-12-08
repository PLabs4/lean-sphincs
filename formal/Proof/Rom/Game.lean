module

public import Proof.Generic.SignedMessage
public import Proof.Scheme.Basic
public import VCVio.OracleComp.QueryTracking.WriterCost

@[expose] public section

/-!
# The SUF-CMA game in the random-oracle model

Keccak-256 (`HashSpec`, 32-byte answers) and SHAKE256 (`ShakeSpec`, answers of `shakeBytes` bytes, of
which a call gets the prefix it reads) are two independent random oracles on byte strings. The signer is
the deterministic `Seeded.sign`. `experiment` counts every call of either oracle, the honest parties'
included; `SecurityBits P bits` is the target. `Proof/Rpm/` carries the bounds to the random-permutation
model of the headline theorems.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs

variable [Params]

/-- Private uniform sampling and the two hash oracles, Keccak-256 and SHAKE256. -/
abbrev HashWorld := unifSpec + HashesSpec

namespace Game

/-- An adversary: from the public key, a computation with uniform randomness, the two hash oracles
and the signing oracle, which outputs a forgery. -/
structure Adversary where
  main : PublicKey → OracleComp (HashWorld + SigningSpec) SignedMessage

/-- The two random oracles, lazily sampled, with a cost of one per hash query to either (repeated
queries included); uniform randomness is free. -/
noncomputable def countedOracle :=
  (unifFwdImpl HashesSpec +
    (randomOracle : QueryImpl HashesSpec (StateT (QueryCache HashesSpec) ProbComp))).withAddCost
    (fun | .inl _ => (0 : Nat) | .inr _ => 1)

/-- The signing oracle: `Seeded.sign` with the secret key, logging every request and answer. -/
noncomputable def signingOracle (sk : Seeded.SecretKey) :
    QueryImpl SigningSpec (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) :=
  QueryImpl.withLogging fun request =>
    liftM (Seeded.sign sk request : OracleComp HashesSpec (Option Signature))

/-- The game: a uniform master seed, key generation, the adversary with the signing oracle, and the
verification of its forgery. The adversary wins when the forgery verifies, it asked for at most
`signatureLimit` signatures, and no signing answer was the forgery. -/
noncomputable def gameCore (adversary : Adversary) : OracleComp HashWorld Bool := do
  let seed ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed seed : OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
  let ((forgery, log) : SignedMessage × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift HashWorld
      (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) + signingOracle sk)
      (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- The game under the counted random oracles, from empty caches: whether the adversary won, and the
number of hash queries of the whole run (key generation, signing and verification included). -/
noncomputable def experiment (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (gameCore adversary)).run.run' ∅

/-- The probability that the adversary wins. -/
noncomputable def forgeAdvantage (adversary : Adversary) : ℝ≥0∞ :=
  Pr{let result ← experiment adversary}[result.1 = true]

/-- Every run of the experiment makes at most `q` hash queries, to Keccak-256 and SHAKE256 together. -/
def HasHashQueryBound (adversary : Adversary) (q : Nat) : Prop :=
  ∀ result ∈ support (experiment adversary), result.2 ≤ q

/-- `bits` bits of classical security: an adversary whose runs make at most `q ≥ 1` hash queries
wins with probability at most `q / 2^bits`. -/
def HasClassicalSecurityBits (bits : Nat) : Prop :=
  ∀ q, 1 ≤ q → ∀ adversary, HasHashQueryBound adversary q →
    forgeAdvantage adversary ≤ q / ((2 ^ bits : Nat) : ℝ≥0∞)

end Game

/-- The security target: the scheme with parameters `P` has `bits` bits of classical security. -/
abbrev SecurityBits (P : Params) (bits : Nat) : Prop := @Game.HasClassicalSecurityBits P bits

end leanSphincs
