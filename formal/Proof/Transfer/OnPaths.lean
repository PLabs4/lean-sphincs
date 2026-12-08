module

public import Model.SignatureScheme

/-!
# Strong unforgeability with bounds on every path, a proof device

The statement (`Model/SufCma.lean`) counts the work of a run inside its game and bounds the counts
with probability one. The proofs bound the adversary's queries on every path of its computation
instead, and their game returns the winning bit alone (`plainForgeryGame`,
`StronglyUnforgeableOnPaths`). `Proof/Transfer/CountingModes.lean` derives the statement's notion from
this one.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The game without counts: key generation, then the adversary, which queries coins, `π`, `π⁻¹` and
the signing oracle (each message and answer logged) and returns a message and a signature. It wins
when the verifier accepts them and the signing oracle never answered that message with that
signature. -/
noncomputable def plainForgeryGame [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature)) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM scheme.sampleSeed
  let (pk, secretKey) ← scheme.generateKeys seed
  let (((message, signature), log) :
      (Message × Signature) × QueryLog (Message →ₒ Option Signature)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Message →ₒ Option Signature))
          (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging (spec := Message →ₒ Option Signature) (scheme.sign secretKey))
        (adversary pk)).run
  let verified ← scheme.verify pk message signature
  return verified && decide (¬∃ entry ∈ log, entry.1 = message ∧ entry.2 = some signature)

/-- The adversary's cost in permutation calls: one for each of its calls of `π` or `π⁻¹`. -/
def adversaryPermutationCost : RandomPermutationOracles.Domain ⊕ Message → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- The adversary's cost in signing requests: one for each. -/
def signingRequestCost : RandomPermutationOracles.Domain ⊕ Message → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Every adversary that itself makes at most `q` calls of `π` and `π⁻¹` and at most `maxSignings`
signing requests, on every path, wins the game without counts with probability at most
`(q + slack) · 2^-securityBits`. -/
def StronglyUnforgeableOnPaths [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings slack securityBits : ℕ) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature),
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) adversaryPermutationCost q) →
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) signingRequestCost maxSignings) →
      Pr{let b ← runWithRandomPermutation (plainForgeryGame scheme adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanSphincs.Model

end
