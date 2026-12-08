module

public import Model.SignatureScheme

/-!
# Strong unforgeability (SUF-CMA)

The SUF-CMA game of a signature scheme in the random permutation model, the cost of an adversary (its
own calls of `π` and `π⁻¹`, and its signing requests) and the security notion. The game has one key.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage : Type}

/-- The game: key generation, then the adversary, which queries coins, `π`, `π⁻¹` and the signing
oracle (each request and answer logged), then the verification of its forgery. -/
noncomputable def forgeryGame
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) SignedMessage) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM scheme.sampleSeed
  let (pk, secretKey) ← scheme.generateKeys seed
  let ((forgery, log) : SignedMessage × QueryLog (SigningRequest →ₒ SigningResponse)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (SigningRequest →ₒ SigningResponse))
          (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging (spec := SigningRequest →ₒ SigningResponse) (scheme.sign secretKey))
        (adversary pk)).run
  let verified ← scheme.verify pk forgery
  return scheme.winningCondition log forgery && verified

/-- The adversary's cost in permutation calls: one for each of its calls of `π` or `π⁻¹`. -/
def adversaryPermutationCost : RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- The adversary's cost in signing requests: one for each. -/
def signingRequestCost : RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- `securityBits` bits of SUF-CMA security up to `maxSignings` signatures: every adversary that
itself makes at most `q` calls of `π` and `π⁻¹` and at most `maxSignings` signing requests, on every
path, wins with probability at most `(q + slack) · 2^-securityBits`. The calls of key generation, of
the signer and of the final verification are not charged to `q`. -/
def StronglyUnforgeable
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage)
    (maxSignings slack securityBits : ℕ) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) SignedMessage,
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) adversaryPermutationCost q) →
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) signingRequestCost maxSignings) →
      Pr{let b ← runWithRandomPermutation (forgeryGame scheme adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanSphincs.Model

end
