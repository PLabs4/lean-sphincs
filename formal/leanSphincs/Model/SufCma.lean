module

public import leanSphincs.Model.SignatureScheme

/-!
# Strong unforgeability (SUF-CMA)

The SUF-CMA game of a signature scheme in the random permutation model (`forgeryGame`), the cost
of an adversary (its own calls of `π` and `π⁻¹`, `adversaryPermutationCost`, and its signing
requests, `signingRequestCost`) and `securityBits` bits of security (`StronglyUnforgeable`): the
adversary's own calls bound its winning probability; the honest parties' hashing is not charged to
it. The game has one key; the scheme fixes its message type.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}

/-- **The game**: key generation, then the adversary, which queries coins, `π`, `π⁻¹` and the
signing oracle (each request and answer logged), then the verification of its forgery. -/
noncomputable def forgeryGame
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) Forgery) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM scheme.sampleSeed
  let (pk, secretKey) ← scheme.generateKeys seed
  let ((forgery, log) : Forgery × QueryLog (SigningRequest →ₒ SigningResponse)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (SigningRequest →ₒ SigningResponse))
          (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging (spec := SigningRequest →ₒ SigningResponse) (scheme.sign secretKey))
        (adversary pk)).run
  let verified ← scheme.verify pk forgery
  return scheme.winningCondition log forgery && verified

/-- **The adversary's cost in permutation calls**: one for each of its calls of `π` or `π⁻¹`, none
for a coin or a signing request. -/
def adversaryPermutationCost : RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- **The adversary's cost in signing requests**: one for each. -/
def signingRequestCost : RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- **`securityBits` bits of SUF-CMA security in the random-permutation model**, up to
`maxSignings` signatures: every adversary that itself makes at most `q` calls of `π` and `π⁻¹`
and at most `maxSignings` signing requests, on every path whatever the answers
(`QueryCostAtMost`), wins against the lazily sampled random permutation with probability at most
`(q + slack) · 2^-securityBits`. Key generation, the signer's answers (their grinding included)
and the forgery's verification are the game's, not charged to `q`. -/
def StronglyUnforgeable
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (maxSignings slack securityBits : ℕ) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) Forgery,
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) adversaryPermutationCost q) →
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) signingRequestCost maxSignings) →
      Pr{let b ← runWithRandomPermutation (forgeryGame scheme adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanSphincs.Model

end
