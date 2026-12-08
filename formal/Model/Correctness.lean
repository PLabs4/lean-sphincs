module

public import Model.SignatureScheme

/-!
# Correctness of a signature scheme

A scheme is correct in the random permutation model when, for every seed and every request, what the
signer answers verifies under the keys of that seed.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}

/-- The round trip: key generation from a seed, the signer on a request, and the verifier on what
`claim` makes of the request and the answer (the message with its signature). It accepts when `claim`
gives nothing: the signer returned no signature. -/
def roundTrip
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (claim : SigningRequest → SigningResponse → Option Forgery) (seed : Seed)
    (request : SigningRequest) : OracleComp RandomPermutationOracles Bool := do
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey request
  match claim request response with
  | some forgery => scheme.verify publicKey forgery
  | none => pure true

/-- Correctness: for every seed and every request, the round trip run against the lazily sampled
random permutation accepts with probability one. -/
def Correct
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (claim : SigningRequest → SigningResponse → Option Forgery) : Prop :=
  ∀ (seed : Seed) (request : SigningRequest),
    Pr{let accepted ← runWithRandomPermutation (roundTrip scheme claim seed request)}[
      accepted = true] = 1

end leanSphincs.Model

end
