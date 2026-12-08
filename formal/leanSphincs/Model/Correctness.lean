module

public import leanSphincs.Model.SignatureScheme

/-!
# Correctness of a signature scheme

What it means for a signature scheme (`SignatureScheme`) to be correct in the random permutation
model: the keys generated from a seed, the signer's answer to a request and the verifier agree,
whatever the permutation.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}

/-- **The round trip of a signature scheme**: key generation from a seed, the signer on a request,
and the verifier on what `claim` makes of the request and the signer's answer (the message with its
signature), or acceptance when `claim` gives nothing (the answer carries no signature: a signer that
may give up). The three algorithms run over the same oracles. -/
def roundTrip
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (claim : SigningRequest → SigningResponse → Option Forgery) (seed : Seed)
    (request : SigningRequest) : OracleComp RandomPermutationOracles Bool := do
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey request
  match claim request response with
  | some forgery => scheme.verify publicKey forgery
  | none => pure true

/-- **Correctness of a signature scheme** in the random permutation model: for every seed and every
request, the round trip run against the lazily sampled random permutation accepts with probability
one. -/
def Correct
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (claim : SigningRequest → SigningResponse → Option Forgery) : Prop :=
  ∀ (seed : Seed) (request : SigningRequest),
    Pr{let accepted ← runWithRandomPermutation (roundTrip scheme claim seed request)}[
      accepted = true] = 1

end leanSphincs.Model

end
