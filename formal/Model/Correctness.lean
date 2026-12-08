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

variable {Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage : Type}

/-- The round trip: key generation from a seed, the signer on a request, and the verifier on the
signed message that `toSigned` makes of the request and the answer. It accepts when `toSigned` gives
nothing: the signer returned no signature. -/
def roundTrip
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage)
    (toSigned : SigningRequest → SigningResponse → Option SignedMessage) (seed : Seed)
    (request : SigningRequest) : OracleComp RandomPermutationOracles Bool := do
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey request
  match toSigned request response with
  | some signed => scheme.verify publicKey signed
  | none => pure true

/-- Correctness: for every seed and every request, the round trip run against the lazily sampled
random permutation accepts with probability one. -/
def Correct
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage)
    (toSigned : SigningRequest → SigningResponse → Option SignedMessage) : Prop :=
  ∀ (seed : Seed) (request : SigningRequest),
    Pr{let accepted ← runWithRandomPermutation (roundTrip scheme toSigned seed request)}[
      accepted = true] = 1

end leanSphincs.Model

end
