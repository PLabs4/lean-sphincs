module

public import Model.SignatureScheme

/-!
# Correctness of a signature scheme

A scheme is correct in the random permutation model when, for every seed and every message, a
signature that the signer returns verifies under the keys of that seed.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The round trip: key generation from a seed, the signer on a message, and the verifier on the
message and the signature. It accepts when the signer returned no signature. -/
def roundTrip (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) (seed : Seed)
    (message : Message) : OracleComp RandomPermutationOracles Bool := do
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey message
  match response with
  | some signature => scheme.verify publicKey message signature
  | none => pure true

/-- Correctness: for every seed and every message, the round trip run against the lazily sampled
random permutation accepts with probability one. -/
def Correct (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) : Prop :=
  ∀ (seed : Seed) (message : Message),
    Pr{let accepted ← runWithRandomPermutation (roundTrip scheme seed message)}[
      accepted = true] = 1

end leanSphincs.Model

end
