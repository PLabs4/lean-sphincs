module

public import Model.SigningCost

/-!
# The costs of the honest parties

The worst case of key generation, of one signature and of one verification, in calls of `π`, with
probability one over the random permutation.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage : Type}

/-- The honest parties' worst case: with probability one over the random permutation, key generation
from any seed makes at most `keygenCalls` calls of `π`, a signature under the key of any seed at most
`signCalls`, and a verification of any signed message at most `verifyCalls`. -/
structure CostsAtMost
    (scheme : SignatureScheme Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage)
    (keygenCalls signCalls verifyCalls : ℕ) : Prop where
  keygen : ∀ seed : Seed,
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.generateKeys seed))}[keygenCalls < out.2] = 0
  sign : ∀ (seed : Seed) (request : SigningRequest),
    Pr{let out ← runWithRandomPermutation (do
        let (_, secretKey) ← scheme.generateKeys seed
        withQueryCost permutationCallCost (scheme.sign secretKey request))}[signCalls < out.2] = 0
  verify : ∀ (publicKey : PublicKey) (signed : SignedMessage),
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.verify publicKey signed))}[verifyCalls < out.2] = 0

end leanSphincs.Model

end
