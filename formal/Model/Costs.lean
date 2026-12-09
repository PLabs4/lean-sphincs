module

public import Model.SignatureScheme

/-!
# The costs of the honest parties

The work of the honest parties, in calls of `π`. The worst case of key generation, of one signature
and of one verification, with probability one over the random permutation (`CostsAtMost`). A
signature within a number of calls, except with a small probability over the seed and the random
permutation (`SignsWithin`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The honest parties' worst case: with probability one over the random permutation, key generation
from any seed makes at most `keygenCalls` calls of `π`, a signature under the key of any seed at most
`signCalls`, and a verification of any message and signature at most `verifyCalls`. -/
structure CostsAtMost
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (keygenCalls signCalls verifyCalls : ℕ) : Prop where
  keygen : ∀ seed : Seed,
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.generateKeys seed))}[keygenCalls < out.2] = 0
  sign : ∀ (seed : Seed) (message : Message),
    Pr{let out ← runWithRandomPermutation (do
        let (_, secretKey) ← scheme.generateKeys seed
        withQueryCost permutationCallCost (scheme.sign secretKey message))}[signCalls < out.2] = 0
  verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.verify publicKey message signature))}[
      verifyCalls < out.2] = 0

/-- Signing within `calls` permutation calls except with probability `failure`: for every message,
after key generation from a uniform seed, the signer returns no signature or makes more than `calls`
calls of `π` with probability at most `failure`, over the seed and the random permutation. -/
def SignsWithin
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (calls : ℕ) (failure : ℝ≥0∞) : Prop :=
  ∀ message : Message,
    Pr{let out ← runWithRandomPermutation (do
        let seed ← liftM scheme.sampleSeed
        let (_, secretKey) ← scheme.generateKeys seed
        withQueryCost permutationCallCost (scheme.sign secretKey message))}[
      out.1 = none ∨ calls < out.2] ≤ failure

end leanSphincs.Model

end
