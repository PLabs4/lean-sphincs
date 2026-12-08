module

public import Model.RandomPermutationModel

/-!
# A signature scheme

The syntax of a signature scheme in the random permutation model: its algorithms are computations
over the model's oracles (coins, `π` and `π⁻¹`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Model

/-- A signature scheme over the model's oracles: a seed sampler, key generation from a seed, the
signer answering a `SigningRequest` with a `SigningResponse`, the verifier of a `SignedMessage` (a message
with its signature), and the winning condition on the signing transcript and the adversary's forgery. -/
structure SignatureScheme (Seed PublicKey SecretKey SigningRequest SigningResponse SignedMessage : Type) where
  sampleSeed : ProbComp Seed
  generateKeys : Seed → OracleComp RandomPermutationOracles (PublicKey × SecretKey)
  sign : SecretKey → SigningRequest → OracleComp RandomPermutationOracles SigningResponse
  verify : PublicKey → SignedMessage → OracleComp RandomPermutationOracles Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  winningCondition : QueryLog (SigningRequest →ₒ SigningResponse) → SignedMessage → Bool

end leanSphincs.Model

end
