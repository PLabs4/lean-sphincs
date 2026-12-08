module

public import leanSphincs.Model.RandomPermutationModel

/-!
# A signature scheme

The syntax of a signature scheme in the random permutation model (`SignatureScheme`): its
algorithms are computations over the model's oracles (`RandomPermutationOracles`: coins, `π` and
`π⁻¹`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Model

/-- **A signature scheme** over the model's oracles: a seed sampler, key generation from a seed, the
signer answering a request `SigningRequest` with `SigningResponse`, the verifier of a claimed
forgery `Forgery`, and the winning condition on the signing transcript and the forgery. Key
generation, the signer and the verifier are computations with coins and the permutation: a
hash-based scheme hashes with Keccak-256 and SHAKE256 over `π`. -/
structure SignatureScheme (Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type) where
  sampleSeed : ProbComp Seed
  generateKeys : Seed → OracleComp RandomPermutationOracles (PublicKey × SecretKey)
  sign : SecretKey → SigningRequest → OracleComp RandomPermutationOracles SigningResponse
  verify : PublicKey → Forgery → OracleComp RandomPermutationOracles Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  winningCondition : QueryLog (SigningRequest →ₒ SigningResponse) → Forgery → Bool

end leanSphincs.Model

end
