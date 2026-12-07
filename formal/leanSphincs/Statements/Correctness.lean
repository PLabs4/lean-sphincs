module

public import leanSphincs.Proof.Scheme.Correctness

@[expose] public section

/-!
# leanSphincs: correctness

For every parameter set, every hash function (any answer function `f` of the hash oracle) and every
seed: a signature that the signer returns for a message verifies under the public key of the same
seed. The signer may return no signature (`none`) when one of its searches reaches its limit of
`2^32` attempts; that event is not bounded here.
-/

namespace leanSphincs

open OracleComp Concrete Seeded

/-- **Correctness**: a signature that the signer returns verifies. -/
theorem correctness [Params] [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (publicKey : PublicKey) (secretKey : Seeded.SecretKey) (message : Message) (signature : Signature)
    (hkey : evalWithAnswerFn f (Seeded.keygenFromSeed seed) = (publicKey, secretKey))
    (hsign : evalWithAnswerFn f (Seeded.sign secretKey message
      : OracleComp HashSpec (Option Signature)) = some signature) :
    evalWithAnswerFn f (Concrete.verify publicKey message signature
      : OracleComp HashSpec Bool) = true :=
  Completeness.correct f seed publicKey secretKey message signature hkey hsign

end leanSphincs
