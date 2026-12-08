module

public import Proof.Spec.Codec

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Rpm

/-! The signer of `Scheme/Spec.lean`, with fixed hash functions and the key of a seed, returns the
bytes of the proofs' signature. -/

theorem sign_bridge (p : Profile) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput p.params) (hH : @HashesAgree p.params H f T) (seed : MasterSeed)
    (m : Message) :
    Gen.sign H (@encSecretKey p.params p.b (@Seeded.keygenFromSeed p.params Id _ (idHash f)
        (@idShake p.params T) seed).2) (encMessage m) =
      (@Seeded.sign p.params Id _ (idHash f) (@idShake p.params T)
        (@Seeded.keygenFromSeed p.params Id _ (idHash f) (@idShake p.params T) seed).2 m).map
        (@encSignature p.params) := by
  sorry

end leanSphincs.Spec
