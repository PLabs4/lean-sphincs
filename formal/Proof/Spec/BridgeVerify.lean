module

public import Proof.Spec.Codec

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Rpm

/-! The verifier of `Scheme/Spec.lean`, with fixed hash functions, is the proofs' verifier on the
decoded key, message and signature. -/

theorem verify_bridge (p : Profile) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput p.params) (hH : @HashesAgree p.params H f T)
    (pk : @PublicKey p.params) (m : Message) (σ : @Signature p.params) :
    Gen.verify H (@encPublicKey p.params pk) (encMessage m) (@encSignature p.params σ) =
      @Concrete.verify p.params Id _ (idHash f) pk m σ := by
  sorry

end leanSphincs.Spec
