module

public import Proof.Spec.Transport
public import Proof.Spec.LiftRpm
public import Proof.Spec.Decode
public import Proof.Spec.BridgeVerify
public import Proof.Spec.BridgeKeygen
public import Proof.Spec.BridgeSign

@[expose] public section

/-! The scheme of `Scheme/Spec.lean` is the proofs' scheme `Rpm.rpmScheme` in the byte encoding
(`encoding`), so security and correctness carry over (`stronglyUnforgeable_of_rpm`, `correct`). -/

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Model Rpm

/-- The verifier accepts only a message of 36 bytes and a signature of `SIG` bytes. -/
theorem verify_lengths (H : Hashes Id) (pk m sig : Bytes)
    (h : Id.run (Gen.verify H pk m sig) = true) : m.length = MSG_LEN ∧ sig.length = SIG := by
  unfold Gen.verify at h
  split at h
  · cases h
  · rename_i hlen
    exact ⟨by_contra fun h' ↦ hlen (.inr (.inl h')), by_contra fun h' ↦ hlen (.inr (.inr h'))⟩

/-- Under a fixed permutation, the public key of a seed is the encoding of the proofs' public key. -/
theorem keys_fst (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32) :
    (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1 =
      @encPublicKey p.params (@Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
        (@idShake p.params (@shakeOf p.params σ)) (decSeed s)).1 := by
  have h := keygen_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p σ) (decSeed s)
  rw [encSeed_decSeed] at h
  exact congrArg Prod.fst h

/-- Under a fixed permutation, what the signer returns under the key of a seed is the encoding of
what the proofs' signer returns. -/
theorem sign_value (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (m : Vector UInt8 MSG_LEN) :
    Id.run (Gen.sign (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 m.toList) =
      Option.map (@encSignature p.params) (@Seeded.sign p.params Id _ (idHash (@keccakOf p.params σ))
        (@idShake p.params (@shakeOf p.params σ))
        (@Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
          (@idShake p.params (@shakeOf p.params σ)) (decSeed s)).2 (decMessage m)) := by
  have hk := keygen_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p σ) (decSeed s)
  rw [encSeed_decSeed] at hk
  have hs := sign_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p σ) (decSeed s)
    (decMessage m)
  rw [encMessage_decMessage] at hs
  rw [← hs]
  simp only [Id.run]
  rw [hk]

/-- The scheme of a profile as the byte encoding of the proofs' scheme. -/
noncomputable def encoding (p : Profile) : Model.Encoding (@rpmScheme p.params) (scheme p) where
  seed := decSeed
  publicKey := @encPublicKey p.params
  request := decMessage
  response := Option.map (@encSignature p.params)
  forgery := fun f ↦
    @leanSphincs.SignedMessage.mk p.params (decMessageBytes f.message) (decSignature p f.signature)
  seed_uniform := decSeed_uniform
  keysOld := fun σ s ↦ @Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
    (@idShake p.params (@shakeOf p.params σ)) s
  signOld := fun σ sk m ↦ @Seeded.sign p.params Id _ (idHash (@keccakOf p.params σ))
    (@idShake p.params (@shakeOf p.params σ)) sk m
  verifyOld := fun σ pk (f : @leanSphincs.SignedMessage p.params) ↦
    @Concrete.verify p.params Id _ (idHash (@keccakOf p.params σ)) pk
      (@leanSphincs.SignedMessage.message p.params f) (@leanSphincs.SignedMessage.signature p.params f)
  keysNew := fun σ s ↦ Id.run (Gen.keygen (hashesOf σ) s.toList p.b)
  signNew := fun σ sk m ↦ Id.run (Gen.sign (hashesOf σ) sk m.toList)
  verifyNew := fun σ pk f ↦ Id.run (Gen.verify (hashesOf σ) pk f.message f.signature)
  keysOld_eq := @simulateQ_rpm_keygen p.params
  signOld_eq := @simulateQ_rpm_sign p.params
  verifyOld_eq := @simulateQ_rpm_verify p.params
  keysNew_eq := fun σ s ↦ simulateQ_keygen σ s.toList p.b
  signNew_eq := fun σ sk m ↦ simulateQ_sign σ sk m.toList
  verifyNew_eq := fun σ pk f ↦ simulateQ_verify σ pk f.message f.signature
  publicKey_eq := keys_fst p
  sign_eq := sign_value p

/-- Security of the proofs' scheme is security of the scheme of `Scheme/Spec.lean`. -/
theorem stronglyUnforgeable_of_rpm (p : Profile) {slack securityBits : ℕ}
    (h : StronglyUnforgeable (@rpmScheme p.params) (@signatureLimit p.params) slack securityBits) :
    StronglyUnforgeable (scheme p) p.limit slack securityBits := by
  have hlimit : @signatureLimit p.params = p.limit := by cases p <;> rfl
  rw [hlimit] at h
  refine (encoding p).stronglyUnforgeable (fun σ pk f L hv hw ↦ ?_) h
  dsimp only [encoding] at hv hw ⊢
  obtain ⟨hm, hsig⟩ := verify_lengths _ _ _ _ hv
  have hv' : Id.run (Gen.verify (hashesOf σ) (@encPublicKey p.params pk)
      (encMessage (decMessageBytes f.message))
      (@encSignature p.params (decSignature p f.signature))) = true := by
    rw [encMessage_decMessageBytes _ hm, encSignature_decSignature p _ hsig]
    exact hv
  rw [verify_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ)
    (hashesAgree_of p σ)] at hv'
  refine ⟨hv', ?_⟩
  simp only [scheme, decide_eq_true_eq, List.length_map] at hw
  simp only [rpmScheme, decide_eq_true_eq, SigningTranscript.Valid, SigningTranscript.Contains,
    List.length_map, hlimit]
  refine ⟨hw.1, ?_⟩
  rintro ⟨entry, hentry, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hentry
  refine hw.2 ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · have := congrArg encMessage h1
    rwa [encMessage_decMessage, encMessage_decMessageBytes _ hm] at this
  · show Option.map (@encSignature p.params) x.2 = some f.signature
    rw [show x.2 = some (decSignature p f.signature) from h2, Option.map_some,
      encSignature_decSignature p _ hsig]

/-- The scheme of `Scheme/Spec.lean` is correct: a signature that the signer returns verifies. -/
theorem correct (p : Profile) :
    Correct (scheme p) (fun message response ↦
      response.map fun signature ↦ (⟨message.toList, signature⟩ : SignedMessage)) := by
  refine (encoding p).correct
    (fun message response ↦ response.map fun signature ↦
      @leanSphincs.SignedMessage.mk p.params message signature)
    _ (fun σ pk m r f' hc ↦ ?_) (@rpmScheme_correct p.params)
  dsimp only [encoding] at hc ⊢
  rcases r with _ | sig
  · cases hc
  · refine ⟨@leanSphincs.SignedMessage.mk p.params (decMessage m) sig, rfl, fun hv ↦ ?_⟩
    obtain rfl : f' = ⟨m.toList, @encSignature p.params sig⟩ := (Option.some.inj hc).symm
    dsimp only at hv ⊢
    rw [← encMessage_decMessage m,
      verify_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ) (hashesAgree_of p σ)]
    exact hv

end leanSphincs.Spec
