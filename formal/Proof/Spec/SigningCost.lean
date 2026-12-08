module

public import Proof.Spec.Main
public import Proof.Spec.LiftCount
public import Proof.Spec.CountKeygen
public import Proof.Spec.CountSign
public import Proof.Spec.Tries
public import Proof.Signing.SearchCount

@[expose] public section

/-! The signer of `Scheme/Spec.lean` is fast: under every fixed permutation it makes at most
`signFixed` calls plus one for each search query of the proofs' signer, whose number is bounded over
the random permutation (`signsWithin_of_searches`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Spec

open Model Rpm

/-- The sponges over a fixed permutation return outputs of the right lengths. -/
theorem hashesOf_sized (σ : Equiv.Perm KeccakState) : (hashesOf σ).Sized := by
  refine ⟨fun x ↦ ?_, fun x length ↦ ?_⟩
  · simp [hashesOf, Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap]
  · simp [hashesOf]

/-- Under a fixed permutation, a slow or failed signature of the spec's signer is a failed signature
of the proofs' signer or one of more than `T` search queries. -/
theorem slow_of_counted (p : Profile) (σ : Equiv.Perm KeccakState) (T : ℕ) (s : Vector UInt8 32)
    (m : Vector UInt8 MSG_LEN)
    (h : (Gen.sign (counted (hashesOf σ)) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2
        m.toList).run.1 = none ∨
      signFixed + T < (Gen.sign (counted (hashesOf σ))
        (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 m.toList).run.2) :
    (@oldSearches p.params (@keccakOf p.params σ) (@shakeOf p.params σ)
        (@Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
          (@idShake p.params (@shakeOf p.params σ)) (decSeed s)).2 (decMessage m)).1 = none ∨
      T < (@oldSearches p.params (@keccakOf p.params σ) (@shakeOf p.params σ)
        (@Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
          (@idShake p.params (@shakeOf p.params σ)) (decSeed s)).2 (decMessage m)).2 := by
  have hk := keygen_bridge p (hashesOf σ) (@keccakOf p.params σ) (@shakeOf p.params σ)
    (hashesAgree_of p σ) (decSeed s)
  rw [encSeed_decSeed] at hk
  have hsk : (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 =
      @encSecretKey p.params p.b (@Seeded.keygenFromSeed p.params Id _
        (idHash (@keccakOf p.params σ)) (@idShake p.params (@shakeOf p.params σ)) (decSeed s)).2 :=
    congrArg Prod.snd hk
  have hvalue := sign_value p σ s m
  rw [← sign_counted_fst] at hvalue
  have hcalls := sign_calls_le (hashesOf σ) (hashesOf_sized σ)
    (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2
    (keygen_wellFormed (hashesOf σ) (hashesOf_sized σ) s.toList (by simp) p.b) m.toList (by simp)
  by_cases hold : (@oldSearches p.params (@keccakOf p.params σ) (@shakeOf p.params σ)
      (@Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
        (@idShake p.params (@shakeOf p.params σ)) (decSeed s)).2 (decMessage m)).1 = none
  · exact Or.inl hold
  · have htries := signTries_le_searches p (hashesOf σ) (@keccakOf p.params σ)
      (@shakeOf p.params σ) (hashesAgree_of p σ) (decSeed s) (decMessage m) hold
    rw [encMessage_decMessage, ← hsk] at htries
    rcases h with h | h
    · refine absurd ?_ hold
      rw [@oldSearches_fst p.params]
      rw [h] at hvalue
      exact Option.map_eq_none_iff.mp hvalue.symm
    · right
      omega

/-- A bound on the search queries of the proofs' signer over the permutation is a bound on the
permutation calls of the signer of `Scheme/Spec.lean`. -/
theorem signsWithin_of_searches (p : Profile) (T : ℕ) (ε : ℝ≥0∞)
    (h : ∀ message : Message, Pr{let out ← runWithRandomPermutation (do
          let seed ← liftM (@rpmScheme p.params).sampleSeed
          let keys ← (@rpmScheme p.params).generateKeys seed
          @Signing.signSearches p.params keys.2 message)}[out.1 = none ∨ T < out.2] ≤ ε) :
    SignsWithin (scheme p) (signFixed + T) ε := by
  intro request
  refine le_trans ?_ (h (decMessage request))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  let N : Vector UInt8 32 → Option Bytes × ℕ := fun s ↦
    (Gen.sign (counted (hashesOf σ)) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2
      request.toList).run
  let O : MasterSeed → Option (@Signature p.params) × ℕ := fun s ↦
    @oldSearches p.params (@keccakOf p.params σ) (@shakeOf p.params σ)
      (@Seeded.keygenFromSeed p.params Id _ (idHash (@keccakOf p.params σ))
        (@idShake p.params (@shakeOf p.params σ)) s).2 (decMessage request)
  have hN : simulateQ (permutationImpl σ) (do
      let seed ← liftM (scheme p).sampleSeed
      let (_, secretKey) ← (scheme p).generateKeys seed
      withQueryCost permutationCallCost ((scheme p).sign secretKey request)) =
      (scheme p).sampleSeed >>= fun s ↦ pure (N s) := by
    simp only [scheme, simulateQ_bind, simulateQ_permutationImpl_liftM, simulateQ_keygen,
      simulateQ_sign_cost, pure_bind, N]
  have hO : simulateQ (permutationImpl σ) (do
      let seed ← liftM (@rpmScheme p.params).sampleSeed
      let keys ← (@rpmScheme p.params).generateKeys seed
      @Signing.signSearches p.params keys.2 (decMessage request)) =
      (@rpmScheme p.params).sampleSeed >>= fun s ↦ pure (O s) := by
    simp only [simulateQ_bind, simulateQ_permutationImpl_liftM, @simulateQ_rpm_keygen p.params,
      pure_bind, Signing.signSearches, @simulateQ_permutationImpl_twoHash p.params, O, oldSearches]
    rfl
  rw [hN, hO]
  have hstep : ∀ s, Pr{let out ← (pure (N s) : ProbComp _)}[out.1 = none ∨ signFixed + T < out.2] ≤
      Pr{let out ← (pure (O (decSeed s)) : ProbComp _)}[out.1 = none ∨ T < out.2] := by
    intro s
    by_cases hev : (N s).1 = none ∨ signFixed + T < (N s).2
    · have := slow_of_counted p σ T s request hev
      simp [hev, this, O]
    · simp [hev]
  calc Pr{let out ← (scheme p).sampleSeed >>= fun s ↦ pure (N s)}[
        out.1 = none ∨ signFixed + T < out.2]
      ≤ Pr{let out ← (scheme p).sampleSeed >>= fun s ↦ pure (O (decSeed s))}[
          out.1 = none ∨ T < out.2] := prEvent_bind_mono_of_forall_le _ _ _ _ _ hstep
    _ = Pr{let out ← (@rpmScheme p.params).sampleSeed >>= fun s ↦ pure (O s)}[
          out.1 = none ∨ T < out.2] := by
        have h := (decSeed_uniform.bind_left fun s ↦ (pure (O s) : ProbComp _)).prEvent_eq
          fun out ↦ out.1 = none ∨ T < out.2
        rw [bind_map_left] at h
        exact h

end leanSphincs.Spec
