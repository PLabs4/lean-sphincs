module

public import Proof.Spec.Main
public import Proof.Spec.LiftCount
public import Proof.Spec.CountKeygen
public import Proof.Spec.CountSign
public import Proof.Spec.Tries
public import Proof.Signing.Transfer

@[expose] public section

/-! The signer of `Scheme/Spec.lean` is fast: under every fixed permutation it makes at most
`signFixed` calls plus one for each search query of the proofs' signer (`slow_of_counted`); the number
of search queries is bounded in `Proof/Adaptive/`. -/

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

end leanSphincs.Spec
