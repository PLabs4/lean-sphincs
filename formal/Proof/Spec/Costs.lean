module

public import Model.Costs
public import Proof.Spec.CountVerify
public import Proof.Spec.SigningCost

@[expose] public section

/-! The worst-case permutation calls of key generation and of verification of the scheme of
`Scheme/Spec.lean` (`costsAtMost`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Spec

open Model

/-- An event that fails under every fixed permutation has probability zero in the model. -/
theorem prEvent_runWithRandomPermutation_eq_zero {α : Type}
    (oa : OracleComp RandomPermutationOracles α) (p : α → Prop)
    (h : ∀ σ : Equiv.Perm KeccakState, Pr{let a ← simulateQ (permutationImpl σ) oa}[p a] = 0) :
    Pr{let a ← runWithRandomPermutation oa}[p a] = 0 := by
  refine le_antisymm ?_ zero_le
  refine (prEvent_runWithRandomPermutation_le oa (pure ()) p (fun _ ↦ False) fun σ ↦ ?_).trans ?_
  · rw [h σ]
    exact zero_le
  · simp

/-- The worst case of key generation and of verification for a profile. -/
theorem costsAtMost (p : Profile) :
    CostsAtMost (scheme p) (keygenCalls p.b) verifyCalls := by
  refine ⟨fun seed ↦ ?_, fun pk message signature ↦ ?_⟩
  · refine prEvent_runWithRandomPermutation_eq_zero _ _ fun σ ↦ ?_
    simp only [scheme, simulateQ_keygen_cost]
    have h := keygen_calls (hashesOf σ) (hashesOf_sized σ) seed.toList (by simp) p.b
      (by cases p <;> decide)
    simp [h]
  · refine prEvent_runWithRandomPermutation_eq_zero _ _ fun σ ↦ ?_
    simp only [scheme, simulateQ_verify_cost]
    have h := verify_calls_le (hashesOf σ) (hashesOf_sized σ) pk message.toList signature
    simp [Nat.not_lt.mpr h]

end leanSphincs.Spec
