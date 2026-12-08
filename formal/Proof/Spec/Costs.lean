module

public import Model.Costs
public import Proof.Spec.CountVerify
public import Proof.Spec.SigningCost

@[expose] public section

/-! The worst-case permutation calls of the scheme of `Scheme/Spec.lean` (`costsAtMost`). -/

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

theorem randomizerTries_le_fuel (H : Hashes Id) (sk : SecretKey) (m : Bytes) :
    ∀ attempts R, randomizerTries H sk m attempts R ≤ attempts
  | 0, _ => le_rfl
  | attempts + 1, R => by
      rw [randomizerTries]
      split
      · omega
      · have := randomizerTries_le_fuel H sk m attempts ((R + 1) % 2 ^ (8 * N))
        omega

theorem counterTries_le_fuel (H : Hashes Id) (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    ∀ attempts c, counterTries H P layer tree leaf M attempts c ≤ attempts
  | 0, _ => le_rfl
  | attempts + 1, c => by
      rw [counterTries]
      split
      · omega
      · have := counterTries_le_fuel H P layer tree leaf M attempts (c + 1)
        omega

theorem layerTries_le (H : Hashes Id) (sk : SecretKey) (index layer : ℕ) (M : Bytes) :
    layerTries H sk index layer M ≤ ATTEMPTS := by
  unfold layerTries
  exact counterTries_le_fuel H sk.P layer _ _ M _ 0

/-- A signature makes at most `4 · 2^32` search attempts. -/
theorem signTries_le (H : Hashes Id) (sk : SecretKey) (m : Bytes) :
    signTries H sk m ≤ 4 * ATTEMPTS := by
  have h0 : ∀ R, randomizerTries H sk m ATTEMPTS R ≤ ATTEMPTS := fun R ↦
    randomizerTries_le_fuel H sk m _ R
  have hl := layerTries_le H sk
  unfold signTries
  simp only [Id.run, bind, pure]
  generalize Gen.randomizer H sk m ATTEMPTS _ = r
  generalize ha : randomizerTries H sk m ATTEMPTS _ = a
  have ha' : a ≤ ATTEMPTS := ha ▸ h0 _
  rcases r with _ | ⟨R, index, indices⟩
  · exact ha'.trans (by omega)
  · dsimp only
    generalize Gen.forsSign H sk.P sk.S _ _ indices = fs
    rcases fs with ⟨M, sig⟩
    dsimp only
    have h0 := hl index 0 M
    generalize Gen.signLayer H sk index 0 M = l0
    rcases l0 with _ | ⟨s0, M1⟩
    · dsimp only
      omega
    · dsimp only
      have h1 := hl index 1 M1
      generalize Gen.signLayer H sk index 1 M1 = l1
      rcases l1 with _ | ⟨s1, M2⟩
      · dsimp only
        omega
      · dsimp only
        have h2 := hl index 2 M2
        omega

/-- The most permutation calls of one signature: every search to its limit. -/
def signCalls : ℕ := signFixed + 4 * ATTEMPTS

/-- The honest parties' worst case for a profile. -/
theorem costsAtMost (p : Profile) :
    CostsAtMost (scheme p) (keygenCalls p.b) signCalls verifyCalls := by
  refine ⟨fun seed ↦ ?_, fun seed request ↦ ?_, fun pk message signature ↦ ?_⟩
  · refine prEvent_runWithRandomPermutation_eq_zero _ _ fun σ ↦ ?_
    simp only [scheme, simulateQ_keygen_cost]
    have h := keygen_calls (hashesOf σ) (hashesOf_sized σ) seed.toList (by simp) p.b
      (by cases p <;> decide)
    simp [h]
  · refine prEvent_runWithRandomPermutation_eq_zero _ _ fun σ ↦ ?_
    simp only [scheme, simulateQ_bind, simulateQ_keygen, simulateQ_sign_cost, pure_bind]
    have h := sign_calls_le (hashesOf σ) (hashesOf_sized σ)
      (Id.run (Gen.keygen (hashesOf σ) seed.toList p.b)).2
      (keygen_wellFormed (hashesOf σ) (hashesOf_sized σ) seed.toList (by simp) p.b)
      request.toList (by simp)
    have h' := signTries_le (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) seed.toList p.b)).2
      request.toList
    have : ¬ signCalls < (Gen.sign (counted (hashesOf σ))
        (Id.run (Gen.keygen (hashesOf σ) seed.toList p.b)).2 request.toList).run.2 := by
      unfold signCalls
      omega
    simp [this]
  · refine prEvent_runWithRandomPermutation_eq_zero _ _ fun σ ↦ ?_
    simp only [scheme, simulateQ_verify_cost]
    have h := verify_calls_le (hashesOf σ) (hashesOf_sized σ) pk message.toList signature
    simp [Nat.not_lt.mpr h]

end leanSphincs.Spec
