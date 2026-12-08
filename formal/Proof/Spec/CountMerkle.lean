module

public import Proof.Spec.CountBlocks

@[expose] public section

/-! The levels and the permutation calls of `merkle`, with a node function that makes one call and
returns `N` bytes on two hash values. -/

namespace leanSphincs.Spec

variable (node : ℕ → ℕ → Bytes → Counted Bytes)
  (hnode : ∀ z i x, x.length = 2 * N → (node z i x).1.length = N ∧ (node z i x).2 = 1)

include hnode in
/-- The levels up to height `h` of a tree on `2^h₀` leaves of `N` bytes, and their calls. -/
theorem merkle_upTo (h₀ : ℕ) (leaves : List Bytes) (hl : leaves.length = 2 ^ h₀)
    (hleaf : ∀ x ∈ leaves, x.length = N) :
    ∀ h, h ≤ h₀ →
      (Gen.merkle node h leaves).1.length = h + 1 ∧
      (∀ z, z ≤ h → ((Gen.merkle node h leaves).1.getD z []).length = 2 ^ (h₀ - z) ∧
        ∀ x ∈ (Gen.merkle node h leaves).1.getD z [], x.length = N) ∧
      (Gen.merkle node h leaves).2 + 2 ^ (h₀ - h) = 2 ^ h₀
  | 0, _ => by
      rw [Gen.merkle]
      refine ⟨rfl, fun z hz ↦ ?_, by simp [Counted.pure_snd]⟩
      obtain rfl : z = 0 := by omega
      exact ⟨hl, hleaf⟩
  | h + 1, hh => by
      obtain ⟨h1, h2, h3⟩ := merkle_upTo h₀ leaves hl hleaf h (by omega)
      have hpow : 2 ^ (h₀ - h) = 2 * 2 ^ (h₀ - (h + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [Gen.merkle]
      generalize Gen.merkle node h leaves = r at h1 h2 h3 ⊢
      obtain ⟨h4, h5⟩ := h2 h le_rfl
      rw [getD_eq_getLastD _ _ _ h1] at h4 h5
      have hn : ∀ i ∈ List.range ((r.1.getLastD []).length / 2),
          (node (h + 1) i ((r.1.getLastD []).getD (2 * i) [] ++
            (r.1.getLastD []).getD (2 * i + 1) [])).1.length = N ∧
          (node (h + 1) i ((r.1.getLastD []).getD (2 * i) [] ++
            (r.1.getLastD []).getD (2 * i + 1) [])).2 = 1 :=
        fun i hi ↦ hnode _ _ _ (pair_length _ h5 i (List.mem_range.mp hi))
      simp only [Counted.bind_fst, Counted.bind_snd, Counted.pure_fst, Counted.pure_snd,
        Counted.mapM_fst, Nat.add_zero]
      rw [Counted.mapM_snd_const _ 1 _ (fun i hi ↦ (hn i hi).2), List.length_range, h4]
      refine ⟨by rw [List.length_append, h1, List.length_singleton], fun z hz ↦ ?_, by omega⟩
      rcases Nat.lt_or_ge z (h + 1) with hz' | hz'
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact h2 z (by omega)
      · obtain rfl : z = h + 1 := by omega
        rw [List.getD_append_right _ _ _ _ (by omega), h1, Nat.sub_self, List.getD_cons_zero]
        refine ⟨by rw [List.length_map, List.length_range]; omega, fun x hx ↦ ?_⟩
        rw [List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact (hn i (h4 ▸ hi)).1

include hnode in
/-- The levels of a tree on `2^h` leaves of `N` bytes: `h + 1` levels, level `z` of `2^(h - z)`
nodes of `N` bytes. -/
theorem merkle_shape (h : ℕ) (leaves : List Bytes) (hl : leaves.length = 2 ^ h)
    (hleaf : ∀ x ∈ leaves, x.length = N) :
    (Gen.merkle node h leaves).1.length = h + 1 ∧
      ∀ z, z ≤ h → ((Gen.merkle node h leaves).1.getD z []).length = 2 ^ (h - z) ∧
        ∀ x ∈ (Gen.merkle node h leaves).1.getD z [], x.length = N :=
  have key := merkle_upTo node hnode h leaves hl hleaf h le_rfl
  ⟨key.1, key.2.1⟩

include hnode in
/-- A tree on `2^h` leaves makes `2^h - 1` calls. -/
theorem merkle_calls (h : ℕ) (leaves : List Bytes) (hl : leaves.length = 2 ^ h)
    (hleaf : ∀ x ∈ leaves, x.length = N) : (Gen.merkle node h leaves).2 = 2 ^ h - 1 := by
  have key := (merkle_upTo node hnode h leaves hl hleaf h le_rfl).2.2
  rw [Nat.sub_self, pow_zero] at key
  omega

end leanSphincs.Spec
