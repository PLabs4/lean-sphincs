module

public import Proof.Correctness.Potential

@[expose] public section

/-! Cells of Keccak-256 inputs and their potential. A cell `k` is the inputs `pt k j`, `j < B k`; a
cached answer `u` at a point of the cell weighs `g k (some u)`, an uncached point `g k none`. The
weight of a cell with a cached point is the product over its points; the potential of a cache is the
sum over the cells. When the mean weight of a fresh answer is at most the weight of an uncached
point, the potential grows in the mean by at most the weight of an untouched cell at each hash
query. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Correctness

open Model Transfer

section Cells

variable {R₁ R₂ : Type} [SampleableType R₁] [SampleableType R₂] {Cell : Type}
  (pt : Cell → ℕ → List UInt8) (B : Cell → ℕ) (g : Cell → Option R₁ → ℝ≥0∞)

/-- The cache holds an answer at a point of the cell. -/
def Touched (c : (RoSpec R₁ R₂).QueryCache) (k : Cell) : Prop :=
  ∃ j < B k, c (Sum.inl (pt k j)) ≠ none

open Classical in
/-- The weight of a cell in a cache: the product of the weights of its points, if one is cached. -/
noncomputable def cellWeight (c : (RoSpec R₁ R₂).QueryCache) (k : Cell) : ℝ≥0∞ :=
  if Touched pt B c k then ∏ j ∈ Finset.range (B k), g k (c (Sum.inl (pt k j))) else 0

/-- The potential of a cache: the weights of its cells. -/
noncomputable def cellPotential (c : (RoSpec R₁ R₂).QueryCache) : ℝ≥0∞ :=
  ∑' k, cellWeight pt B g c k

/-- Every point of the cell is cached, with weight at least one. -/
def Full (c : (RoSpec R₁ R₂).QueryCache) (k : Cell) : Prop :=
  0 < B k ∧ ∀ j < B k, c (Sum.inl (pt k j)) ≠ none ∧ 1 ≤ g k (c (Sum.inl (pt k j)))

/-- An answer cached outside a cell does not change the cell's weight. -/
theorem cellWeight_cacheQuery_of_not_mem (c : (RoSpec R₁ R₂).QueryCache)
    (t : (RoSpec R₁ R₂).Domain) (u : (RoSpec R₁ R₂).Range t) (k : Cell)
    (h : ∀ j < B k, (Sum.inl (pt k j) : (RoSpec R₁ R₂).Domain) ≠ t) :
    cellWeight pt B g (c.cacheQuery t u) k = cellWeight pt B g c k := by
  have hkey : ∀ j < B k, (c.cacheQuery t u) (Sum.inl (pt k j)) = c (Sum.inl (pt k j)) :=
    fun j hj ↦ QueryCache.cacheQuery_of_ne c u (h j hj)
  have h1 : Touched pt B (c.cacheQuery t u) k ↔ Touched pt B c k := by
    constructor <;> rintro ⟨j, hj, hne⟩
    · exact ⟨j, hj, by rwa [hkey j hj] at hne⟩
    · exact ⟨j, hj, by rwa [hkey j hj]⟩
  have h2 : ∏ j ∈ Finset.range (B k), g k ((c.cacheQuery t u) (Sum.inl (pt k j))) =
      ∏ j ∈ Finset.range (B k), g k (c (Sum.inl (pt k j))) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hkey j (Finset.mem_range.mp hj)]
  classical
  unfold cellWeight
  rw [h2]
  exact if_congr h1 rfl rfl

/-- A fresh hash query raises the potential by at most `δ` in the mean. -/
theorem cellPotential_step (δ : ℝ≥0∞)
    (hinj : ∀ k k' j j', j < B k → j' < B k' → pt k j = pt k' j' → k = k' ∧ j = j')
    (hmart : ∀ k, ∑' u, Pr{let v ← ($ᵗ R₁ : ProbComp R₁)}[v = u] * g k (some u) ≤ g k none)
    (hbase : ∀ k, 0 < B k → g k none ^ B k ≤ δ)
    (t : (RoSpec R₁ R₂).Domain) (c : (RoSpec R₁ R₂).QueryCache) (ht : c t = none) :
    ∑' u, Pr{let v ← ($ᵗ (RoSpec R₁ R₂).Range t : ProbComp ((RoSpec R₁ R₂).Range t))}[v = u] *
        cellPotential pt B g (c.cacheQuery t u) ≤ cellPotential pt B g c + δ := by
  classical
  by_cases hcell : ∃ k j, j < B k ∧ (Sum.inl (pt k j) : (RoSpec R₁ R₂).Domain) = t
  · obtain ⟨k₀, j₀, hj₀, rfl⟩ := hcell
    have hother : ∀ (u : R₁) (k : Cell), k ≠ k₀ →
        cellWeight pt B g (c.cacheQuery (Sum.inl (pt k₀ j₀)) u) k = cellWeight pt B g c k :=
      fun u k hk ↦ cellWeight_cacheQuery_of_not_mem pt B g c (Sum.inl (pt k₀ j₀)) u k
        fun j hj h ↦ hk (hinj k k₀ j j₀ hj hj₀ (Sum.inl.inj h)).1
    set P : ℝ≥0∞ := ∏ j ∈ (Finset.range (B k₀)).erase j₀, g k₀ (c (Sum.inl (pt k₀ j))) with hP
    have hnew : ∀ u : R₁, cellWeight pt B g (c.cacheQuery (Sum.inl (pt k₀ j₀)) u) k₀ =
        g k₀ (some u) * P := by
      intro u
      have htouched : Touched pt B (c.cacheQuery (Sum.inl (pt k₀ j₀)) u) k₀ :=
        ⟨j₀, hj₀, by rw [QueryCache.cacheQuery_self]; simp⟩
      unfold cellWeight
      rw [ite_eq_left htouched, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj₀),
        QueryCache.cacheQuery_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne := Finset.ne_of_mem_erase hj
      have hjB := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
      rw [QueryCache.cacheQuery_of_ne (t := Sum.inl (pt k₀ j₀)) c u
        (fun h ↦ hjne (hinj k₀ k₀ j j₀ hjB hj₀ (Sum.inl.inj h)).2)]
    have hprod : ∏ j ∈ Finset.range (B k₀), g k₀ (c (Sum.inl (pt k₀ j))) = g k₀ none * P := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj₀), ht]
    have hold : g k₀ none * P ≤ cellWeight pt B g c k₀ + δ := by
      by_cases htc : Touched pt B c k₀
      · unfold cellWeight
        rw [ite_eq_left htc, hprod]
        exact le_self_add
      · have hall : ∀ j ∈ Finset.range (B k₀), g k₀ (c (Sum.inl (pt k₀ j))) = g k₀ none := by
          intro j hj
          have : c (Sum.inl (pt k₀ j)) = none := by
            by_contra h
            exact htc ⟨j, Finset.mem_range.mp hj, h⟩
          rw [this]
        rw [← hprod, Finset.prod_congr rfl hall, Finset.prod_const, Finset.card_range]
        exact (hbase k₀ (Nat.zero_lt_of_lt hj₀)).trans le_add_self
    set R : ℝ≥0∞ := ∑' k, if k = k₀ then 0 else cellWeight pt B g c k with hR
    have hΦ : cellPotential pt B g c = cellWeight pt B g c k₀ + R :=
      tsum_eq_add_tsum_ite k₀
    have hΦ' : ∀ u : R₁, cellPotential pt B g (c.cacheQuery (Sum.inl (pt k₀ j₀)) u) =
        g k₀ (some u) * P + R := by
      intro u
      unfold cellPotential
      rw [tsum_eq_add_tsum_ite k₀, hnew u]
      congr 1
      refine tsum_congr fun k ↦ ?_
      split_ifs with hk
      · rfl
      · exact hother u k hk
    calc ∑' u : R₁, Pr{let v ← ($ᵗ R₁ : ProbComp R₁)}[v = u] *
          cellPotential pt B g (c.cacheQuery (Sum.inl (pt k₀ j₀)) u)
        = ∑' u : R₁, (Pr{let v ← ($ᵗ R₁ : ProbComp R₁)}[v = u] * g k₀ (some u) * P +
            Pr{let v ← ($ᵗ R₁ : ProbComp R₁)}[v = u] * R) :=
          tsum_congr fun u ↦ by rw [hΦ' u, mul_add, mul_assoc]
      _ = (∑' u : R₁, Pr{let v ← ($ᵗ R₁ : ProbComp R₁)}[v = u] * g k₀ (some u)) * P + R := by
          rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, tsum_prEvent_eq_one,
            one_mul]
      _ ≤ g k₀ none * P + R := add_le_add (mul_le_mul' (hmart k₀) le_rfl) le_rfl
      _ ≤ cellWeight pt B g c k₀ + δ + R := add_le_add hold le_rfl
      _ = cellPotential pt B g c + δ := by rw [hΦ, add_right_comm]
  · have hsame : ∀ u, cellPotential pt B g (c.cacheQuery t u) = cellPotential pt B g c :=
      fun u ↦ tsum_congr fun k ↦ cellWeight_cacheQuery_of_not_mem pt B g c t u k
        fun j hj h ↦ hcell ⟨k, j, hj, h⟩
    simp only [hsame, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    exact le_self_add

/-- A full cell weighs at least one. -/
theorem one_le_cellPotential_of_full (c : (RoSpec R₁ R₂).QueryCache) (k : Cell)
    (h : Full pt B g c k) : 1 ≤ cellPotential pt B g c := by
  classical
  have htouched : Touched pt B c k := ⟨0, h.1, (h.2 0 h.1).1⟩
  have hprod : 1 ≤ ∏ j ∈ Finset.range (B k), g k (c (Sum.inl (pt k j))) :=
    Finset.prod_induction _ (fun x : ℝ≥0∞ ↦ 1 ≤ x)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun j hj ↦ (h.2 j (Finset.mem_range.mp hj)).2
  calc 1 ≤ cellWeight pt B g c k := by
        unfold cellWeight
        rwa [ite_eq_left htouched]
    _ ≤ cellPotential pt B g c := le_tsum _ k

/-- The empty cache has no potential. -/
theorem cellPotential_empty : cellPotential pt B g (∅ : (RoSpec R₁ R₂).QueryCache) = 0 := by
  classical
  unfold cellPotential
  rw [tsum_eq_zero_iff]
  intro k
  unfold cellWeight
  rw [ite_eq_right]
  rintro ⟨j, -, hne⟩
  exact hne rfl

/-- A run of at most `q` hash queries from the empty cache ends with a full cell with probability at
most `q * δ`. -/
theorem prEvent_full_le {α : Type} (δ : ℝ≥0∞)
    (hinj : ∀ k k' j j', j < B k → j' < B k' → pt k j = pt k' j' → k = k' ∧ j = j')
    (hmart : ∀ k, ∑' u, Pr{let v ← ($ᵗ R₁ : ProbComp R₁)}[v = u] * g k (some u) ≤ g k none)
    (hbase : ∀ k, 0 < B k → g k none ^ B k ≤ δ)
    (X : OracleComp (World R₁ R₂) α) (q : ℕ)
    (hq : ∀ o ∈ support (crun X (∅ : (RoSpec R₁ R₂).QueryCache)), o.1.2 ≤ q) :
    Pr{let o ← crun X (∅ : (RoSpec R₁ R₂).QueryCache)}[∃ k, Full pt B g o.2 k] ≤ q * δ := by
  refine (prEvent_le_tsum_prEvent_mul_cost _ _ (fun o ↦ cellPotential pt B g o.2)
    fun o ⟨k, hk⟩ ↦ one_le_cellPotential_of_full pt B g o.2 k hk).trans ?_
  have h := tsum_potential_crun (cellPotential pt B g) δ
    (fun t c ht ↦ cellPotential_step pt B g δ hinj hmart hbase t c ht) X q ∅ hq
  rwa [cellPotential_empty, zero_add] at h

end Cells

end leanSphincs.Correctness
