module

public import Proof.Signing.Costed

@[expose] public section

/-! The rules of the potential `Pot`: composition, computations of bounded cost, a search over fresh
inputs, and Markov's inequality at the end. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params] {z : ℝ≥0∞} {α β : Type}

theorem roRun_pure (a : α) (c : Cache) :
    roRun (pure a : OracleComp TwoHash α) c = pure (a, c) := by
  simp [roRun]

theorem roRun_bind (oa : OracleComp TwoHash α) (f : α → OracleComp TwoHash β) (c : Cache) :
    roRun (oa >>= f) c = roRun oa c >>= fun o ↦ roRun (f o.1) o.2 := by
  simp only [roRun, simulateQ_bind, StateT.run_bind]

theorem roRun_map (f : α → β) (oa : OracleComp TwoHash α) (c : Cache) :
    roRun (f <$> oa) c = (fun o ↦ (f o.1, o.2)) <$> roRun oa c := by
  simp only [roRun, simulateQ_map, StateT.run_map]

theorem run_pure (a : α) (c : Cache) :
    run (pure a : OracleComp TwoHash α) c = pure (((a, 0), 0), c) := by
  simp only [run, withQueryCost_pure, roRun_pure]

/-- A run of a bind: the counts add. -/
theorem run_bind (oa : OracleComp TwoHash α) (f : α → OracleComp TwoHash β) (c : Cache) :
    run (oa >>= f) c = run oa c >>= fun o ↦
      (fun o' ↦ (((o'.1.1.1, o.1.1.2 + o'.1.1.2), o.1.2 + o'.1.2), o'.2)) <$>
        run (f o.1.1.1) o.2 := by
  unfold run
  rw [withQueryCost_bind, withQueryCost_bind, roRun_bind]
  refine bind_congr fun o ↦ ?_
  simp only [withQueryCost_bind, withQueryCost_pure, roRun_bind, roRun_pure, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, add_zero]
  rfl

/-- A run that starts with a hash call. -/
theorem run_query_bind (t : TwoHash.Domain) (f : TwoHash.Range t → OracleComp TwoHash α)
    (c : Cache) :
    run (liftM (TwoHash.query t) >>= f) c = roRun (liftM (TwoHash.query t)) c >>= fun u ↦
      (fun o ↦ (((o.1.1.1, searchWeight t + o.1.1.2), weight t + o.1.2), o.2)) <$>
        run (f u.1) u.2 := by
  unfold run
  rw [withQueryCost_query_bind, withQueryCost_query_bind, roRun_bind]
  refine bind_congr fun u ↦ ?_
  simp only [withQueryCost_bind, withQueryCost_pure, roRun_bind, roRun_pure, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, add_zero]
  rfl

/-- One hash call changes the cache at its own key only. -/
theorem keysIn_roRun_query {C : Set HashInput} (t : TwoHash.Domain) (c : Cache) (hc : KeysIn C c)
    (ht : ∀ x, t = .inl x → x ∈ C) :
    ∀ u ∈ support (roRun (liftM (TwoHash.query t) : OracleComp TwoHash (TwoHash.Range t)) c),
      KeysIn C u.2 := by
  intro u hu
  unfold roRun at hu
  rw [simulateQ_spec_query] at hu
  rcases t with x | ⟨m, k⟩
  · have h := roStep_support (hs := RoSpec HashOutput ShakeOutput) (.inl x) c
      (by rw [← run_hq]; exact hu)
    intro x' hx'
    by_cases hxx : x' = x
    · subst hxx; exact ht _ rfl
    · rw [h.2.2 (Sum.inl x') (by simpa using hxx)] at hx'
      exact hc x' hx'
  · simp only [hashW, simulateQ_map, StateT.run_map, support_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have h := roStep_support (hs := RoSpec HashOutput ShakeOutput) (.inr m) c
      (by rw [← run_hq]; exact hv)
    intro x' hx'
    rw [h.2.2 (Sum.inl x') (by simp)] at hx'
    exact hc x' hx'

theorem AllIn.head {A : Set HashInput} {x : HashInput}
    {k : TwoHash.Range (.inl x) → OracleComp TwoHash α}
    (h : AllIn A (liftM (TwoHash.query (.inl x)) >>= k)) : x ∈ A :=
  ((isQueryBound_query_bind_iff _ _ _ _ _).mp h).1

theorem AllIn.tail {A : Set HashInput} {t : TwoHash.Domain}
    {k : TwoHash.Range t → OracleComp TwoHash α}
    (h : AllIn A (liftM (TwoHash.query t) >>= k)) (u : TwoHash.Range t) : AllIn A (k u) :=
  ((isQueryBound_query_bind_iff _ _ _ _ _).mp h).2 u

theorem searchWeight_le_weight (t : TwoHash.Domain) : searchWeight t ≤ weight t := by
  rcases t with x | ⟨m, k⟩
  · simp only [searchWeight, weight, hashPermutationCost]
    split <;> omega
  · simp [searchWeight]

/-- A computation of cost at most `B` on inputs in `A`: the keys stay in a class containing `A`, the
cost is at most `B`, the search queries at most the cost, and none if `A` has no search input. -/
theorem run_support {A C : Set HashInput} (hA : A ⊆ C) (oa : OracleComp TwoHash α) :
    ∀ (B : ℕ) (c : Cache), CostAtMost oa B → AllIn A oa → KeysIn C c →
      ∀ o ∈ support (run oa c), KeysIn C o.2 ∧ o.1.2 ≤ B ∧ o.1.1.2 ≤ o.1.2 ∧
        (Disjoint A searchClass → o.1.1.2 = 0) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro B c _ _ hc o ho
    rw [run_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact ⟨hc, Nat.zero_le _, le_rfl, fun _ ↦ rfl⟩
  | query_bind t k ih =>
    intro B c hcost hin hc o ho
    have hcost' : weight t ≤ B ∧ ∀ u, CostAtMost (k u) (B - weight t) := hcost
    rw [run_query_bind, mem_support_bind_iff] at ho
    obtain ⟨u, hu, ho⟩ := ho
    rw [support_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    have hCu : KeysIn C u.2 := keysIn_roRun_query t c hc (by
      rintro x rfl
      exact hA hin.head) u hu
    obtain ⟨h1, h2, h3, h4⟩ := ih u.1 (B - weight t) u.2 (hcost'.2 u.1) (hin.tail u.1) hCu o' ho'
    have hsw := searchWeight_le_weight t
    refine ⟨h1, ?_, ?_, fun hd ↦ ?_⟩
    · have := hcost'.1
      simp only
      omega
    · simp only
      omega
    · have h0 : searchWeight t = 0 := by
        rcases t with x | y
        · have hx : x ∉ searchClass := fun hx ↦ Set.disjoint_left.mp hd hin.head hx
          simp [searchWeight, hx]
        · rfl
      simp only [h0, h4 hd, add_zero]

/-- A computation whose Keccak-256 inputs are in `A` keeps the cache's keys in a class containing `A`. -/
theorem keysIn_of_allIn {A C : Set HashInput} {oa : OracleComp TwoHash α} (hin : AllIn A oa)
    (hA : A ⊆ C) (c : Cache) (hc : KeysIn C c) : ∀ o ∈ support (roRun oa c), KeysIn C o.2 := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    intro o ho
    rw [roRun_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact hc
  | query_bind t k ih =>
    intro o ho
    rw [roRun_bind, mem_support_bind_iff] at ho
    obtain ⟨u, hu, ho⟩ := ho
    have hCu : KeysIn C u.2 := keysIn_roRun_query t c hc (by
      rintro x rfl
      exact hA hin.head) u hu
    exact ih u.1 (hin.tail u.1) u.2 hCu o ho

omit [Params] in
/-- A weight at most `K` on the reachable outcomes has mean at most `K`. -/
theorem tsum_prEvent_mul_le_of_support {γ : Type} (X : ProbComp γ) {f : γ → ℝ≥0∞} {K : ℝ≥0∞}
    (h : ∀ x ∈ support X, f x ≤ K) : ∑' x, Pr{let y ← X}[y = x] * f x ≤ K := by
  classical
  calc ∑' x, Pr{let y ← X}[y = x] * f x ≤ ∑' x, Pr{let y ← X}[y = x] * K := by
        refine tsum_le_tsum fun x ↦ ?_
        by_cases hx : x ∈ support X
        · exact mul_le_mul' le_rfl (h x hx)
        · rw [prEvent_eq_zero_of_not_mem_support _ hx, zero_mul, zero_mul]
    _ = (∑' x, Pr{let y ← X}[y = x]) * K := ENNReal.tsum_mul_right
    _ ≤ K := by
        rw [tsum_prEvent_eq_one, one_mul]

theorem Pot.pure (φ : α → ℝ≥0∞) (C : Set HashInput) (a : α) :
    Pot z φ C C (pure a : OracleComp TwoHash α) 0 (φ a) := by
  intro c hc
  rw [run_pure]
  refine ⟨fun o ho ↦ ?_, ?_⟩
  · rw [support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact ⟨hc, le_rfl⟩
  · rw [tsum_prEvent_pure_mul]
    simp

theorem Pot.mono {φ φ' : α → ℝ≥0∞} {C₀ C₁ C₂ C₃ : Set HashInput} {oa : OracleComp TwoHash α}
    {B B' : ℕ} {M M' : ℝ≥0∞} (h : Pot z φ C₁ C₂ oa B M) (hC : C₀ ⊆ C₁) (hC' : C₂ ⊆ C₃)
    (hB : B ≤ B') (hM : M ≤ M') (hφ : ∀ a, φ' a ≤ φ a) : Pot z φ' C₀ C₃ oa B' M' := by
  intro c hc
  obtain ⟨h1, h2⟩ := h c fun x hx ↦ hC (hc x hx)
  refine ⟨fun o ho ↦ ⟨fun x hx ↦ hC' ((h1 o ho).1 x hx), ?_⟩, ?_⟩
  · have := (h1 o ho).2
    omega
  · refine le_trans (tsum_le_tsum fun o ↦ ?_) (h2.trans hM)
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hφ _))

theorem Pot.mul_const {φ : α → ℝ≥0∞} {C C' : Set HashInput} {oa : OracleComp TwoHash α} {B : ℕ}
    {M : ℝ≥0∞} (h : Pot z φ C C' oa B M) (K : ℝ≥0∞) :
    Pot z (fun a ↦ φ a * K) C C' oa B (M * K) := by
  intro c hc
  obtain ⟨h1, h2⟩ := h c hc
  refine ⟨h1, ?_⟩
  calc ∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * (φ o.1.1.1 * K))
      = ∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * φ o.1.1.1) * K :=
        tsum_congr fun o ↦ by ring
    _ = (∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * φ o.1.1.1)) * K :=
        ENNReal.tsum_mul_right
    _ ≤ M * K := mul_le_mul' h2 le_rfl

/-- Composition: the potential of the continuation is the weight of the first result. -/
theorem Pot.bind {N : α → ℝ≥0∞} {φ : β → ℝ≥0∞} {C C₁ C₂ : Set HashInput}
    {oa : OracleComp TwoHash α} {f : α → OracleComp TwoHash β} {B₁ B₂ : ℕ} {M : ℝ≥0∞}
    (h₁ : Pot z N C C₁ oa B₁ M) (h₂ : ∀ a, Pot z φ C₁ C₂ (f a) B₂ (N a)) :
    Pot z φ C C₂ (oa >>= f) (B₁ + B₂) M := by
  intro c hc
  obtain ⟨h1, h1'⟩ := h₁ c hc
  rw [run_bind]
  refine ⟨fun o ho ↦ ?_, ?_⟩
  · rw [mem_support_bind_iff] at ho
    obtain ⟨o₁, ho₁, ho⟩ := ho
    rw [support_map] at ho
    obtain ⟨o₂, ho₂, rfl⟩ := ho
    obtain ⟨hk, hb⟩ := h1 o₁ ho₁
    obtain ⟨hk', hb'⟩ := (h₂ o₁.1.1.1 o₁.2 hk).1 o₂ ho₂
    refine ⟨hk', ?_⟩
    simp only
    omega
  · rw [tsum_prEvent_bind_mul]
    refine le_trans (tsum_le_tsum fun o₁ ↦ ?_) h1'
    by_cases ho₁ : o₁ ∈ support (run oa c)
    · refine mul_le_mul' le_rfl ?_
      rw [tsum_prEvent_map_mul]
      calc ∑' x, Pr{let y ← run (f o₁.1.1.1) o₁.2}[y = x] *
              (z ^ (o₁.1.1.2 + x.1.1.2) * φ x.1.1.1)
          = ∑' x, z ^ o₁.1.1.2 *
              (Pr{let y ← run (f o₁.1.1.1) o₁.2}[y = x] * (z ^ x.1.1.2 * φ x.1.1.1)) :=
            tsum_congr fun x ↦ by rw [pow_add]; ring
        _ = z ^ o₁.1.1.2 *
              ∑' x, Pr{let y ← run (f o₁.1.1.1) o₁.2}[y = x] * (z ^ x.1.1.2 * φ x.1.1.1) :=
            ENNReal.tsum_mul_left
        _ ≤ z ^ o₁.1.1.2 * N o₁.1.1.1 :=
            mul_le_mul' le_rfl ((h₂ o₁.1.1.1 o₁.2 (h1 o₁ ho₁).1).2)
    · rw [prEvent_eq_zero_of_not_mem_support _ ho₁, zero_mul, zero_mul]

/-- A computation of cost at most `B` with no search query. -/
theorem Pot.of_cost {φ : α → ℝ≥0∞} {K : ℝ≥0∞} {A C : Set HashInput} {oa : OracleComp TwoHash α}
    {B : ℕ} (hcost : CostAtMost oa B) (hin : AllIn A oa) (hA : A ⊆ C)
    (hS : Disjoint A searchClass) (hφ : ∀ a, φ a ≤ K) : Pot z φ C C oa B K := by
  intro c hc
  have hs := run_support hA oa B c hcost hin hc
  refine ⟨fun o ho ↦ ⟨(hs o ho).1, (hs o ho).2.1.trans (Nat.le_add_right _ _)⟩, ?_⟩
  refine tsum_prEvent_mul_le_of_support _ fun o ho ↦ ?_
  rw [(hs o ho).2.2.2 hS, pow_zero, one_mul]
  exact hφ _

/-- A computation of cost at most `B`: at most `B` search queries. -/
theorem Pot.of_cost_search {φ : α → ℝ≥0∞} {K : ℝ≥0∞} {A C : Set HashInput}
    {oa : OracleComp TwoHash α} {B : ℕ} (hz : 1 ≤ z) (hcost : CostAtMost oa B) (hin : AllIn A oa)
    (hA : A ⊆ C) (hφ : ∀ a, φ a ≤ K) : Pot z φ C C oa B (z ^ B * K) := by
  intro c hc
  have hs := run_support hA oa B c hcost hin hc
  refine ⟨fun o ho ↦ ⟨(hs o ho).1, (hs o ho).2.1.trans (Nat.le_add_right _ _)⟩, ?_⟩
  refine tsum_prEvent_mul_le_of_support _ fun o ho ↦ ?_
  exact mul_le_mul' (pow_le_pow_right₀ hz ((hs o ho).2.2.1.trans (hs o ho).2.1)) (hφ _)

omit [Params] in
theorem one_le_pen {σ : Type} {V : ℝ≥0∞} (hV : 1 ≤ V) (a : Option σ) : 1 ≤ pen V a := by
  cases a
  · exact hV
  · exact le_rfl

/-- Markov's inequality: a failed run, or one of more than `t` search queries, weighs at least
`z ^ (t + 1)`. -/
theorem Pot.markov {σ : Type} {V M : ℝ≥0∞} {C C' : Set HashInput}
    {oa : OracleComp TwoHash (Option σ)} {B : ℕ} (h : Pot z (pen V) C C' oa B M) (hz : 1 ≤ z)
    (hzt : z ≠ ⊤) (t : ℕ) (hV : V = z ^ (t + 1)) (c : Cache) (hc : KeysIn C c) :
    Pr{let o ← roRun (withQueryCost weight oa) c}[o.1.1 = none ∨ B + t < o.1.2] ≤ M / V := by
  obtain ⟨h1, h2⟩ := h c hc
  have hV1 : 1 ≤ V := hV ▸ one_le_pow₀ hz
  have hV0 : V ≠ 0 := fun h0 ↦ by simp [h0] at hV1
  have hVt : V ≠ ⊤ := hV ▸ ENNReal.pow_ne_top hzt
  have hrun : roRun (withQueryCost weight oa) c =
      (fun o : ((Option σ × ℕ) × ℕ) × Cache ↦ ((o.1.1.1, o.1.2), o.2)) <$> run oa c := by
    unfold run
    rw [← roRun_map (fun r : (Option σ × ℕ) × ℕ ↦ (r.1.1, r.2)), map_withQueryCost_withQueryCost]
  rw [hrun, prEvent_map]
  calc Pr{let o ← run oa c}[o.1.1.1 = none ∨ B + t < o.1.2]
      ≤ Pr{let o ← run oa c}[o.1.1.1 = none ∨ t + 1 ≤ o.1.1.2] := by
        refine prEvent_mono_of_support _ _ _ fun o ho hev ↦ ?_
        rcases hev with hev | hev
        · exact Or.inl hev
        · have := (h1 o ho).2
          exact Or.inr (by omega)
    _ ≤ ∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * pen V o.1.1.1 / V) := by
        refine prEvent_le_tsum_prEvent_mul_cost _ _ _ fun o hev ↦ ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt), one_mul]
        rcases hev with hev | hev
        · rw [hev]
          exact le_mul_of_one_le_left' (one_le_pow₀ hz)
        · calc V = z ^ (t + 1) * 1 := by rw [hV, mul_one]
            _ ≤ z ^ o.1.1.2 * pen V o.1.1.1 :=
              mul_le_mul' (pow_le_pow_right₀ hz hev) (one_le_pen hV1 _)
    _ = (∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * pen V o.1.1.1)) / V := by
        simp only [div_eq_mul_inv, ← mul_assoc]
        rw [ENNReal.tsum_mul_right]
    _ ≤ M / V := ENNReal.div_le_div_right h2 V

end leanSphincs.Signing
