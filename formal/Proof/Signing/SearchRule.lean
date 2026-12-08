module

public import Proof.Signing.Costed

@[expose] public section

/-! The potential of a search over fresh inputs. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params] {z : ℝ≥0∞}

/-- A run of a mapped computation is the run with its result mapped. -/
private theorem run_map_result {α β : Type} (g : α → β) (oa : OracleComp TwoHash α) (c : Cache) :
    run (g <$> oa) c = (fun o ↦ (((g o.1.1.1, o.1.1.2), o.1.2), o.2)) <$> run oa c := by
  simp only [run, roRun, withQueryCost_map, simulateQ_map, StateT.run_map]

/-- A run of `pure a` returns `a` with no query and the same cache. -/
private theorem run_pure_result {α : Type} (a : α) (c : Cache) :
    run (pure a : OracleComp TwoHash α) c = pure (((a, 0), 0), c) := by
  simp only [run, roRun, withQueryCost_pure, simulateQ_pure, StateT.run_pure]

/-- A Keccak-256 call on an uncached input: a uniform answer, cached, and its two weights. -/
private theorem run_fresh_hash_bind {α : Type} (x : HashInput)
    (f : HashOutput → OracleComp TwoHash α) (c : Cache) (hc : c (Sum.inl x) = none) :
    run ((Concrete.oracleHash x : OracleComp TwoHash HashOutput) >>= f) c =
      (($ᵗ HashOutput : ProbComp HashOutput) >>= fun u ↦
        (fun o ↦ (((o.1.1.1, searchWeight (.inl x) + o.1.1.2), weight (.inl x) + o.1.2), o.2)) <$>
          run (f u) (c.cacheQuery (Sum.inl x) u)) := by
  have h1 : (Concrete.oracleHash x : OracleComp TwoHash HashOutput) =
      liftM (TwoHash.query (.inl x)) := rfl
  rw [h1]
  simp only [run, roRun]
  rw [withQueryCost_query_bind, withQueryCost_query_bind]
  simp only [bind_pure_comp, withQueryCost_map, simulateQ_bind, simulateQ_spec_query,
    simulateQ_map, StateT.run_bind, StateT.run_map, Functor.map_map]
  have h2 : (hashW shakeXofReading.cut (Sum.inl x : TwoHash.Domain) :
      OracleComp (World HashOutput ShakeOutput) HashOutput) =
      liftM ((World HashOutput ShakeOutput).query (.inr (.inl x))) := rfl
  rw [h2, simulateQ_spec_query, romImpl_inr_run, roStep_of_none hc, bind_assoc]
  simp only [pure_bind]
  rfl

omit [Params] in
/-- The average over the hash outputs of a branch on `decode`. -/
private theorem sum_share {β : Type} (decode : HashOutput → Option β) (z a b : ℝ≥0∞) :
    ∑ u : HashOutput,
        (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * (z * if decode u = none then a else b) =
      Completeness.failMass decode * (z * a) + (1 - Completeness.failMass decode) * (z * b) := by
  have hK0 : (Fintype.card HashOutput : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hKt : (Fintype.card HashOutput : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hn : (Finset.univ.filter fun u : HashOutput ↦ decode u = none).card +
      (Finset.univ.filter fun u : HashOutput ↦ ¬ decode u = none).card =
        Fintype.card HashOutput := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset HashOutput))
      (fun u ↦ decode u = none)
  have hσ : 1 - Completeness.failMass decode =
      ((Finset.univ.filter fun u : HashOutput ↦ ¬ decode u = none).card : ℝ≥0∞) /
        (Fintype.card HashOutput : ℝ≥0∞) := by
    symm
    apply ENNReal.eq_sub_of_add_eq
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hK0
    · rw [Completeness.failMass, ENNReal.div_add_div_same, ← Nat.cast_add, add_comm, hn,
        ENNReal.div_self hK0 hKt]
  rw [hσ, Completeness.failMass]
  simp only [mul_ite]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    div_eq_mul_inv, div_eq_mul_inv]
  ring

omit [Params] in
/-- One attempt: a rejection share `ρ' ≤ ρ` keeps the potential below the fixed point `M`. -/
private theorem step_le (ρ ρ' S M V P : ℝ≥0∞) (hz : 1 ≤ z) (hρ : ρ' ≤ ρ) (hρ1 : ρ ≤ 1)
    (hS : z * S ≤ M) (hM : (1 - ρ) * z * S + ρ * z * M ≤ M) :
    ρ' * (z * (M + V * P)) + (1 - ρ') * (z * S) ≤ M + V * (ρ * z * P) := by
  have h1 : ρ' * (z * (V * P)) ≤ V * (ρ * z * P) :=
    calc ρ' * (z * (V * P)) ≤ ρ * (z * (V * P)) := by gcongr
      _ = V * (ρ * z * P) := by ring
  have hSM : z * S ≤ z * M := hS.trans (le_mul_of_one_le_left' hz)
  have h2 : ρ' * (z * M) + (1 - ρ') * (z * S) ≤ M := by
    obtain ⟨δ, rfl⟩ := exists_add_of_le hρ
    have hρ't : ρ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hρ1)
    have hsub : 1 - ρ' = 1 - (ρ' + δ) + δ := by
      have := tsub_add_tsub_cancel hρ1 (le_self_add : ρ' ≤ ρ' + δ)
      rw [ENNReal.add_sub_cancel_left hρ't] at this
      exact this.symm
    calc ρ' * (z * M) + (1 - ρ') * (z * S)
        = ρ' * (z * M) + (1 - (ρ' + δ)) * (z * S) + δ * (z * S) := by rw [hsub]; ring
      _ ≤ ρ' * (z * M) + (1 - (ρ' + δ)) * (z * S) + δ * (z * M) := by gcongr
      _ = (1 - (ρ' + δ)) * z * S + (ρ' + δ) * z * M := by ring
      _ ≤ M := hM
  calc ρ' * (z * (M + V * P)) + (1 - ρ') * (z * S)
      = (ρ' * (z * M) + (1 - ρ') * (z * S)) + ρ' * (z * (V * P)) := by ring
    _ ≤ M + V * (ρ * z * P) := add_le_add h2 h1

/-- What a search does with the answer of its first attempt. -/
private def searchStep {β γ : Type} (inputs : ℕ → HashInput) (decode : HashOutput → Option β)
    (success : ℕ → β → OracleComp TwoHash γ) (n t : ℕ) (u : HashOutput) :
    OracleComp TwoHash (Option γ) :=
  match decode u with
  | some v => some <$> success t v
  | none => search inputs decode success n (t + 1)

private theorem search_succ {β γ : Type} (inputs : ℕ → HashInput) (decode : HashOutput → Option β)
    (success : ℕ → β → OracleComp TwoHash γ) (n t : ℕ) :
    search inputs decode success (n + 1) t =
      (Concrete.oracleHash (inputs t) : OracleComp TwoHash HashOutput) >>=
        searchStep inputs decode success n t := rfl

/-- The search rule from any cache with keys in `C'` on which the inputs to come are fresh. -/
private theorem search_aux {β γ : Type} (inputs : ℕ → HashInput) (decode : HashOutput → Option β)
    (success : ℕ → β → OracleComp TwoHash γ) (ρ S M V : ℝ≥0∞) (C' : Set HashInput) (B : ℕ)
    (hz : 1 ≤ z) (hρ : Completeness.failMass decode ≤ ρ) (hρ1 : ρ ≤ 1)
    (hlen : ∀ t, (inputs t).length < 136) (hsearch : ∀ t, inputs t ∈ searchClass)
    (hin : ∀ t, inputs t ∈ C')
    (hsucc : ∀ t v, Pot z (fun _ ↦ 1) C' C' (success t v) B S)
    (hS : z * S ≤ M) (hM : (1 - ρ) * z * S + ρ * z * M ≤ M) :
    ∀ (N t : ℕ) (c : Cache), KeysIn C' c →
      (∀ s, t ≤ s → s < t + N → c (Sum.inl (inputs s)) = none) →
      (∀ s s', t ≤ s → s < t + N → t ≤ s' → s' < t + N → inputs s = inputs s' → s = s') →
      (∀ o ∈ support (run (search inputs decode success N t) c),
        KeysIn C' o.2 ∧ o.1.2 ≤ B + o.1.1.2) ∧
      ∑' o, Pr{let y ← run (search inputs decode success N t) c}[y = o] *
        (z ^ o.1.1.2 * pen V o.1.1.1) ≤ M + V * (ρ * z) ^ N := by
  intro N
  induction N with
  | zero =>
    intro t c hc _ _
    have hrun : run (search inputs decode success 0 t) c = pure (((none, 0), 0), c) :=
      run_pure_result _ c
    rw [hrun]
    refine ⟨fun o ho ↦ ?_, ?_⟩
    · simp only [support_pure, Set.mem_singleton_iff] at ho
      subst ho
      exact ⟨hc, Nat.zero_le _⟩
    · rw [tsum_prEvent_pure_mul]
      simp only [pow_zero, one_mul, mul_one, pen]
      exact le_add_self
  | succ N ih =>
    intro t c hc hfresh hinj
    have hw : weight (Sum.inl (inputs t)) = 1 := by
      show (inputs t).length / 136 + 1 = 1
      rw [Nat.div_eq_of_lt (hlen t)]
    have hsw : searchWeight (Sum.inl (inputs t)) = 1 := by
      simp [searchWeight, hsearch t]
    have hrun := run_fresh_hash_bind (inputs t) (searchStep inputs decode success N t) c
      (hfresh t le_rfl (by omega))
    rw [hw, hsw] at hrun
    rw [search_succ, hrun]
    have hK : ∀ u, KeysIn C' (c.cacheQuery (Sum.inl (inputs t)) u) := by
      intro u x hx
      by_cases hxt : x = inputs t
      · exact hxt ▸ hin t
      · have hne : (Sum.inl x : (RoSpec HashOutput ShakeOutput).Domain) ≠ Sum.inl (inputs t) :=
          fun h ↦ hxt (Sum.inl.inj h)
        rw [QueryCache.cacheQuery_of_ne (t := Sum.inl (inputs t)) c u hne] at hx
        exact hc x hx
    have hbranch : ∀ u,
        (∀ o ∈ support (run (searchStep inputs decode success N t u)
            (c.cacheQuery (Sum.inl (inputs t)) u)), KeysIn C' o.2 ∧ o.1.2 ≤ B + o.1.1.2) ∧
        ∑' o, Pr{let y ← run (searchStep inputs decode success N t u) (c.cacheQuery (Sum.inl (inputs t)) u)}[y = o] *
            (z ^ o.1.1.2 * pen V o.1.1.1) ≤
          if decode u = none then M + V * (ρ * z) ^ N else S := by
      intro u
      cases hu : decode u with
      | some v =>
        have hstep : searchStep inputs decode success N t u = some <$> success t v := by
          simp only [searchStep, hu]
        rw [hstep, run_map_result]
        obtain ⟨hsup, hsum⟩ := hsucc t v _ (hK u)
        refine ⟨fun o ho ↦ ?_, ?_⟩
        · simp only [support_map, Set.mem_image] at ho
          obtain ⟨o', ho', rfl⟩ := ho
          exact hsup o' ho'
        · rw [tsum_prEvent_map_mul]
          simpa only [pen, reduceCtorEq, ite_false] using hsum
      | none =>
        have hstep : searchStep inputs decode success N t u =
            search inputs decode success N (t + 1) := by
          simp only [searchStep, hu]
        rw [hstep]
        simp only [↓reduceIte]
        refine ih (t + 1) _ (hK u) (fun s hs hs' ↦ ?_)
          (fun s s' a b a' b' ↦ hinj s s' (by omega) (by omega) (by omega) (by omega))
        have hne : (Sum.inl (inputs s) : (RoSpec HashOutput ShakeOutput).Domain) ≠
            Sum.inl (inputs t) := fun h ↦ by
          have := hinj s t (by omega) (by omega) le_rfl (by omega) (Sum.inl.inj h)
          omega
        exact (QueryCache.cacheQuery_of_ne (t := Sum.inl (inputs t)) c u hne).trans
          (hfresh s (by omega) (by omega))
    refine ⟨fun o ho ↦ ?_, ?_⟩
    · simp only [mem_support_bind_iff, support_map, Set.mem_image] at ho
      obtain ⟨u, -, o', ho', rfl⟩ := ho
      obtain ⟨h1, h2⟩ := (hbranch u).1 o' ho'
      exact ⟨h1, by simp only; omega⟩
    · rw [tsum_prEvent_bind_mul]
      simp only [tsum_prEvent_map_mul, SampleableType.prEvent_uniformSample_eq_singleton]
      have hB : ∀ u, ∑' o, Pr{let y ← run (searchStep inputs decode success N t u) (c.cacheQuery (Sum.inl (inputs t)) u)}[y = o] *
              (z ^ (1 + o.1.1.2) * pen V o.1.1.1) ≤
          z * if decode u = none then M + V * (ρ * z) ^ N else S := by
        intro u
        calc _ = ∑' o, z * (Pr{let y ← run (searchStep inputs decode success N t u) (c.cacheQuery (Sum.inl (inputs t)) u)}[y = o] *
                (z ^ o.1.1.2 * pen V o.1.1.1)) :=
              tsum_congr fun o ↦ by rw [pow_add, pow_one]; ring
          _ = z * ∑' o, Pr{let y ← run (searchStep inputs decode success N t u) (c.cacheQuery (Sum.inl (inputs t)) u)}[y = o] *
                (z ^ o.1.1.2 * pen V o.1.1.1) :=
              ENNReal.tsum_mul_left
          _ ≤ _ := by gcongr; exact (hbranch u).2
      refine le_trans (tsum_le_tsum fun u ↦ mul_le_mul' le_rfl (hB u)) ?_
      rw [tsum_fintype, sum_share, pow_succ']
      exact step_le ρ _ S M V _ hz hρ hρ1 hS hM

/-- A search over fresh inputs, one permutation call each: with `ρ` at least the share of rejected
answers and `M` above the fixed point of one attempt, the potential is at most `M`, plus `V` times
the chance that all `N` attempts fail. -/
theorem Pot.search {β γ : Type} (inputs : ℕ → HashInput) (decode : HashOutput → Option β)
    (success : ℕ → β → OracleComp TwoHash γ) (ρ S M V : ℝ≥0∞) (C C' : Set HashInput) (N t₀ B : ℕ)
    (hz : 1 ≤ z) (hρ : Completeness.failMass decode ≤ ρ) (hρ1 : ρ ≤ 1)
    (hlen : ∀ t, (inputs t).length < 136) (hsearch : ∀ t, inputs t ∈ searchClass)
    (hin : ∀ t, inputs t ∈ C') (hC : C ⊆ C')
    (hfresh : ∀ t, t₀ ≤ t → t < t₀ + N → inputs t ∉ C)
    (hinj : ∀ s t, t₀ ≤ s → s < t₀ + N → t₀ ≤ t → t < t₀ + N → inputs s = inputs t → s = t)
    (hsucc : ∀ t v, Pot z (fun _ ↦ 1) C' C' (success t v) B S)
    (hS : z * S ≤ M) (hM : (1 - ρ) * z * S + ρ * z * M ≤ M) :
    Pot z (pen V) C C' (search inputs decode success N t₀) B (M + V * (ρ * z) ^ N) := by
  intro c hc
  refine search_aux inputs decode success ρ S M V C' B hz hρ hρ1 hlen hsearch hin hsucc hS hM
    N t₀ c (fun x hx ↦ hC (hc x hx)) (fun s hs hs' ↦ ?_) hinj
  by_contra h
  exact hfresh s hs hs' (hc _ h)

end leanSphincs.Signing
