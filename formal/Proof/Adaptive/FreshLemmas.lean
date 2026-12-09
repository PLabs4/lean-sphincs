module

public import Proof.Adaptive.Members

@[expose] public section

/-! Tools for the mean of one fresh signature: the mean of a run (`potMean`), a run's mean that does
not move when another run goes first (`tsum_roRun_harmonic`), runs that do not see some cache entries
(`potMean_agree`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params] {z : ℝ≥0∞} {α β γ : Type}

/-- The mean of `z ^ searches * φ result` of a run from the cache `c`. -/
noncomputable def potMean (z : ℝ≥0∞) (φ : α → ℝ≥0∞) (oa : OracleComp TwoHash α) (c : Cache) :
    ℝ≥0∞ :=
  ∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * φ o.1.1.1)

theorem roMean_eq_potMean (φ : α → ℝ≥0∞) (oa : OracleComp TwoHash α) (c : Cache) :
    roMean (simulateQ (hashW shakeXofReading.cut) (withQueryCost searchWeight oa))
      (fun o ↦ z ^ o.2 * φ o.1) c = potMean z φ oa c := by
  have h : roRun (withQueryCost searchWeight oa) c =
      (fun o ↦ (o.1.1, o.2)) <$> run oa c := by
    rw [run, ← roRun_map, fst_map_withQueryCost]
  show ∑' o, Pr{let y ← roRun (withQueryCost searchWeight oa) c}[y = o] * _ = _
  rw [h, tsum_prEvent_map_mul]
  rfl

theorem potMean_pure (φ : α → ℝ≥0∞) (a : α) (c : Cache) :
    potMean z φ (pure a : OracleComp TwoHash α) c = φ a := by
  rw [potMean, run_pure, tsum_prEvent_pure_mul, pow_zero, one_mul]

theorem potMean_bind (φ : β → ℝ≥0∞) (oa : OracleComp TwoHash α) (f : α → OracleComp TwoHash β)
    (c : Cache) :
    potMean z φ (oa >>= f) c =
      ∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * potMean z φ (f o.1.1.1) o.2) := by
  rw [potMean, run_bind, tsum_prEvent_bind_mul]
  refine tsum_congr fun o ↦ ?_
  rw [tsum_prEvent_map_mul, potMean]
  simp only [← ENNReal.tsum_mul_left]
  exact tsum_congr fun x ↦ by rw [pow_add]; ring

/-- A Keccak-256 call: one step of the lazy random oracle. -/
theorem roRun_hash (x : HashInput) (c : Cache) :
    roRun (liftM (TwoHash.query (.inl x)) : OracleComp TwoHash (TwoHash.Range (.inl x))) c =
      roStep (hs := RoSpec HashOutput ShakeOutput) (.inl x) c := by
  unfold roRun
  rw [simulateQ_spec_query]
  exact run_hq (hs := RoSpec HashOutput ShakeOutput) (.inl x) c

/-- A SHAKE256 call: one step of the lazy random oracle, its answer cut. -/
theorem roRun_shake (m : HashInput) (k : ShakeRead) (c : Cache) :
    roRun (liftM (TwoHash.query (.inr (m, k))) : OracleComp TwoHash (TwoHash.Range (.inr (m, k)))) c =
      (fun p ↦ (shakeXofReading.cut k p.1, p.2)) <$>
        roStep (hs := RoSpec HashOutput ShakeOutput) (.inr m) c := by
  unfold roRun
  rw [simulateQ_spec_query]
  simp only [hashW, simulateQ_map, StateT.run_map]
  exact congrArg _ (run_hq (hs := RoSpec HashOutput ShakeOutput) (.inr m) c)

theorem tsum_roStep_of_some {t : (RoSpec HashOutput ShakeOutput).Domain} {c : Cache}
    {u : (RoSpec HashOutput ShakeOutput).Range t} (h : c t = some u)
    (F : (RoSpec HashOutput ShakeOutput).Range t × Cache → ℝ≥0∞) :
    ∑' p, Pr{let y ← roStep t c}[y = p] * F p = F (u, c) := by
  rw [roStep_of_some h, tsum_prEvent_pure_mul]

theorem tsum_roStep_of_none {t : (RoSpec HashOutput ShakeOutput).Domain} {c : Cache}
    (h : c t = none) (F : (RoSpec HashOutput ShakeOutput).Range t × Cache → ℝ≥0∞) :
    ∑' p, Pr{let y ← roStep t c}[y = p] * F p =
      ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range t :
        ProbComp ((RoSpec HashOutput ShakeOutput).Range t))}[v = u] * F (u, c.cacheQuery t u) := by
  rw [roStep_of_none h, tsum_prEvent_bind_mul]
  simp only [tsum_prEvent_pure_mul]

theorem tsum_roRun_hash_of_none {x : HashInput} {c : Cache} (h : c (.inl x) = none)
    (F : TwoHash.Range (.inl x) × Cache → ℝ≥0∞) :
    ∑' p, Pr{let y ← roRun (liftM (TwoHash.query (.inl x)) : OracleComp TwoHash (TwoHash.Range (.inl x))) c}[y = p] *
        F p =
      ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range (.inl x) :
        ProbComp ((RoSpec HashOutput ShakeOutput).Range (.inl x)))}[v = u] *
          F (u, c.cacheQuery (.inl x) u) := by
  rw [roRun_hash]
  exact tsum_roStep_of_none h F

theorem tsum_roRun_hash_of_some {x : HashInput} {c : Cache} {u : HashOutput}
    (h : c (.inl x) = some u) (F : TwoHash.Range (.inl x) × Cache → ℝ≥0∞) :
    ∑' p, Pr{let y ← roRun (liftM (TwoHash.query (.inl x)) : OracleComp TwoHash (TwoHash.Range (.inl x))) c}[y = p] *
        F p = F (u, c) := by
  rw [roRun_hash]
  exact tsum_roStep_of_some h F

theorem tsum_roRun_shake_of_none {m : HashInput} {k : ShakeRead} {c : Cache}
    (h : c (.inr m) = none) (F : TwoHash.Range (.inr (m, k)) × Cache → ℝ≥0∞) :
    ∑' p, Pr{let y ← roRun (liftM (TwoHash.query (.inr (m, k))) : OracleComp TwoHash (TwoHash.Range (.inr (m, k)))) c}[y = p] *
        F p =
      ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range (.inr m) :
        ProbComp ((RoSpec HashOutput ShakeOutput).Range (.inr m)))}[v = u] *
          F (shakeXofReading.cut k u, c.cacheQuery (.inr m) u) := by
  rw [roRun_shake, tsum_prEvent_map_mul]
  exact tsum_roStep_of_none h (fun p ↦ F (shakeXofReading.cut k p.1, p.2))

theorem tsum_roRun_shake_of_some {m : HashInput} {k : ShakeRead} {c : Cache} {u : ShakeOutput}
    (h : c (.inr m) = some u) (F : TwoHash.Range (.inr (m, k)) × Cache → ℝ≥0∞) :
    ∑' p, Pr{let y ← roRun (liftM (TwoHash.query (.inr (m, k))) : OracleComp TwoHash (TwoHash.Range (.inr (m, k)))) c}[y = p] *
        F p = F (shakeXofReading.cut k u, c) := by
  rw [roRun_shake, tsum_prEvent_map_mul]
  exact tsum_roStep_of_some h (fun p ↦ F (shakeXofReading.cut k p.1, p.2))

/-- A function of the cache that does not move, on average, when a fresh answer is drawn. -/
def Harmonic (h : Cache → ℝ≥0∞) : Prop :=
  ∀ (c : Cache) (t : (RoSpec HashOutput ShakeOutput).Domain), c t = none →
    ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range t :
        ProbComp ((RoSpec HashOutput ShakeOutput).Range t))}[v = u] * h (c.cacheQuery t u) = h c

/-- A harmonic function does not move, on average, along a run. -/
theorem tsum_roRun_harmonic {h : Cache → ℝ≥0∞} (hh : Harmonic h) (oa : OracleComp TwoHash α)
    (c : Cache) : ∑' o, Pr{let y ← roRun oa c}[y = o] * h o.2 = h c := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => rw [roRun_pure, tsum_prEvent_pure_mul]
  | query_bind t k ih =>
    rw [roRun_bind, tsum_prEvent_bind_mul]
    simp only [ih]
    rcases t with x | ⟨m, k'⟩
    · rcases hc : c (.inl x) with _ | u
      · rw [tsum_roRun_hash_of_none hc (fun p ↦ h p.2)]
        exact hh c _ hc
      · rw [tsum_roRun_hash_of_some hc (fun p ↦ h p.2)]
    · rcases hc : c (.inr m) with _ | u
      · rw [tsum_roRun_shake_of_none hc (fun p ↦ h p.2)]
        exact hh c _ hc
      · rw [tsum_roRun_shake_of_some hc (fun p ↦ h p.2)]

theorem harmonic_roMean {δ : Type} (X : OracleComp (World HashOutput ShakeOutput) δ)
    (f : δ → ℝ≥0∞) : Harmonic (roMean X f) :=
  fun c t h ↦ tsum_roMean_cacheQuery X f c t h

/-- Two caches that agree on the Keccak-256 inputs in `A` and on every SHAKE256 input. -/
def AgreeOn (A : Set HashInput) (c c' : Cache) : Prop :=
  (∀ x ∈ A, c (.inl x) = c' (.inl x)) ∧ ∀ y, c (.inr y) = c' (.inr y)

theorem AgreeOn.cacheQuery {A : Set HashInput} {c c' : Cache} (h : AgreeOn A c c')
    (t : (RoSpec HashOutput ShakeOutput).Domain) (u : (RoSpec HashOutput ShakeOutput).Range t) :
    AgreeOn A (c.cacheQuery t u) (c'.cacheQuery t u) := by
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · by_cases ht : (.inl x : (RoSpec HashOutput ShakeOutput).Domain) = t
    · subst ht
      simp only [QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ ht, QueryCache.cacheQuery_of_ne _ _ ht]
      exact h.1 x hx
  · by_cases ht : (.inr y : (RoSpec HashOutput ShakeOutput).Domain) = t
    · subst ht
      simp only [QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ ht, QueryCache.cacheQuery_of_ne _ _ ht]
      exact h.2 y

/-- A cache entry outside `A` does not matter. -/
theorem AgreeOn.cacheQuery_left {A : Set HashInput} {c c' : Cache} (h : AgreeOn A c c')
    {x : HashInput} (hx : x ∉ A) (u : HashOutput) :
    AgreeOn A (c.cacheQuery (.inl x) u) c' := by
  refine ⟨fun x' hx' ↦ ?_, fun y ↦ ?_⟩
  · have hne : (.inl x' : (RoSpec HashOutput ShakeOutput).Domain) ≠ .inl x := fun he ↦
      hx (Sum.inl.inj he ▸ hx')
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact h.1 x' hx'
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact h.2 y

/-- A run whose Keccak-256 inputs are in `A` has the same law of result and counts from two caches
that agree on `A`. -/
theorem tsum_run_agree {A : Set HashInput} (oa : OracleComp TwoHash α) (hin : AllIn A oa) :
    ∀ (c c' : Cache), AgreeOn A c c' → ∀ F : (α × ℕ) × ℕ → ℝ≥0∞,
      ∑' o, Pr{let y ← run oa c}[y = o] * F o.1 = ∑' o, Pr{let y ← run oa c'}[y = o] * F o.1 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c c' _ F
    rw [run_pure, run_pure, tsum_prEvent_pure_mul, tsum_prEvent_pure_mul]
  | query_bind t k ih =>
    intro c c' hcc F
    rw [run_query_bind, run_query_bind, tsum_prEvent_bind_mul, tsum_prEvent_bind_mul]
    simp only [tsum_prEvent_map_mul]
    have hk : ∀ (u : TwoHash.Range t) (d d' : Cache), AgreeOn A d d' →
        ∑' o, Pr{let y ← run (k u) d}[y = o] *
            F ((o.1.1.1, searchWeight t + o.1.1.2), weight t + o.1.2) =
          ∑' o, Pr{let y ← run (k u) d'}[y = o] *
            F ((o.1.1.1, searchWeight t + o.1.1.2), weight t + o.1.2) :=
      fun u d d' hd ↦ ih u (hin.tail u) d d' hd
        (fun p ↦ F ((p.1.1, searchWeight t + p.1.2), weight t + p.2))
    rcases t with x | ⟨m, k'⟩
    · have hx : c (.inl x) = c' (.inl x) := hcc.1 x hin.head
      rcases hc : c (.inl x) with _ | u
      · rw [hc] at hx
        rw [tsum_roRun_hash_of_none hc, tsum_roRun_hash_of_none hx.symm]
        exact tsum_congr fun u ↦ by rw [hk u _ _ (hcc.cacheQuery _ u)]
      · rw [hc] at hx
        rw [tsum_roRun_hash_of_some hc, tsum_roRun_hash_of_some hx.symm]
        exact hk u _ _ hcc
    · have hy : c (.inr m) = c' (.inr m) := hcc.2 m
      rcases hc : c (.inr m) with _ | u
      · rw [hc] at hy
        rw [tsum_roRun_shake_of_none hc, tsum_roRun_shake_of_none hy.symm]
        exact tsum_congr fun u ↦ by rw [hk _ _ _ (hcc.cacheQuery _ u)]
      · rw [hc] at hy
        rw [tsum_roRun_shake_of_some hc, tsum_roRun_shake_of_some hy.symm]
        exact hk _ _ _ hcc

theorem potMean_agree {A : Set HashInput} (φ : α → ℝ≥0∞) (oa : OracleComp TwoHash α)
    (hin : AllIn A oa) {c c' : Cache} (h : AgreeOn A c c') : potMean z φ oa c = potMean z φ oa c' :=
  tsum_run_agree oa hin c c' h fun p ↦ z ^ p.1.2 * φ p.1.1

/-! ### The inputs of the layers -/

theorem AllIn.layers (sk : Seeded.SecretKey) (index : Index) :
    AllIn layerClass (Concrete.sequenceLayers (fun lay ↦ Seeded.signLayer sk index lay) :
      OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay))) :=
  allIn_sequenceDep _ fun lay ↦ allIn_signLayer sk index lay

/-! ### Hash calls on a cached input -/

theorem potMean_query_bind (φ : β → ℝ≥0∞) (t : TwoHash.Domain)
    (f : TwoHash.Range t → OracleComp TwoHash β) (c : Cache) :
    potMean z φ (liftM (TwoHash.query t) >>= f) c =
      ∑' p, Pr{let y ← roRun (liftM (TwoHash.query t) : OracleComp TwoHash (TwoHash.Range t)) c}[y = p] *
        (z ^ searchWeight t * potMean z φ (f p.1) p.2) := by
  rw [potMean, run_query_bind, tsum_prEvent_bind_mul]
  refine tsum_congr fun p ↦ ?_
  rw [tsum_prEvent_map_mul, potMean]
  simp only [← ENNReal.tsum_mul_left]
  exact tsum_congr fun x ↦ by rw [pow_add]; ring

/-- Calls on one cached input: each its search weight, the cached answer. -/
theorem potMean_sequenceFin_of_some {x : HashInput} {u : HashOutput} {c : Cache}
    (h : c (.inl x) = some u) (φ : β → ℝ≥0∞) : ∀ (n : ℕ) (f : (Fin n → HashOutput) → OracleComp TwoHash β),
      potMean z φ (Concrete.sequenceFin (fun _ : Fin n ↦
          (liftM (TwoHash.query (.inl x)) : OracleComp TwoHash HashOutput)) >>= f) c =
        z ^ (n * searchWeight (.inl x)) * potMean z φ (f fun _ ↦ u) c
  | 0, f => by
    rw [Concrete.sequenceFin, pure_bind, zero_mul, pow_zero, one_mul]
    congr
    funext i
    exact i.elim0
  | n + 1, f => by
    rw [Concrete.sequenceFin]
    simp only [bind_assoc, pure_bind]
    rw [potMean_query_bind, tsum_roRun_hash_of_some h]
    dsimp only
    rw [potMean_sequenceFin_of_some h φ n, ← mul_assoc, ← pow_add,
      show searchWeight (.inl x) + n * searchWeight (.inl x) = (n + 1) * searchWeight (.inl x) by ring]
    have hf : (fun i : Fin (n + 1) ↦ (Fin.cases u (fun _ : Fin n ↦ u) i : HashOutput)) = fun _ ↦ u :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    simp only [hf]

/-- The digest on a cached input: `digestCalls` search queries and the cached answer. -/
theorem potMean_messageDigest_of_some {P : PublicParameter} {root : Digest} {m : Message}
    {R : Randomness} {u : HashOutput} {c : Cache}
    (h : c (.inl (messageDigestInput P root m R)) = some u) (φ : β → ℝ≥0∞)
    (f : MessageDigest → OracleComp TwoHash β) :
    potMean z φ ((Concrete.messageDigest P root m R : OracleComp TwoHash MessageDigest) >>= f) c =
      z ^ digestCalls * potMean z φ (f (truncateMessageDigest fun _ ↦ u)) c := by
  have hw : searchWeight (.inl (messageDigestInput P root m R)) = 1 := by
    simp [searchWeight, digestClass_subset_searchClass ⟨P, root, m, R, rfl⟩]
  have key := potMean_sequenceFin_of_some (z := z) h φ digestCalls
    (fun o ↦ f (truncateMessageDigest o))
  rw [hw, mul_one] at key
  unfold Concrete.messageDigest Concrete.messageDigestCall
  simp only [bind_assoc, pure_bind]
  exact key

/-! ### The index of a uniform digest call -/

/-- A uniform hash output selects each kept index with the same probability. -/
theorem exists_prEvent_blockIndex : ∃ q : ℝ≥0∞, ∀ i : Index, Landed i →
    Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[Concrete.blockIndex u = i] = q := by
  refine ⟨((2 ^ (totalHeight - subtreeHeight) : ℕ) : ℝ≥0∞)⁻¹ *
    ((Fintype.card (FTree → FLeaf) : ℝ≥0∞) / Fintype.card Lifetime.KeptDigestView), fun i hi ↦ ?_⟩
  have hcalls := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    constCalls_bijective).prEvent_eq
      (fun outputs : DigestCall → HashOutput ↦ Concrete.blockIndex (outputs firstCall) = i)
  have hdigest := Security.evalDist_digestBlock_uniform.prEvent_eq
    (fun digest : MessageDigest ↦ Concrete.digestIndex digest = i)
  simp only [prEvent_map] at hcalls hdigest
  simp only [Concrete.digestIndex_truncate] at hdigest
  let j : Fin (2 ^ subtreeHeight) := ⟨i.val % 2 ^ subtreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hland := Lifetime.probEvent_landed_localDigest (fun v ↦ v.1 = j)
  have hmod : ∀ k : Index, Landed k → k.val % 2 ^ subtreeHeight = k.val := fun k hk ↦ by
    have hdm := Nat.div_add_mod k.val (2 ^ subtreeHeight)
    have hk' : k.val / 2 ^ subtreeHeight = 0 := hk
    rw [hk', Nat.mul_zero, Nat.zero_add] at hdm
    exact hdm
  have hiff : ∀ digest : MessageDigest, Concrete.digestIndex digest = i ↔
      Landed (Concrete.digestIndex digest) ∧ (Lifetime.localDigestView digest).1 = j := by
    intro digest
    simp only [Lifetime.localDigestView, Lifetime.localFullView, Concrete.fullDigestView, j,
      Fin.mk.injEq]
    constructor
    · rintro rfl
      exact ⟨hi, rfl⟩
    · rintro ⟨hl, he⟩
      apply Fin.ext
      rw [← hmod _ hl, he, hmod _ hi]
  have hcard : (Finset.univ.filter fun x : Lifetime.KeptDigestView ↦ x.1 = j).card =
      Fintype.card (FTree → FLeaf) := by
    rw [show (Finset.univ.filter fun x : Lifetime.KeptDigestView ↦ x.1 = j) =
      {j} ×ˢ Finset.univ by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, and_true], Finset.card_product,
      Finset.card_singleton, one_mul, Finset.card_univ]
  calc Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[Concrete.blockIndex u = i]
      = Pr{let d ← ($ᵗ MessageDigest : ProbComp MessageDigest)}[Concrete.digestIndex d = i] :=
        hcalls.trans hdigest
    _ = Pr{let d ← ($ᵗ MessageDigest : ProbComp MessageDigest)}[Landed (Concrete.digestIndex d) ∧
          (Lifetime.localDigestView d).1 = j] := prEvent_congr _ _ _ fun d ↦ hiff d
    _ = _ := by rw [hland, SampleableType.prEvent_uniformSample, hcard]

theorem landDecode_eq_none_iff (u : HashOutput) :
    landDecode u = none ↔ ¬ Landed (Concrete.blockIndex u) := by
  unfold landDecode
  split_ifs with h <;> simp [h]

/-- The kept indices, a nonempty set. -/
theorem card_landed_ne_zero : (Finset.univ.filter fun i : Index ↦ Landed i).card ≠ 0 :=
  Finset.card_ne_zero.2 ⟨⟨0, Nat.two_pow_pos _⟩, by simp [Landed]⟩

/-- A uniform digest call: a share `failMass landDecode` of rejections, and otherwise a uniform
kept index. -/
theorem sum_landed (S : Index → ℝ≥0∞) (B : ℝ≥0∞) :
    ∑ u : HashOutput, (Fintype.card HashOutput : ℝ≥0∞)⁻¹ *
        (if Landed (Concrete.blockIndex u) then S (Concrete.blockIndex u) else B) =
      Completeness.failMass landDecode * B + (1 - Completeness.failMass landDecode) *
        ((∑ i ∈ Finset.univ.filter fun i : Index ↦ Landed i, S i) /
          ((Finset.univ.filter fun i : Index ↦ Landed i).card : ℝ≥0∞)) := by
  obtain ⟨q, hq⟩ := exists_prEvent_blockIndex
  set κ : ℝ≥0∞ := (Fintype.card HashOutput : ℝ≥0∞)⁻¹
  set L := Finset.univ.filter fun i : Index ↦ Landed i
  have hK0 : (Fintype.card HashOutput : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hKt : (Fintype.card HashOutput : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  -- the kept part
  have hkept : ∀ S : Index → ℝ≥0∞, ∑ u : HashOutput,
      κ * (if Landed (Concrete.blockIndex u) then S (Concrete.blockIndex u) else 0) =
        q * ∑ i ∈ L, S i := by
    intro S
    rw [← Finset.sum_fiberwise Finset.univ Concrete.blockIndex, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.1 hu).2],
      Finset.sum_const, nsmul_eq_mul]
    split_ifs with hj
    · rw [← hq j hj, SampleableType.prEvent_uniformSample, div_eq_mul_inv]
      ring
    · rw [mul_zero, mul_zero]
  -- the rejected part
  have hfail : ∀ B : ℝ≥0∞, ∑ u : HashOutput,
      κ * (if Landed (Concrete.blockIndex u) then 0 else B) =
        Completeness.failMass landDecode * B := by
    intro B
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      Completeness.failMass, div_eq_mul_inv]
    have hf : (Finset.univ.filter fun u : HashOutput ↦ landDecode u = none) =
        Finset.univ.filter fun u ↦ ¬ Landed (Concrete.blockIndex u) :=
      Finset.filter_congr fun u _ ↦ landDecode_eq_none_iff u
    rw [hf]
    ring
  have hone : Completeness.failMass landDecode + q * (L.card : ℝ≥0∞) = 1 := by
    have h1 := hkept fun _ ↦ 1
    have h2 := hfail 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [mul_one] at h2
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    calc ∑ u : HashOutput, (κ * (if Landed (Concrete.blockIndex u) then 0 else 1) +
          κ * (if Landed (Concrete.blockIndex u) then 1 else 0))
        = ∑ _u : HashOutput, κ := Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        exact ENNReal.mul_inv_cancel hK0 hKt
  have hsub : 1 - Completeness.failMass landDecode = q * (L.card : ℝ≥0∞) := by
    have hft : Completeness.failMass landDecode ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hone]; exact le_self_add)
    rw [← hone, add_comm]
    exact ENNReal.add_sub_cancel_right hft
  calc ∑ u : HashOutput, κ * (if Landed (Concrete.blockIndex u) then S (Concrete.blockIndex u) else B)
      = ∑ u : HashOutput, (κ * (if Landed (Concrete.blockIndex u) then 0 else B) +
          κ * (if Landed (Concrete.blockIndex u) then S (Concrete.blockIndex u) else 0)) :=
        Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    _ = Completeness.failMass landDecode * B + q * ∑ i ∈ L, S i := by
        rw [Finset.sum_add_distrib, hfail, hkept]
    _ = _ := by
        rw [hsub, mul_assoc, ENNReal.mul_div_cancel (by exact_mod_cast card_landed_ne_zero)
          (ENNReal.natCast_ne_top _)]

theorem tsum_uniform_hash (x : HashInput) (F : HashOutput → ℝ≥0∞) :
    ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range (.inl x) :
        ProbComp ((RoSpec HashOutput ShakeOutput).Range (.inl x)))}[v = u] * F u =
      ∑ u : HashOutput, (Fintype.card HashOutput : ℝ≥0∞)⁻¹ * F u := by
  rw [tsum_fintype]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [SampleableType.prEvent_uniformSample_eq_singleton]; rfl

/-! ### The randomizer search over fresh inputs -/

omit [Params] in
/-- One attempt: a rejection share `ρ' ≤ ρ` keeps the potential below the fixed point `M`. -/
theorem attempt_le (ρ ρ' S M V P : ℝ≥0∞) (hz : 1 ≤ z) (hρ : ρ' ≤ ρ) (hρ1 : ρ ≤ 1)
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

/-- The randomizer search over fresh inputs, then a continuation: the continuation of a kept index
`i` has mean at most `S i`, so the whole has mean at most the search's factor times the average of
`S` over the kept indices. -/
theorem potMean_search_bind_le {δ : Type} (φ : δ → ℝ≥0∞) {Mg V : ℝ≥0∞} (hz : 1 ≤ z)
    (hg : (1 - landFail) * z + landFail * z * Mg ≤ Mg) (hg1 : z ≤ Mg)
    (inputs : ℕ → HashInput) (success : ℕ → Index → OracleComp TwoHash γ)
    (k : Option γ → OracleComp TwoHash δ) (Inv : Cache → Prop) (S : Index → ℝ≥0∞)
    (hS1 : 1 ≤ (∑ i ∈ Finset.univ.filter fun i : Index ↦ Landed i, S i) /
      ((Finset.univ.filter fun i : Index ↦ Landed i).card : ℝ≥0∞))
    (hsearch : ∀ t, inputs t ∈ searchClass)
    (hinv : ∀ c t u, Inv c → Inv (c.cacheQuery (.inl (inputs t)) u))
    (hnone : ∀ c, Inv c → potMean z φ (k none) c ≤ V)
    (hsucc : ∀ t u c, Landed (Concrete.blockIndex u) → Inv c → c (.inl (inputs t)) = some u →
      potMean z φ (some <$> success t (Concrete.blockIndex u) >>= k) c ≤ S (Concrete.blockIndex u)) :
    ∀ N t c, Inv c → (∀ s, t ≤ s → s < t + N → c (.inl (inputs s)) = none) →
      (∀ s s', t ≤ s → s < t + N → t ≤ s' → s' < t + N → inputs s = inputs s' → s = s') →
      potMean z φ (search inputs landDecode success N t >>= k) c ≤
        (Mg + V * (landFail * z) ^ N) * ((∑ i ∈ Finset.univ.filter fun i : Index ↦ Landed i, S i) /
          ((Finset.univ.filter fun i : Index ↦ Landed i).card : ℝ≥0∞)) := by
  set A := (∑ i ∈ Finset.univ.filter fun i : Index ↦ Landed i, S i) /
    ((Finset.univ.filter fun i : Index ↦ Landed i).card : ℝ≥0∞)
  intro N
  induction N with
  | zero =>
    intro t c hc _ _
    rw [show search inputs landDecode success 0 t = pure none from rfl, pure_bind]
    calc potMean z φ (k none) c ≤ V := hnone c hc
      _ ≤ Mg + V * (landFail * z) ^ 0 := by rw [pow_zero, mul_one]; exact le_add_self
      _ ≤ _ := le_mul_of_one_le_right' hS1
  | succ N ih =>
    intro t c hc hfresh hinj
    have hsw : searchWeight (.inl (inputs t)) = 1 := by simp [searchWeight, hsearch t]
    rw [Signing.search, bind_assoc, show (Concrete.oracleHash (inputs t) : OracleComp TwoHash HashOutput) =
      liftM (TwoHash.query (.inl (inputs t))) from rfl, potMean_query_bind,
      tsum_roRun_hash_of_none (hfresh t le_rfl (by omega)), hsw, pow_one]
    calc _ ≤ ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range (.inl (inputs t)) :
            ProbComp ((RoSpec HashOutput ShakeOutput).Range (.inl (inputs t))))}[v = u] *
          (z * if Landed (Concrete.blockIndex u) then S (Concrete.blockIndex u)
            else (Mg + V * (landFail * z) ^ N) * A) := by
          refine tsum_le_tsum fun u ↦ mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
          dsimp only
          by_cases hl : Landed (Concrete.blockIndex u)
          · have hd : landDecode u = some (Concrete.blockIndex u) := by simp [landDecode, hl]
            simp only [hd, hl, ↓reduceIte]
            exact hsucc t u _ hl (hinv c t u hc) (QueryCache.cacheQuery_self _ _ _)
          · have hd : landDecode u = none := (landDecode_eq_none_iff u).2 hl
            simp only [hd, hl, ↓reduceIte]
            refine ih (t + 1) _ (hinv c t u hc) (fun s hs hs' ↦ ?_)
              (fun s s' a b a' b' ↦ hinj s s' (by omega) (by omega) (by omega) (by omega))
            have hne : (Sum.inl (inputs s) : (RoSpec HashOutput ShakeOutput).Domain) ≠
                Sum.inl (inputs t) := fun h ↦ by
              have := hinj s t (by omega) (by omega) le_rfl (by omega) (Sum.inl.inj h)
              omega
            rw [QueryCache.cacheQuery_of_ne _ _ hne]
            exact hfresh s (by omega) (by omega)
      _ = z * (Completeness.failMass landDecode * ((Mg + V * (landFail * z) ^ N) * A) +
            (1 - Completeness.failMass landDecode) * A) := by
          rw [tsum_uniform_hash, ← sum_landed, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = A * (Completeness.failMass landDecode * (z * (Mg + V * (landFail * z) ^ N)) +
            (1 - Completeness.failMass landDecode) * (z * 1)) := by ring
      _ ≤ A * (Mg + V * (landFail * z * (landFail * z) ^ N)) :=
          mul_le_mul' le_rfl (attempt_le landFail _ 1 Mg V _ hz failMass_landDecode tsub_le_self
            (by rw [mul_one]; exact hg1) (by rw [mul_one]; exact hg))
      _ = (Mg + V * (landFail * z) ^ (N + 1)) * A := by rw [pow_succ']; ring

/-! ### One signature -/

/-- What the signer does after its randomizer search. -/
def signTail (sk : Seeded.SecretKey) (m : Message) :
    Option (Randomness × Index) → OracleComp TwoHash (Option Signature)
  | none => pure none
  | some (randomness, _) => do
      let digest ← Concrete.messageDigest sk.parameter sk.root m randomness
      let index := Concrete.digestIndex digest
      let opening ← Seeded.forsOpen sk.parameter index (Concrete.digestLeaves digest) sk.seed
      let some layers ← Concrete.sequenceLayers (fun lay ↦ Seeded.signLayer sk index lay)
        | return none
      return some ⟨randomness, opening, layers⟩

theorem sign_eq_signTail (sk : Seeded.SecretKey) (m : Message) :
    (Seeded.sign sk m : OracleComp TwoHash (Option Signature)) =
      (leanSphincs.deriveRandomizer sk.prf sk.parameter m : OracleComp TwoHash Randomness) >>=
        fun base ↦ (Seeded.signDigestLoop sk m digestAttemptLimit base :
          OracleComp TwoHash (Option (Randomness × Index))) >>= signTail sk m := by
  unfold Seeded.sign
  refine bind_congr fun base ↦ bind_congr fun r ↦ ?_
  rcases r with _ | ⟨R, i⟩ <;> rfl

/-- A continuation that maps a result to a result of the same weight. -/
theorem potMean_bind_pen {σ τ : Type} {V : ℝ≥0∞} (oa : OracleComp TwoHash (Option σ))
    (g : Option σ → OracleComp TwoHash (Option τ))
    (hg : ∀ a, ∃ b, g a = pure b ∧ pen V b = pen V a) (c : Cache) :
    potMean z (pen V) (oa >>= g) c = potMean z (pen V) oa c := by
  rw [potMean_bind, potMean]
  refine tsum_congr fun o ↦ ?_
  obtain ⟨b, hb, hp⟩ := hg o.1.1.1
  rw [hb, potMean_pure, hp]

/-- After a kept randomizer whose digest input is cached: the digest's search queries, then the FORS
opening, averaged out, then the layers, which do not see the randomizer and digest entries. -/
theorem potMean_signTail_le {V : ℝ≥0∞} (hz : 1 ≤ z) (sk : Seeded.SecretKey) (m : Message)
    (R : Randomness) (index : Index) {u : HashOutput} {c c' : Cache}
    (hu : c' (.inl (messageDigestInput sk.parameter sk.root m R)) = some u)
    (hagree : AgreeOn layerClass c' c) :
    potMean z (pen V) (signTail sk m (some (R, index))) c' ≤
      z ^ (digestCalls * digestCallCost) *
        potMean z (pen V) (Concrete.sequenceLayers (fun lay ↦
          Seeded.signLayer sk (Concrete.blockIndex u) lay) :
          OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay))) c := by
  have hcost : 1 ≤ digestCallCost := by
    unfold digestCallCost Cost.callCost
    omega
  simp only [signTail]
  rw [potMean_messageDigest_of_some hu]
  refine mul_le_mul' (pow_le_pow_right₀ hz (Nat.le_mul_of_pos_right _ hcost)) (le_of_eq ?_)
  rw [Concrete.digestIndex_truncate]
  set layers := (Concrete.sequenceLayers (fun lay ↦ Seeded.signLayer sk (Concrete.blockIndex u) lay) :
    OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay)))
  set fors := (Seeded.forsOpen sk.parameter (Concrete.blockIndex u)
    (Concrete.digestLeaves (truncateMessageDigest fun _ ↦ u)) sk.seed :
    OracleComp TwoHash (FTree → TreeOpening))
  have h0 : ∀ o ∈ support (run fors c'), o.1.1.2 = 0 := fun o ho ↦
    (run_support (A := tweakClass) (C := Set.univ) (Set.subset_univ _) _ _ c'
      (CostAtMost.forsOpen _ _ _ _) (AllIn.forsOpen _ _ _ _) (fun _ _ ↦ trivial) o ho).2.2.2
      tweakClass_disjoint_searchClass
  rw [potMean_bind]
  calc ∑' o, Pr{let y ← run fors c'}[y = o] * (z ^ o.1.1.2 * potMean z (pen V) _ o.2)
      = ∑' o, Pr{let y ← run fors c'}[y = o] *
          roMean (simulateQ (hashW shakeXofReading.cut) (withQueryCost searchWeight layers))
            (fun o ↦ z ^ o.2 * pen V o.1) o.2 := by
        refine tsum_congr fun o ↦ ?_
        by_cases ho : o ∈ support (run fors c')
        · rw [h0 o ho, pow_zero, one_mul, roMean_eq_potMean]
          congr 1
          refine potMean_bind_pen _ _ (fun a ↦ ?_) _
          rcases a with _ | l
          · exact ⟨none, rfl, rfl⟩
          · exact ⟨some _, rfl, rfl⟩
        · rw [prEvent_eq_zero_of_not_mem_support _ ho, zero_mul, zero_mul]
    _ = roMean (simulateQ (hashW shakeXofReading.cut) (withQueryCost searchWeight layers))
          (fun o ↦ z ^ o.2 * pen V o.1) c' :=
        tsum_roRun_harmonic (harmonic_roMean _ _) _ c'
    _ = potMean z (pen V) layers c := by
        rw [roMean_eq_potMean]
        exact potMean_agree _ _ (AllIn.layers _ _) hagree

theorem one_le_potMean {φ : α → ℝ≥0∞} (hz : 1 ≤ z) (hφ : ∀ a, 1 ≤ φ a)
    (oa : OracleComp TwoHash α) (c : Cache) : 1 ≤ potMean z φ oa c :=
  calc (1 : ℝ≥0∞) = ∑' o, Pr{let y ← run oa c}[y = o] := (tsum_prEvent_eq_one _).symm
    _ ≤ potMean z φ oa c := tsum_le_tsum fun _ ↦
        le_mul_of_one_le_right' (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hz) (hφ _))

theorem one_le_landedAverage (f : Index → ℝ≥0∞) (hf : ∀ i, 1 ≤ f i) :
    1 ≤ (∑ i ∈ Finset.univ.filter fun i : Index ↦ Landed i, f i) /
      ((Finset.univ.filter fun i : Index ↦ Landed i).card : ℝ≥0∞) := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast card_landed_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  calc ((Finset.univ.filter fun i : Index ↦ Landed i).card : ℝ≥0∞)
      = ∑ i ∈ Finset.univ.filter fun i : Index ↦ Landed i, (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hf i

/-- One signature of a message whose randomizer and digest inputs are not cached: the randomizer
search's factor, the digest's search queries, and the layers over a uniform kept index, from the same
cache. -/
theorem potMean_sign_le {Mg V : ℝ≥0∞} (hz : 1 ≤ z) (hV : 1 ≤ V)
    (hg : (1 - landFail) * z + landFail * z * Mg ≤ Mg) (hg1 : z ≤ Mg)
    (sk : Seeded.SecretKey) (m : Message) (c : Cache)
    (hr : c (.inl (randomizerHashInput sk.prf sk.parameter m)) = none)
    (hd : ∀ R, c (.inl (messageDigestInput sk.parameter sk.root m R)) = none) :
    potMean z (pen V) (Seeded.sign sk m : OracleComp TwoHash (Option Signature)) c ≤
      (Mg + V * (landFail * z) ^ digestAttemptLimit) * z ^ (digestCalls * digestCallCost) *
        ((∑ i ∈ Finset.univ.filter fun i : Index ↦ Landed i,
            potMean z (pen V) (Concrete.sequenceLayers (fun lay ↦ Seeded.signLayer sk i lay) :
              OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay))) c) /
          ((Finset.univ.filter fun i : Index ↦ Landed i).card : ℝ≥0∞)) := by
  set L := Finset.univ.filter fun i : Index ↦ Landed i
  set S : Index → ℝ≥0∞ := fun i ↦ z ^ (digestCalls * digestCallCost) *
    potMean z (pen V) (Concrete.sequenceLayers (fun lay ↦ Seeded.signLayer sk i lay) :
      OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay))) c
  have hS : (∑ i ∈ L, S i) / (L.card : ℝ≥0∞) = z ^ (digestCalls * digestCallCost) *
      ((∑ i ∈ L, potMean z (pen V) (Concrete.sequenceLayers (fun lay ↦ Seeded.signLayer sk i lay) :
        OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay))) c) / (L.card : ℝ≥0∞)) := by
    rw [← mul_div_assoc, Finset.mul_sum]
  have hS1 : 1 ≤ (∑ i ∈ L, S i) / (L.card : ℝ≥0∞) := by
    rw [hS]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hz)
      (one_le_landedAverage _ fun i ↦ one_le_potMean hz (one_le_pen hV) _ _)
  have hxr : randomizerHashInput sk.prf sk.parameter m ∈ randomizerClass := ⟨_, _, _, rfl⟩
  have hsw : searchWeight (.inl (randomizerHashInput sk.prf sk.parameter m)) = 0 := by
    simp [searchWeight, Set.disjoint_left.1 randomizerClass_disjoint_searchClass hxr]
  rw [sign_eq_signTail]
  unfold leanSphincs.deriveRandomizer
  simp only [bind_assoc, pure_bind]
  rw [show (Concrete.oracleHash (randomizerHashInput sk.prf sk.parameter m) :
      OracleComp TwoHash HashOutput) =
      liftM (TwoHash.query (.inl (randomizerHashInput sk.prf sk.parameter m))) from rfl,
    potMean_query_bind, tsum_roRun_hash_of_none hr, hsw, pow_zero]
  rw [mul_assoc, ← hS]
  calc _ ≤ ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range
          (.inl (randomizerHashInput sk.prf sk.parameter m)) :
          ProbComp ((RoSpec HashOutput ShakeOutput).Range
            (.inl (randomizerHashInput sk.prf sk.parameter m))))}[v = u] *
        ((Mg + V * (landFail * z) ^ digestAttemptLimit) * ((∑ i ∈ L, S i) / (L.card : ℝ≥0∞))) := by
        refine tsum_le_tsum fun u ↦ mul_le_mul' le_rfl ?_
        rw [one_mul]
        dsimp only
        rw [signDigestLoop_eq_search]
        refine potMean_search_bind_le (pen V) hz hg hg1 _ _ (signTail sk m)
          (fun c' ↦ AgreeOn layerClass c' c) S hS1
          (fun t ↦ digestClass_subset_searchClass (digestInputs_mem _ _ _ t))
          (fun c' t u h ↦ h.cacheQuery_left
            (messageDigestInput_not_mem_layerClass _ _ _ _) u)
          (fun c' _ ↦ by rw [signTail, potMean_pure]; exact le_rfl)
          (fun t u c' _ hc' hu ↦ by
            rw [map_pure, pure_bind]
            exact potMean_signTail_le hz sk m _ _ hu hc')
          digestAttemptLimit 0 _
          (AgreeOn.cacheQuery_left ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
            (randomizerHashInput_not_mem_layerClass _ _ _) u)
          (fun s _ _ ↦ ?_) (fun s s' _ hs _ hs' h ↦ digestInputs_inj _ _ _ ?_ ?_ h)
        · have hne : (Sum.inl (digestInputs sk m (truncateHashBE u) s) :
              (RoSpec HashOutput ShakeOutput).Domain) ≠
              Sum.inl (randomizerHashInput sk.prf sk.parameter m) := fun h ↦ by
            have h1 := length_of_mem_digestClass (digestInputs_mem sk m (truncateHashBE u) s)
            rw [Sum.inl.inj h, length_of_mem_randomizerClass hxr] at h1
            omega
          rw [QueryCache.cacheQuery_of_ne _ _ hne]
          exact hd _
        · simp only [digestAttemptLimit] at hs
          omega
        · simp only [digestAttemptLimit] at hs'
          omega
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

end leanSphincs.Signing

end
