module

public import Proof.Adaptive.Fresh
public import Proof.Correctness.Transfer

@[expose] public section

/-! The game of `adaptiveScheme` with the two random oracles. After key generation, the potential
`Φ c = Σ_{m ∈ Members} signMean m c + (B - |Members|) · G · keyMean c` does not grow on average at a
query: the means are martingales of the cache, and a query that makes a new member costs one unit of
the budget, whose share `G · keyMean` bounds the new member's mean (`signMean_le_of_not_mem`). The
adversary's phase adds at most one member per own hash query and per signing request; the final
signature's mean is at most `Φ`; so its chance to be slow is at most `B · G · L³ / z^(T+1)`, where
`L` bounds the mean of one layer from a key-generation cache (`keyMean_le`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

/-- The adversary's phase of the random-oracle game: its queries passed on, its requests signed and
logged. -/
noncomputable def romPhase (T : ℕ) (sk : Seeded.SecretKey) {α : Type}
    (oa : OracleComp (World HashOutput ShakeOutput + (Message →ₒ Option Signature)) α) :
    OracleComp (World HashOutput ShakeOutput) (α × QueryLog (Message →ₒ Option Signature)) :=
  (simulateQ (QueryImpl.ofLift (World HashOutput ShakeOutput)
      (WriterT (QueryLog (Message →ₒ Option Signature)) (OracleComp (World HashOutput ShakeOutput))) +
    signingOracle shakeXofReading.cut (adaptiveScheme T) sk) oa).run

/-- The run of a computation with the two random oracles from a cache. -/
noncomputable abbrev roRunW {α : Type} (X : OracleComp (World HashOutput ShakeOutput) α) (c : Cache) :
    ProbComp (α × Cache) :=
  (simulateQ (RoSpec HashOutput ShakeOutput).romImpl X).run c

theorem romPhase_pure (T : ℕ) (sk : Seeded.SecretKey) {α : Type} (a : α) :
    romPhase T sk (pure a) = pure (a, []) := by
  simp [romPhase]

theorem romPhase_query_bind_inl (T : ℕ) (sk : Seeded.SecretKey) {α : Type}
    (t : (World HashOutput ShakeOutput).Domain)
    (k : (World HashOutput ShakeOutput).Range t →
      OracleComp (World HashOutput ShakeOutput + (Message →ₒ Option Signature)) α) :
    romPhase T sk (liftM ((World HashOutput ShakeOutput +
        (Message →ₒ Option Signature)).query (.inl t)) >>= k) =
      liftM ((World HashOutput ShakeOutput).query t) >>= fun u ↦ romPhase T sk (k u) := by
  have h : (liftM ((World HashOutput ShakeOutput).query t) :
      WriterT (QueryLog (Message →ₒ Option Signature))
        (OracleComp (World HashOutput ShakeOutput)) _).run =
      (fun u ↦ (u, [])) <$> (liftM ((World HashOutput ShakeOutput).query t) :
        OracleComp (World HashOutput ShakeOutput) _) := rfl
  simp [romPhase, h]

theorem romPhase_query_bind_inr (T : ℕ) (sk : Seeded.SecretKey) {α : Type} (m : Message)
    (k : Option Signature →
      OracleComp (World HashOutput ShakeOutput + (Message →ₒ Option Signature)) α) :
    romPhase T sk (liftM ((World HashOutput ShakeOutput +
        (Message →ₒ Option Signature)).query (.inr m)) >>= k) =
      simulateQ (hashW shakeXofReading.cut) (Seeded.sign sk m : OracleComp TwoHash (Option Signature))
        >>= fun u ↦ (fun z ↦ (z.1, (⟨m, u⟩ : (_ : Message) × Option Signature) :: z.2)) <$>
          romPhase T sk (k u) := by
  simp [romPhase, signingOracle, adaptiveScheme]

theorem roRunW_query_bind {β : Type} (t : (World HashOutput ShakeOutput).Domain)
    (k : (World HashOutput ShakeOutput).Range t → OracleComp (World HashOutput ShakeOutput) β)
    (c : Cache) :
    roRunW (liftM ((World HashOutput ShakeOutput).query t) >>= k) c =
      ((RoSpec HashOutput ShakeOutput).romImpl t).run c >>= fun w ↦ roRunW (k w.1) w.2 := by
  simp only [roRunW, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- One query of the adversary adds at most one member, and none at a coin. -/
theorem members_romStep (sk : Seeded.SecretKey) (t : (World HashOutput ShakeOutput).Domain)
    (c : Cache) (hfin : (Members sk c).Finite) (w : (World HashOutput ShakeOutput).Range t × Cache)
    (hw : w ∈ support (((RoSpec HashOutput ShakeOutput).romImpl t).run c)) :
    (Members sk w.2).Finite ∧
      (Members sk w.2).ncard ≤ (Members sk c).ncard + advHashCalls (Sum.inl t : _ ⊕ Message) := by
  rcases t with n | s
  · rw [roSim.run_apply_inl, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    exact ⟨hfin, by simp [advHashCalls]⟩
  · rw [romImpl_inr_run] at hw
    obtain ⟨S, hS, hcq⟩ := members_cacheQuery sk c s
    rcases h : c s with _ | v
    · rw [roStep_of_none h, mem_support_bind_iff] at hw
      obtain ⟨u, -, hw⟩ := hw
      rw [mem_support_pure_iff] at hw
      subst hw
      rw [hcq u]
      refine ⟨hfin.union hS.finite, (Set.ncard_union_le _ _).trans ?_⟩
      have := (Set.ncard_le_one hS.finite).2 fun a ha b hb ↦ hS ha hb
      simp only [advHashCalls]
      omega
    · rw [roStep_of_some h, mem_support_pure_iff] at hw
      subst hw
      exact ⟨hfin, by simp [advHashCalls]⟩

/-- A signing request of `m` adds at most `m`. -/
theorem members_signW (sk : Seeded.SecretKey) (m : Message) (c : Cache) (w : Option Signature × Cache)
    (hw : w ∈ support (roRunW (simulateQ (hashW shakeXofReading.cut)
      (Seeded.sign sk m : OracleComp TwoHash (Option Signature))) c)) :
    Members sk w.2 ⊆ insert m (Members sk c) := by
  have e := roRun_map Prod.fst
    (withQueryCost searchWeight (Seeded.sign sk m : OracleComp TwoHash (Option Signature))) c
  rw [fst_map_withQueryCost] at e
  have hw' : w ∈ support (roRun (Seeded.sign sk m : OracleComp TwoHash (Option Signature)) c) := hw
  rw [e, support_map] at hw'
  obtain ⟨o, ho, rfl⟩ := hw'
  exact members_sign sk m c o ho

/-- The adversary's phase adds at most one member per own hash query and per signing request. -/
theorem members_romPhase (T : ℕ) (sk : Seeded.SecretKey) {α : Type}
    (oa : OracleComp (World HashOutput ShakeOutput + (Message →ₒ Option Signature)) α) :
    ∀ (q N : ℕ), QueryCostAtMost oa advHashCalls q → QueryCostAtMost oa requestCalls N →
      ∀ c : Cache, (Members sk c).Finite → ∀ o ∈ support (roRunW (romPhase T sk oa) c),
        (Members sk o.2).Finite ∧ (Members sk o.2).ncard ≤ (Members sk c).ncard + q + N := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro q N _ _ c hfin o ho
    rw [romPhase_pure] at ho
    simp only [roRunW, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact ⟨hfin, by dsimp only; omega⟩
  | query_bind t k ih =>
    intro q N hq hN c hfin o ho
    rw [isWeightBound_query_bind_iff] at hq hN
    rcases t with t | m
    · rw [romPhase_query_bind_inl, roRunW_query_bind, mem_support_bind_iff] at ho
      obtain ⟨w, hw, ho⟩ := ho
      obtain ⟨hf, hle⟩ := members_romStep sk t c hfin w hw
      simp only [requestCalls, Nat.sub_zero] at hN
      have h := ih w.1 _ N (hq.2 w.1) (hN.2 w.1) w.2 hf o ho
      exact ⟨h.1, by have := hq.1; omega⟩
    · rw [romPhase_query_bind_inr, roRunW, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at ho
      obtain ⟨w, hw, ho⟩ := ho
      rw [simulateQ_map, StateT.run_map, support_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      have hsub := members_signW sk m c w hw
      have hf : (Members sk w.2).Finite := (hfin.insert m).subset hsub
      have hle := (Set.ncard_le_ncard hsub (hfin.insert m)).trans (Set.ncard_insert_le _ _)
      simp only [advHashCalls, Nat.sub_zero] at hq
      simp only [requestCalls] at hN
      have h := ih w.1 q _ (hq.2 w.1) (hN.2 w.1) w.2 hf o' ho'
      exact ⟨h.1, by dsimp only at h ⊢; have := hN.1; omega⟩

open Classical in
/-- The potential of a cache: the members' means, and the remaining budget at `G · keyMean`. -/
noncomputable def adaptivePotential (z V G : ℝ≥0∞) (B : ℕ) (sk : Seeded.SecretKey) (c : Cache) :
    ℝ≥0∞ :=
  (∑' m, if m ∈ Members sk c then signMean z V sk m c else 0) +
    ((B - (Members sk c).ncard : ℕ) : ℝ≥0∞) * (G * keyMean z V sk c)

/-- The potential does not grow on average at a fresh query that keeps `Members` within `B - 1`. -/
theorem adaptivePotential_step {z Mg V : ℝ≥0∞} (hz : 1 ≤ z) (hV : 1 ≤ V)
    (hg : (1 - landFail) * z + landFail * z * Mg ≤ Mg) (hg1 : z ≤ Mg) (B : ℕ)
    (sk : Seeded.SecretKey) (t : (RoSpec HashOutput ShakeOutput).Domain) (c : Cache) (hc : c t = none)
    (hgood : ∀ u, (Members sk (c.cacheQuery t u)).Finite ∧ (Members sk (c.cacheQuery t u)).ncard + 1 ≤ B) :
    ∑' u, Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range t :
        ProbComp ((RoSpec HashOutput ShakeOutput).Range t))}[v = u] *
      adaptivePotential z V ((Mg + V * (landFail * z) ^ digestAttemptLimit) *
        z ^ (digestCalls * digestCallCost)) B sk (c.cacheQuery t u) ≤
      adaptivePotential z V ((Mg + V * (landFail * z) ^ digestAttemptLimit) *
        z ^ (digestCalls * digestCallCost)) B sk c := by
  classical
  set G := (Mg + V * (landFail * z) ^ digestAttemptLimit) * z ^ (digestCalls * digestCallCost)
  set p : (RoSpec HashOutput ShakeOutput).Range t → ℝ≥0∞ := fun u ↦
    Pr{let v ← ($ᵗ (RoSpec HashOutput ShakeOutput).Range t :
      ProbComp ((RoSpec HashOutput ShakeOutput).Range t))}[v = u] with hp
  have hp1 : ∑' u, p u = 1 := tsum_prEvent_eq_one _
  -- the means are martingales
  have hW : ∀ m, ∑' u, p u * signMean z V sk m (c.cacheQuery t u) = signMean z V sk m c :=
    fun m ↦ tsum_roMean_cacheQuery _ _ c t hc
  have hK : ∑' u, p u * keyMean z V sk (c.cacheQuery t u) = keyMean z V sk c := by
    unfold keyMean
    simp only [div_eq_mul_inv, ← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    congr 1
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact Finset.sum_congr rfl fun I _ ↦ tsum_roMean_cacheQuery _ _ c t hc
  obtain ⟨S, hS, hMem⟩ := members_cacheQuery sk c t
  obtain ⟨hfin, hB⟩ := hgood (Classical.arbitrary _)
  rw [hMem] at hfin hB
  have hfin0 : (Members sk c).Finite := hfin.subset Set.subset_union_left
  -- the old members' part
  have hold : ∑' u, p u * (∑' m, if m ∈ Members sk c then signMean z V sk m (c.cacheQuery t u) else 0) =
      ∑' m, if m ∈ Members sk c then signMean z V sk m c else 0 := by
    simp only [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun m ↦ ?_
    split_ifs
    · exact hW m
    · simp
  rcases hS.eq_empty_or_singleton with rfl | ⟨m0, rfl⟩
  · simp only [Set.union_empty] at hMem
    unfold adaptivePotential
    simp only [hMem, mul_add]
    rw [tsum_add, hold]
    refine add_le_add le_rfl (le_of_eq ?_)
    simp only [← mul_assoc]
    rw [show (fun u ↦ p u * ((B - (Members sk c).ncard : ℕ) : ℝ≥0∞) * G * keyMean z V sk (c.cacheQuery t u)) =
      fun u ↦ ((B - (Members sk c).ncard : ℕ) : ℝ≥0∞) * G * (p u * keyMean z V sk (c.cacheQuery t u)) from
        funext fun u ↦ by ring]
    rw [ENNReal.tsum_mul_left, hK]
  · by_cases hm0 : m0 ∈ Members sk c
    · have hMem' : ∀ u, Members sk (c.cacheQuery t u) = Members sk c := fun u ↦ by
        rw [hMem u]; exact Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr hm0)
      unfold adaptivePotential
      simp only [hMem', mul_add]
      rw [tsum_add, hold]
      refine add_le_add le_rfl (le_of_eq ?_)
      rw [show (fun u ↦ p u * (((B - (Members sk c).ncard : ℕ) : ℝ≥0∞) * (G * keyMean z V sk (c.cacheQuery t u)))) =
        fun u ↦ ((B - (Members sk c).ncard : ℕ) : ℝ≥0∞) * G * (p u * keyMean z V sk (c.cacheQuery t u)) from
          funext fun u ↦ by ring]
      rw [ENNReal.tsum_mul_left, hK, mul_assoc]
    · -- a new member `m0`, paid by one unit of the budget
      have hcard : (Members sk c ∪ {m0}).ncard = (Members sk c).ncard + 1 := by
        rw [Set.union_singleton, Set.ncard_insert_of_notMem hm0 hfin0]
      have hsplit : ∀ u, (∑' m, if m ∈ Members sk (c.cacheQuery t u) then
          signMean z V sk m (c.cacheQuery t u) else 0) =
          (∑' m, if m ∈ Members sk c then signMean z V sk m (c.cacheQuery t u) else 0) +
            signMean z V sk m0 (c.cacheQuery t u) := by
        intro u
        have h0 := tsum_ite_eq m0 (fun m ↦ signMean z V sk m (c.cacheQuery t u))
        rw [hMem u, ← h0, ← tsum_add]
        refine tsum_congr fun m ↦ ?_
        by_cases h1 : m ∈ Members sk c
        · have : m ≠ m0 := fun h ↦ hm0 (h ▸ h1)
          simp [h1, this]
        · by_cases h2 : m = m0
          · subst h2; simp [h1]
          · simp [h1, h2]
      unfold adaptivePotential
      simp only [hsplit]
      simp only [hMem, hcard, mul_add]
      rw [tsum_add, tsum_add, hold, hW m0]
      have hlt : (Members sk c).ncard + 1 ≤ B := by rw [hcard] at hB; omega
      have hnew := signMean_le_of_not_mem hz hV hg hg1 sk m0 c hm0
      have hbud : ((B - (Members sk c).ncard : ℕ) : ℝ≥0∞) =
          ((B - ((Members sk c).ncard + 1) : ℕ) : ℝ≥0∞) + 1 := by
        rw [show B - (Members sk c).ncard = (B - ((Members sk c).ncard + 1)) + 1 by omega,
          Nat.cast_add, Nat.cast_one]
      rw [show (fun u ↦ p u * (((B - ((Members sk c).ncard + 1) : ℕ) : ℝ≥0∞) *
          (G * keyMean z V sk (c.cacheQuery t u)))) =
        fun u ↦ ((B - ((Members sk c).ncard + 1) : ℕ) : ℝ≥0∞) * G *
          (p u * keyMean z V sk (c.cacheQuery t u)) from funext fun u ↦ by ring]
      rw [ENNReal.tsum_mul_left, hK, hbud, add_mul, one_mul, add_assoc, ← mul_assoc,
        add_comm (signMean z V sk m0 c)]
      exact add_le_add le_rfl (add_le_add (le_of_eq (by simp only [G, mul_assoc])) hnew)

/-- The final signature's mean is at most the potential, with a unit of budget left. -/
theorem signMean_le_adaptivePotential {z Mg V : ℝ≥0∞} (hz : 1 ≤ z) (hV : 1 ≤ V)
    (hg : (1 - landFail) * z + landFail * z * Mg ≤ Mg) (hg1 : z ≤ Mg) (B : ℕ)
    (sk : Seeded.SecretKey) (m : Message) (c : Cache)
    (hB : (Members sk c).ncard + 1 ≤ B) :
    signMean z V sk m c ≤ adaptivePotential z V ((Mg + V * (landFail * z) ^ digestAttemptLimit) *
        z ^ (digestCalls * digestCallCost)) B sk c := by
  classical
  unfold adaptivePotential
  by_cases hm : m ∈ Members sk c
  · refine le_trans ?_ le_self_add
    refine le_trans (le_of_eq ?_) (le_tsum _ m)
    simp only [hm, ite_true]
  · refine le_trans ?_ le_add_self
    refine (signMean_le_of_not_mem hz hV hg hg1 sk m c hm).trans ?_
    have h1 : (1 : ℝ≥0∞) ≤ ((B - (Members sk c).ncard : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : 1 ≤ B - (Members sk c).ncard)
    exact le_mul_of_one_le_left' h1

/-- Markov: the final signature is slow with chance at most its mean over `z^(T+1)`. -/
theorem prEvent_slow_le_signMean {z : ℝ≥0∞} (hz : 1 ≤ z) (hzt : z ≠ ⊤) (T : ℕ)
    (sk : Seeded.SecretKey) (m : Message) (c : Cache) :
    Pr{let b ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl (simulateQ (hashW shakeXofReading.cut)
        (slowFlag T <$> withQueryCost searchWeight
          (Seeded.sign sk m : OracleComp TwoHash (Option Signature))))).run' c}[b = true] ≤
      signMean z (z ^ (T + 1)) sk m c / z ^ (T + 1) := by
  have hV1 : 1 ≤ z ^ (T + 1) := one_le_pow₀ hz
  have hV0 : z ^ (T + 1) ≠ 0 := fun h0 ↦ by simp [h0] at hV1
  have hVt : z ^ (T + 1) ≠ ⊤ := ENNReal.pow_ne_top hzt
  rw [simulateQ_map, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, prEvent_map]
  calc _ ≤ ∑' o, Pr{let y ← roRunW (simulateQ (hashW shakeXofReading.cut)
                (withQueryCost searchWeight
                  (Seeded.sign sk m : OracleComp TwoHash (Option Signature)))) c}[y = o] *
            (z ^ o.1.2 * pen (z ^ (T + 1)) o.1.1 / z ^ (T + 1)) := by
        refine prEvent_le_tsum_prEvent_mul_cost _ _ _ fun o hev ↦ ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt), one_mul]
        rcases (slowFlag_eq_true T o.1).1 hev with hev | hev
        · rw [hev]
          exact le_mul_of_one_le_left' (one_le_pow₀ hz)
        · calc z ^ (T + 1) = z ^ (T + 1) * 1 := (mul_one _).symm
            _ ≤ z ^ o.1.2 * pen (z ^ (T + 1)) o.1.1 :=
              mul_le_mul' (pow_le_pow_right₀ hz hev) (one_le_pen hV1 _)
    _ = signMean z (z ^ (T + 1)) sk m c / z ^ (T + 1) := by
        simp only [signMean, roMean, div_eq_mul_inv, ← mul_assoc]
        rw [ENNReal.tsum_mul_right]

/-- The game of `adaptiveScheme` with the two random oracles: an adversary that makes at most `q` own
hash queries and `N` signing requests wins with chance at most `(q + N + 1)` fresh bounds. -/
theorem rom_adaptive_le (T : ℕ) {z Mg Mc : ℝ≥0∞} (hz : 1 ≤ z) (hzt : z ≠ ⊤)
    (hg : (1 - landFail) * z + landFail * z * Mg ≤ Mg) (hg1 : z ≤ Mg)
    (hc : (1 - encodeFail) * z + encodeFail * z * Mc ≤ Mc) (hc1 : z ≤ Mc) (q N : ℕ)
    (main : PublicKey × Seeded.SecretKey →
      OracleComp (World HashOutput ShakeOutput + (Message →ₒ Option Signature)) Message)
    (hq : ∀ pk, QueryCostAtMost (main pk) advHashCalls q)
    (hN : ∀ pk, QueryCostAtMost (main pk) requestCalls N) :
    Pr{let r ← romExperiment shakeXofReading.cut (adaptiveScheme T) main}[r.1 = true] ≤
      ((q + N + 1 : ℕ) : ℝ≥0∞) * freshBound z Mg Mc T := by
  classical
  set V := z ^ (T + 1) with hVdef
  have hV : 1 ≤ V := one_le_pow₀ hz
  set G := (Mg + V * (landFail * z) ^ digestAttemptLimit) * z ^ (digestCalls * digestCallCost) with hGdef
  set B := q + N + 1 with hBdef
  -- the experiment as a run with the lazy oracles
  have hexp : Pr{let r ← romExperiment shakeXofReading.cut (adaptiveScheme T) main}[r.1 = true] =
      Pr{let b ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
        (romGame shakeXofReading.cut (adaptiveScheme T) main)).run' ∅}[b = true] := by
    have h1 := Correctness.countedImpl_run_eq
      (romGame shakeXofReading.cut (adaptiveScheme T) main) (∅ : Cache)
    have h2 := Correctness.crun_fst (romGame shakeXofReading.cut (adaptiveScheme T) main) (∅ : Cache)
    have h3 : romExperiment shakeXofReading.cut (adaptiveScheme T) main =
        Prod.fst <$> Correctness.crun (romGame shakeXofReading.cut (adaptiveScheme T) main) ∅ :=
      congrArg (fun x ↦ Prod.fst <$> x) h1
    rw [h3, StateT.run'_eq, ← h2, prEvent_map, prEvent_map, prEvent_map]
  -- the game: the seed, key generation, the adversary's phase, the final signature
  have hG : romGame shakeXofReading.cut (adaptiveScheme T) main =
      (liftM sampleMasterSeed : OracleComp (World HashOutput ShakeOutput) MasterSeed) >>= fun seed ↦
        simulateQ (hashW shakeXofReading.cut)
          (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey)) >>=
        fun keys ↦ romPhase T keys.2 (main keys) >>= fun x ↦
          simulateQ (hashW shakeXofReading.cut) (slowFlag T <$> withQueryCost searchWeight
            (Seeded.sign keys.2 x.1 : OracleComp TwoHash (Option Signature))) := by
    simp [romGame, adaptiveScheme, romPhase]
  have hsplit : ∀ {α β : Type} (X : OracleComp (World HashOutput ShakeOutput) α)
      (f : α → OracleComp (World HashOutput ShakeOutput) β) (c : Cache),
      (simulateQ (RoSpec HashOutput ShakeOutput).romImpl (X >>= f)).run' c =
        roRunW X c >>= fun o ↦ (simulateQ (RoSpec HashOutput ShakeOutput).romImpl (f o.1)).run' o.2 := by
    intro α β X f c
    simp only [roRunW, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [hexp, hG, run'_romImpl_liftM_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun seed _ ↦ ?_
  rw [hsplit]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun o ho ↦ ?_
  set sk := o.1.2
  have hmem0 : Members sk o.2 = ∅ := members_keygen seed sk o ho
  have hbase : KeysIn baseClass o.2 :=
    keysIn_of_allIn (AllIn.keygenFromSeed seed) Set.subset_union_left ∅
      (fun x hx ↦ absurd rfl hx) o ho
  have hends : ∀ x ∈ support (roRunW (romPhase T sk (main o.1)) o.2),
      (Members sk x.2).Finite ∧ (Members sk x.2).ncard + 1 ≤ B := by
    intro x hx
    obtain ⟨h1, h2⟩ := members_romPhase T sk (main o.1) q N (hq _) (hN _) o.2
      (by rw [hmem0]; exact Set.finite_empty) x hx
    rw [hmem0, Set.ncard_empty] at h2
    exact ⟨h1, by omega⟩
  have hmono : ∀ c c', CacheLE c c' → Members sk c ⊆ Members sk c' := by
    intro c c' hcc' m hm
    rcases hm with hm | ⟨R, hR⟩
    · left
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hm
      rw [hcc' _ _ hv]; exact Option.some_ne_none v
    · right
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hR
      exact ⟨R, by rw [hcc' _ _ hv]; exact Option.some_ne_none v⟩
  have hsuper := tsum_supermartingale (adaptivePotential z V G B sk)
    (fun c ↦ (Members sk c).Finite ∧ (Members sk c).ncard + 1 ≤ B)
    (fun c c' hcc' hgood ↦ ⟨hgood.1.subset (hmono c c' hcc'),
      le_trans (Nat.add_le_add_right (Set.ncard_le_ncard (hmono c c' hcc') hgood.1) 1) hgood.2⟩)
    (fun t c hc hgood ↦ adaptivePotential_step hz hV hg hg1 B sk t c hc hgood)
    (romPhase T sk (main o.1)) o.2 hends
  rw [hsplit, prEvent_bind_eq_tsum]
  calc ∑' x, Pr{let y ← roRunW (romPhase T sk (main o.1)) o.2}[y = x] *
        Pr{let b ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
          (simulateQ (hashW shakeXofReading.cut) (slowFlag T <$> withQueryCost searchWeight
            (Seeded.sign sk x.1.1 : OracleComp TwoHash (Option Signature))))).run' x.2}[b = true]
      ≤ ∑' x, Pr{let y ← roRunW (romPhase T sk (main o.1)) o.2}[y = x] *
          (adaptivePotential z V G B sk x.2 / V) := by
        refine tsum_le_tsum fun x ↦ ?_
        by_cases hx : x ∈ support (roRunW (romPhase T sk (main o.1)) o.2)
        · refine mul_le_mul' le_rfl ((prEvent_slow_le_signMean hz hzt T sk x.1.1 x.2).trans ?_)
          exact ENNReal.div_le_div_right
            (signMean_le_adaptivePotential hz hV hg hg1 B sk x.1.1 x.2 (hends x hx).2) _
        · rw [prEvent_eq_zero_of_not_mem_support _ hx, zero_mul, zero_mul]
    _ = (∑' x, Pr{let y ← roRunW (romPhase T sk (main o.1)) o.2}[y = x] *
          adaptivePotential z V G B sk x.2) / V := by
        simp only [div_eq_mul_inv, ← mul_assoc]
        rw [ENNReal.tsum_mul_right]
    _ ≤ adaptivePotential z V G B sk o.2 / V := ENNReal.div_le_div_right hsuper _
    _ ≤ ((q + N + 1 : ℕ) : ℝ≥0∞) * freshBound z Mg Mc T := by
        unfold adaptivePotential freshBound
        simp only [hmem0, Set.mem_empty_iff_false, ite_false, tsum_zero, zero_add, Set.ncard_empty,
          Nat.sub_zero]
        rw [mul_div_assoc]
        refine mul_le_mul' le_rfl (ENNReal.div_le_div_right ?_ _)
        exact mul_le_mul' le_rfl (keyMean_le (V := V) hz hc hc1 sk o.2 hbase)

end leanSphincs.Signing

end
