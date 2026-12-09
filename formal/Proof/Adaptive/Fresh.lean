module

public import Proof.Adaptive.FreshLemmas

@[expose] public section

/-! The signer's mean from a cache. The messages of a key that a cache touches (`Members`): those whose
randomizer input, or a digest input, is cached. For a message outside them the randomizer search is
fresh and its index uniform among the kept ones, so the signer's mean is at most the randomizer
search's factor times the mean of the layers over a uniform kept index (`signMean_le_of_not_mem`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

/-- The mean of `z ^ searches`, `V` times more for a failure, of one signature from the cache `c`. -/
noncomputable def signMean (z V : ℝ≥0∞) (sk : Seeded.SecretKey) (m : Message) (c : Cache) : ℝ≥0∞ :=
  roMean (simulateQ (hashW shakeXofReading.cut)
      (withQueryCost searchWeight (Seeded.sign sk m : OracleComp TwoHash (Option Signature))))
    (fun o ↦ z ^ o.2 * pen V o.1) c

/-- The same for the layers of the signature of a kept index. -/
noncomputable def layersMean (z V : ℝ≥0∞) (sk : Seeded.SecretKey) (index : Index) (c : Cache) :
    ℝ≥0∞ :=
  roMean (simulateQ (hashW shakeXofReading.cut)
      (withQueryCost searchWeight (Concrete.sequenceLayers (fun lay ↦ Seeded.signLayer sk index lay) :
        OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay)))))
    (fun o ↦ z ^ o.2 * pen V o.1) c

/-- The kept indices. -/
def landedIndices : Finset Index := Finset.univ.filter fun index ↦ Landed index

/-- The mean of the layers over a uniform kept index. -/
noncomputable def keyMean (z V : ℝ≥0∞) (sk : Seeded.SecretKey) (c : Cache) : ℝ≥0∞ :=
  (∑ index ∈ landedIndices, layersMean z V sk index c) / (landedIndices.card : ℝ≥0∞)

/-- The messages whose randomizer input or a digest input under the key is cached. -/
def Members (sk : Seeded.SecretKey) (c : Cache) : Set Message :=
  {m | c (Sum.inl (randomizerHashInput sk.prf sk.parameter m)) ≠ none ∨
    ∃ R : Randomness, c (Sum.inl (messageDigestInput sk.parameter sk.root m R)) ≠ none}

/-- A signature of a message outside `Members`: the fresh randomizer search, then the layers of a
uniform kept index. -/
theorem signMean_le_of_not_mem {z Mg V : ℝ≥0∞} (hz : 1 ≤ z) (hV : 1 ≤ V)
    (hg : (1 - landFail) * z + landFail * z * Mg ≤ Mg) (hg1 : z ≤ Mg)
    (sk : Seeded.SecretKey) (m : Message) (c : Cache) (hm : m ∉ Members sk c) :
    signMean z V sk m c ≤
      (Mg + V * (landFail * z) ^ digestAttemptLimit) * z ^ (digestCalls * digestCallCost) *
        keyMean z V sk c := by
  have hr : c (.inl (randomizerHashInput sk.prf sk.parameter m)) = none := by
    by_contra h
    exact hm (Or.inl h)
  have hd : ∀ R, c (.inl (messageDigestInput sk.parameter sk.root m R)) = none := fun R ↦ by
    by_contra h
    exact hm (Or.inr ⟨R, h⟩)
  simp only [signMean, keyMean, layersMean, landedIndices, roMean_eq_potMean]
  exact potMean_sign_le hz hV hg hg1 sk m c hr hd

/-- The layers of one kept index from a cache of base inputs. -/
theorem layersMean_le {z Mc V : ℝ≥0∞} (hz : 1 ≤ z)
    (hc : (1 - encodeFail) * z + encodeFail * z * Mc ≤ Mc) (hc1 : z ≤ Mc)
    (sk : Seeded.SecretKey) (index : Index) (c : Cache) (hcache : KeysIn baseClass c) :
    layersMean z V sk index c ≤ (Mc + V * (encodeFail * z) ^ encodingAttemptLimit) ^ numLayers := by
  have hL : 1 ≤ Mc + V * (encodeFail * z) ^ encodingAttemptLimit := (hz.trans hc1).trans le_self_add
  have hpot : Pot z (pen V) (stageClass 0) (stageClass numLayers)
      (Concrete.sequenceLayers (fun lay ↦ Seeded.signLayer sk index lay) :
        OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay)))
      (∑ lay : Layer, (keyMessageCost lay + otsKeyCost + layerPathCost lay))
      ((Mc + V * (encodeFail * z) ^ encodingAttemptLimit) ^ numLayers) := by
    unfold Concrete.sequenceLayers
    exact pot_sequenceDep hL _ stageClass
      (fun lay : Layer ↦ keyMessageCost lay + otsKeyCost + layerPathCost lay)
      (fun _ _ ↦ stageClass_mono) fun lay ↦ pot_signLayer V hz hc hc1 sk index lay
  obtain ⟨-, h⟩ := hpot c fun x hx ↦ baseClass_subset_stageClass 0 (hcache x hx)
  have hrun : roRun (withQueryCost searchWeight (Concrete.sequenceLayers
        (fun lay ↦ Seeded.signLayer sk index lay) :
          OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay)))) c =
      (fun o ↦ (o.1.1, o.2)) <$> run (Concrete.sequenceLayers
        (fun lay ↦ Seeded.signLayer sk index lay) :
          OracleComp TwoHash (Option ((lay : Layer) → LayerSignature lay))) c := by
    unfold run
    rw [← roRun_map Prod.fst, fst_map_withQueryCost]
  unfold layersMean roMean
  rw [show ∀ X, (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      (simulateQ (hashW shakeXofReading.cut) X)).run c = roRun X c from fun _ ↦ rfl, hrun,
    tsum_prEvent_map_mul]
  exact h

/-- The layers from a cache of base inputs: the potential of each layer, as for one signature. -/
theorem keyMean_le {z Mc V : ℝ≥0∞} (hz : 1 ≤ z)
    (hc : (1 - encodeFail) * z + encodeFail * z * Mc ≤ Mc) (hc1 : z ≤ Mc)
    (sk : Seeded.SecretKey) (c : Cache) (hcache : KeysIn baseClass c) :
    keyMean z V sk c ≤ (Mc + V * (encodeFail * z) ^ encodingAttemptLimit) ^ numLayers := by
  unfold keyMean
  refine ENNReal.div_le_of_le_mul ?_
  calc ∑ index ∈ landedIndices, layersMean z V sk index c
      ≤ ∑ _index ∈ landedIndices, (Mc + V * (encodeFail * z) ^ encodingAttemptLimit) ^ numLayers :=
        Finset.sum_le_sum fun index _ ↦ layersMean_le hz hc hc1 sk index c hcache
    _ = (Mc + V * (encodeFail * z) ^ encodingAttemptLimit) ^ numLayers *
          (landedIndices.card : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A signature of `m` adds at most `m` to `Members`. -/
theorem members_sign (sk : Seeded.SecretKey) (m : Message) (c : Cache)
    (o : (Option Signature × ℕ) × Cache)
    (ho : o ∈ support ((simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      (simulateQ (hashW shakeXofReading.cut)
        (withQueryCost searchWeight (Seeded.sign sk m : OracleComp TwoHash (Option Signature))))).run c)) :
    Members sk o.2 ⊆ insert m (Members sk c) := by
  have hin := cached_of_allIn (allIn_withQueryCost searchWeight (allIn_sign sk m)) c o ho
  intro m' hm'
  by_cases hmm : m' = m
  · exact Or.inl hmm
  refine Or.inr ?_
  rcases hm' with h | ⟨R, h⟩
  · rcases hin _ h with hA | hc
    · exact absurd (eq_of_randomizerHashInput_mem_signClass hA) hmm
    · exact Or.inl hc
  · rcases hin _ h with hA | hc
    · exact absurd (eq_of_messageDigestInput_mem_signClass hA) hmm
    · exact Or.inr ⟨R, hc⟩

/-- One answer added to the cache adds at most one message to `Members`, whatever the answer. -/
theorem members_cacheQuery (sk : Seeded.SecretKey) (c : Cache) (t : (RoSpec HashOutput ShakeOutput).Domain) :
    ∃ S : Set Message, S.Subsingleton ∧ ∀ u, Members sk (c.cacheQuery t u) = Members sk c ∪ S := by
  classical
  refine ⟨{m | Sum.inl (randomizerHashInput sk.prf sk.parameter m) = t ∨
    ∃ R : Randomness, Sum.inl (messageDigestInput sk.parameter sk.root m R) = t}, ?_, fun u ↦ ?_⟩
  · rintro m₁ (h₁ | ⟨R₁, h₁⟩) m₂ (h₂ | ⟨R₂, h₂⟩)
    · exact (Security.randomizerHashInput_injective (Sum.inl_injective (h₁.trans h₂.symm))).2.2
    · exact absurd (Sum.inl_injective (h₁.trans h₂.symm))
        (randomizerHashInput_ne_messageDigestInput _ _ _ _ _ _ _)
    · exact absurd (Sum.inl_injective (h₂.trans h₁.symm))
        (randomizerHashInput_ne_messageDigestInput _ _ _ _ _ _ _)
    · exact (Security.messageDigestInput_injective (Sum.inl_injective (h₁.trans h₂.symm))).2.2.1
  · have hq : ∀ x, (c.cacheQuery t u) x ≠ none ↔ x = t ∨ c x ≠ none := fun x ↦ by
      by_cases hx : x = t
      · subst hx
        simp [QueryCache.cacheQuery_self]
      · simp [hx]
    ext m
    simp only [Members, Set.mem_union, Set.mem_ofPred_eq, hq]
    constructor
    · rintro ((h | h) | ⟨R, h | h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr ⟨R, h⟩)
      · exact Or.inl (Or.inr ⟨R, h⟩)
    · rintro ((h | ⟨R, h⟩) | (h | ⟨R, h⟩))
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨R, Or.inr h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨R, Or.inl h⟩

/-- Key generation leaves no message in `Members`. -/
theorem members_keygen (seed : MasterSeed) (sk : Seeded.SecretKey) (o : (PublicKey × Seeded.SecretKey) × Cache)
    (ho : o ∈ support ((simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      (simulateQ (hashW shakeXofReading.cut)
        (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey)))).run ∅)) :
    Members sk o.2 = ∅ := by
  have hk : KeysIn tweakClass o.2 :=
    keysIn_of_allIn (AllIn.keygenFromSeed seed) subset_rfl ∅ (fun _ hx ↦ absurd rfl hx) o ho
  refine Set.eq_empty_of_forall_notMem fun m hm ↦ ?_
  rcases hm with h | ⟨R, h⟩
  · exact randomizerHashInput_not_mem_tweakClass _ _ _ (hk _ h)
  · exact not_mem_digestClass_of_mem_tweakClass (hk _ h) ⟨_, _, _, _, rfl⟩

end leanSphincs.Signing

end
