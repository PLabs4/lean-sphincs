module

public import Proof.Signing.Potential
public import Proof.Signing.SearchRule
public import Proof.Signing.Classes
public import Proof.Signing.Searches

@[expose] public section

/-! The potential of one layer of a signature with the two random oracles: its message, its counter
search, its path (`pot_signLayer`), and of the layers in sequence (`pot_sequenceDep`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

theorem tweakClass_subset_stageClass (i : ℕ) : tweakClass ⊆ stageClass i :=
  Set.subset_union_left.trans (baseClass_subset_stageClass i)

/-- A message of one hash value is kept, another is replaced by one. -/
def fixLength (message : HashInput) : HashInput :=
  if message.length = hashBytes then message else List.replicate hashBytes 0

theorem fixLength_length (message : HashInput) : (fixLength message).length = hashBytes := by
  unfold fixLength
  split
  · assumption
  · exact List.length_replicate

/-- What a layer's key signs is one hash value. -/
theorem keyMessage_bind_fixLength {β : Type} (P : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (f : HashInput → OracleComp TwoHash β) :
    (Seeded.keyMessage P seed lay tree leaf : OracleComp TwoHash HashInput) >>= f =
      (Seeded.keyMessage P seed lay tree leaf : OracleComp TwoHash HashInput) >>=
        fun message ↦ f (fixLength message) := by
  have h : ∀ d : Digest, fixLength (Concrete.rootPayload d) = Concrete.rootPayload d := fun d ↦ by
    have hd : (Concrete.rootPayload d).length = hashBytes := bytesLE_length _ _
    unfold fixLength
    exact ite_eq_left hd
  unfold Seeded.keyMessage
  split <;> simp only [bind_assoc, pure_bind, h]

/-- The path of a layer's signature: no search query. -/
theorem pot_layerPath {z : ℝ≥0∞} (sk : Seeded.SecretKey) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (i : ℕ) :
    Pot z (fun _ ↦ 1) (stageClass i) (stageClass i)
      (Seeded.layerPath sk lay tree leaf : OracleComp TwoHash (Fin (layerHeight lay) → Digest))
      (layerPathCost lay) 1 :=
  Pot.of_cost (CostAtMost.layerPath _ _ _ _) (AllIn.layerPath _ _ _ _)
    (tweakClass_subset_stageClass i) tweakClass_disjoint_searchClass fun _ ↦ le_rfl

/-- The counter search of a layer on a message of one hash value. -/
theorem pot_otsSign {z Mc : ℝ≥0∞} (V : ℝ≥0∞) (hz : 1 ≤ z)
    (hc : (1 - encodeFail) * z + encodeFail * z * Mc ≤ Mc) (hc1 : z ≤ Mc)
    (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed)
    (msg : HashInput) (hmsg : msg.length = hashBytes) :
    Pot z (pen V) (stageClass lay.val) (stageClass (lay.val + 1))
      (Seeded.otsSignFrom P lay tree leaf seed msg encodingAttemptLimit 0 :
        OracleComp TwoHash (Option (Counter × (ChainIndex → Digest))))
      otsKeyCost (Mc + V * (encodeFail * z) ^ encodingAttemptLimit) := by
  rw [otsSignFrom_eq_search]
  refine Pot.search _ _ _ encodeFail 1 Mc V (stageClass lay.val) (stageClass (lay.val + 1))
    encodingAttemptLimit 0 otsKeyCost hz failMass_decodeOutput tsub_le_self
    (encodeInput_length _ _ _ _ _ hmsg)
    (fun t ↦ encodingClass_subset_searchClass lay (encodeInput_mem _ _ _ _ _ hmsg t))
    (fun t ↦ encodingClass_subset_stageClass lay (encodeInput_mem _ _ _ _ _ hmsg t))
    (stageClass_mono (Nat.le_succ _))
    (fun t _ _ ↦ not_mem_stageClass_of_mem_encodingClass le_rfl (encodeInput_mem _ _ _ _ _ hmsg t))
    (fun s t _ hs _ ht h ↦ Completeness.encodeInput_inj _ _ _ _ _ ?_ ?_ h)
    (fun t v ↦ Pot.of_cost (costAtMost_otsOpen _ _ _ _ _ _ _) (AllIn.otsOpen _ _ _ _ _ _ _)
      (tweakClass_subset_stageClass _) tweakClass_disjoint_searchClass fun _ ↦ le_rfl)
    (by simpa using hc1) (by simpa using hc)
  · simp only [encodingAttemptLimit] at hs
    omega
  · simp only [encodingAttemptLimit] at ht
    omega

/-- One layer: its message, its counter search, its path. -/
theorem pot_signLayer {z Mc : ℝ≥0∞} (V : ℝ≥0∞) (hz : 1 ≤ z)
    (hc : (1 - encodeFail) * z + encodeFail * z * Mc ≤ Mc) (hc1 : z ≤ Mc)
    (sk : Seeded.SecretKey) (index : Index) (lay : Layer) :
    Pot z (pen V) (stageClass lay.val) (stageClass (lay.val + 1))
      (Seeded.signLayer sk index lay : OracleComp TwoHash (Option (LayerSignature lay)))
      (keyMessageCost lay + otsKeyCost + layerPathCost lay)
      (Mc + V * (encodeFail * z) ^ encodingAttemptLimit) := by
  unfold Seeded.signLayer Seeded.layerMessage Seeded.otsSign
  dsimp only
  generalize Concrete.treeIndexAt index lay = tree
  generalize Concrete.leafIndexAt index lay = leaf
  rw [keyMessage_bind_fixLength]
  refine (Pot.bind (N := fun _ ↦ Mc + V * (encodeFail * z) ^ encodingAttemptLimit)
    (B₂ := otsKeyCost + (layerPathCost lay + 0))
    (Pot.of_cost (costAtMost_keyMessage _ _ _ _ _) (AllIn.keyMessage _ _ _ _ _)
      (tweakClass_subset_stageClass _) tweakClass_disjoint_searchClass fun _ ↦ le_rfl)
    fun message ↦ ?_).mono subset_rfl subset_rfl (by omega) le_rfl fun _ ↦ le_rfl
  refine Pot.bind (N := pen V)
    (pot_otsSign V hz hc hc1 _ lay tree leaf _ _ (fixLength_length message)) fun result ↦ ?_
  rcases result with _ | ⟨counter, values⟩
  · exact (Pot.pure (pen V) _ none).mono subset_rfl subset_rfl (Nat.zero_le _) le_rfl
      fun _ ↦ le_rfl
  · exact Pot.bind (N := fun _ ↦ 1) (pot_layerPath _ _ _ _ _) fun path ↦ Pot.pure (pen V) _ _

/-- The computations of `sequenceDep` one after the other: the potentials multiply. -/
theorem pot_sequenceDep {z V L : ℝ≥0∞} (hL : 1 ≤ L) : ∀ {n : ℕ} {α : Fin n → Type}
    (comp : (i : Fin n) → OracleComp TwoHash (Option (α i))) (cls : ℕ → Set HashInput)
    (b : Fin n → ℕ), (∀ i j, i ≤ j → cls i ⊆ cls j) →
    (∀ i : Fin n, Pot z (pen V) (cls i.val) (cls (i.val + 1)) (comp i) (b i) L) →
      Pot z (pen V) (cls 0) (cls n) (Concrete.sequenceDep comp) (∑ i, b i) (L ^ n)
  | 0, _, _, cls, _, _, _ => by
      unfold Concrete.sequenceDep
      exact (Pot.pure (pen V) (cls 0) _).mono subset_rfl subset_rfl (Nat.zero_le _)
        (by simp [pen]) fun _ ↦ le_rfl
  | n + 1, α, comp, cls, b, hcls, h => by
      have hLn : (1 : ℝ≥0∞) ≤ L ^ n := one_le_pow₀ hL
      unfold Concrete.sequenceDep
      rw [Fin.sum_univ_succ]
      refine (Pot.bind (N := fun a ↦ pen V a * L ^ n) (C₁ := cls 1) ((h 0).mul_const (L ^ n))
        fun head ↦ ?_).mono subset_rfl subset_rfl le_rfl (by rw [pow_succ, mul_comm])
        fun _ ↦ le_rfl
      rcases head with _ | head
      · refine (Pot.pure (pen V) (cls (n + 1)) none).mono
          (hcls _ _ (Nat.succ_le_succ (Nat.zero_le n))) subset_rfl (Nat.zero_le _) ?_
          fun _ ↦ le_rfl
        show V ≤ V * L ^ n
        exact le_mul_of_one_le_right' hLn
      · refine (Pot.bind (N := pen V) (B₂ := 0)
          (pot_sequenceDep hL (α := fun i ↦ α i.succ) (fun i ↦ comp i.succ) (fun j ↦ cls (j + 1))
            (fun i ↦ b i.succ) (fun i j hij ↦ hcls _ _ (Nat.succ_le_succ hij)) fun i ↦ h i.succ)
          fun tail ↦ ?_).mono subset_rfl subset_rfl (Nat.add_zero _).le ?_ fun _ ↦ le_rfl
        · rcases tail with _ | tail <;> exact Pot.pure (pen V) _ _
        · show L ^ n ≤ 1 * L ^ n
          rw [one_mul]

end leanSphincs.Signing
