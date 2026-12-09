module

public import Proof.CoverPotential.GenericWitness
public import Proof.CoverBound.NearMoment

@[expose] public section

/-! The near witness. A target is near covered at tree `κ` when the leaf it selects in every other tree is
disclosed by a disclosed view at its index, and so is the sibling of the leaf it selects in tree `κ` (a forged
opening of a leaf needs the value of its sibling, which only an opening of the pair shows); the witness counts
the trees at which the target is near covered. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable


def NearSub (target : View) (κ : FTree) (D : Multiset View) : Prop :=
  ∀ κ', κ' ≠ κ → TreeCovered target κ' D

/-- Some disclosed view at the target's index discloses the sibling of the leaf the target selects in tree `κ`. -/
def SibCovered (target : View) (κ : FTree) (D : Multiset View) : Prop :=
  TreeCovered (target.1, fun κ' => sib (target.2 κ')) κ D

/-- The near witness: the number of trees `κ` at which the target is near covered and the sibling of its leaf
is disclosed. -/
noncomputable def witnessNear (target : View) (D : Multiset View) : ℝ≥0∞ :=
  ∑ κ, if NearSub target κ D ∧ SibCovered target κ D then 1 else 0

theorem nearSub_mono {target : View} {κ : FTree} {small large : Multiset View} (hle : small ≤ large)
    (h : NearSub target κ small) : NearSub target κ large :=
  fun κ' hκ => treeCovered_mono hle (h κ' hκ)

theorem witnessNear_le (target : View) (D : Multiset View) : witnessNear target D ≤ forsTrees := by
  unfold witnessNear
  calc ∑ κ, (if NearSub target κ D ∧ SibCovered target κ D then (1 : ℝ≥0∞) else 0) ≤ ∑ _κ : FTree, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun κ _ => by split_ifs <;> simp
    _ = forsTrees := by simp

theorem witnessNear_props : WitnessProps witnessNear := by
  intro v
  refine ⟨fun small large hle => ?_, fun D => ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (witnessNear_le v D)⟩
  unfold witnessNear
  refine Finset.sum_le_sum fun κ _ => ?_
  by_cases h : NearSub v κ small ∧ SibCovered v κ small
  · rw [ite_eq_left h, ite_eq_left ⟨nearSub_mono hle h.1, treeCovered_mono hle h.2⟩]
  · rw [ite_eq_right h]; exact zero_le

theorem treeCovered_of_treeCov {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (view : FullDigestView)
    (κ : FTree) (hcov : TreeCov (HiddenBridge.revealedSet R) view κ) : TreeCovered (localIdx view.1, view.2) κ d := by
  unfold TreeCov at hcov
  simp only [HiddenBridge.revealedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hcov
  exact hD _ _ _ hcov

theorem nearWitness_pos {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (digest : MessageDigest)
    (κ : FTree) (hsib : sib (digestLeaves digest κ) ∈ HiddenBridge.revealedSet R (digestIndex digest) κ)
    (hnear : ∀ κ', κ' ≠ κ → TreeCov (HiddenBridge.revealedSet R) (fullDigestView digest) κ') :
    1 ≤ witnessNear (Lifetime.localDigestView digest) d := by
  have hsub : NearSub (Lifetime.localDigestView digest) κ d :=
    fun κ' hκ => treeCovered_of_treeCov hD (fullDigestView digest) κ' (hnear κ' hκ)
  have hs : SibCovered (Lifetime.localDigestView digest) κ d :=
    treeCovered_of_treeCov hD (digestIndex digest, fun κ' => sib (digestLeaves digest κ')) κ hsib
  unfold witnessNear
  refine le_trans ?_ (Finset.single_le_sum (f := fun κ => if NearSub (Lifetime.localDigestView digest) κ d ∧
    SibCovered (Lifetime.localDigestView digest) κ d then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le)
    (Finset.mem_univ κ))
  rw [ite_eq_left ⟨hsub, hs⟩]

end leanSphincs.Security.ForsPotential

namespace leanSphincs.Security.H0

variable [Params]

open Concrete ForsPrice leanSphincs.Base.Domination H0Avg ForsPotential


theorem freshAvg_sum' {V β : Type} (U : Finset V) (s : Finset β) (g : β → V → ℝ≥0∞) :
    freshAvg U (fun u => ∑ b ∈ s, g b u) = ∑ b ∈ s, freshAvg U (g b) := by
  unfold freshAvg
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Near covered at the free tree `κ` with the sibling disclosed: tree by tree, the sibling of the leaf is
disclosed at `κ` and the leaf elsewhere. -/
theorem near_iff (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf) (κ : FTree) (d : Multiset View) :
    NearSub (l, τ) κ d ∧ SibCovered (l, τ) κ d ↔
      ∀ κ', if κ' = κ then CoverF (sib (τ κ')) ((marksAt l d).map fun m => m κ')
        else CoverF (τ κ') ((marksAt l d).map fun m => m κ') := by
  unfold NearSub SibCovered TreeCovered CoverF
  simp only [mem_marks_map]
  refine ⟨fun ⟨h, hs⟩ κ' => ?_, fun h => ⟨fun κ' hκ => ?_, ?_⟩⟩
  · split_ifs with hκ
    · exact hκ ▸ hs
    · exact h κ' hκ
  · simpa only [ite_eq_right hκ] using h κ'
  · simpa only [↓reduceIte] using h κ

theorem priceNear_decomp (d : Multiset View) :
    priceW witnessNear d = ∑ l : Fin (2 ^ subtreeHeight), κE * yN (marksAt l d) := by
  classical
  unfold priceW
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, freshAvg_prod]
  have hw : ∀ (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf), witnessNear (l, τ) d =
      ∑ κ, ∏ κ', (fun κ' (t : FLeaf) => if (if κ' = κ then CoverF (sib t) ((marksAt l d).map fun m => m κ')
        else CoverF t ((marksAt l d).map fun m => m κ')) then (1 : ℝ≥0∞) else 0) κ' (τ κ') := by
    intro l τ
    unfold witnessNear
    refine Finset.sum_congr rfl fun κ _ => ?_
    by_cases h : NearSub (l, τ) κ d ∧ SibCovered (l, τ) κ d
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun κ' _ => ite_eq_left ((near_iff l τ κ d).1 h κ')).symm
    · rw [ite_eq_right h]
      rw [near_iff] at h
      obtain ⟨κ', hκ'⟩ := not_forall.1 h
      exact (Finset.prod_eq_zero (Finset.mem_univ κ') (ite_eq_right hκ')).symm
  simp only [hw]
  have hy : ∀ l : Fin (2 ^ subtreeHeight), (freshAvg Finset.univ fun τ : FTree → FLeaf =>
      ∑ κ, ∏ κ', (fun κ' (t : FLeaf) => if (if κ' = κ then CoverF (sib t) ((marksAt l d).map fun m => m κ')
        else CoverF t ((marksAt l d).map fun m => m κ')) then (1 : ℝ≥0∞) else 0) κ' (τ κ')) =
        yN (marksAt l d) := by
    intro l
    rw [freshAvg_sum']
    calc _ = ∑ _κ : FTree, yM (marksAt l d) := Finset.sum_congr rfl fun κ _ => by
          rw [freshAvg_pi_prod (fun κ' (t : FLeaf) => if (if κ' = κ then CoverF (sib t)
            ((marksAt l d).map fun m => m κ') else CoverF t ((marksAt l d).map fun m => m κ')) then (1 : ℝ≥0∞) else 0)]
          exact Finset.prod_congr rfl fun κ' _ => freshAvg_nearTree κ κ' _
      _ = yN (marksAt l d) := by rw [Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul]; rfl
  simp only [hy]
  unfold freshAvg κE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.card_univ]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end leanSphincs.Security.H0
