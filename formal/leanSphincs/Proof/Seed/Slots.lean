module

public import Mathlib.Algebra.BigOperators.Fin
public import leanSphincs.Scheme.Definitions

@[expose] public section

/-!
The parts of a SHAKE256 answer. An answer has the bytes of the longest read, `shakeSlots` hash
values (`max(v, 2^a)`): it is the same thing as its parts (`slotEquiv`), part `i` being the secret
`secretOf i`, its bytes `n i .. n i + n - 1`. A uniform answer is therefore `shakeSlots` independent
uniform secrets. A derivation reads the first parts: the `v` chain starts of a WOTS+C key, the `2^a`
secrets of a FORS tree, one surrogate per level of the top layer.
-/

namespace leanSphincs

variable [Params]

/-- The hash values of a SHAKE256 answer: those of the longest read, `max(v, 2^a)` (512 for the
key). -/
def shakeSlots : Nat := max numChains (2 ^ forsHeight)

theorem shakeOutputBits_eq_slots : shakeOutputBits = digestBits * shakeSlots := by
  rw [shakeOutputBits, shakeBytes, digestBits, shakeSlots, Nat.mul_assoc]

theorem two_pow_shakeOutputBits : 2 ^ shakeOutputBits = (2 ^ digestBits) ^ shakeSlots := by
  rw [shakeOutputBits_eq_slots, ← pow_mul]

/-- A chain is a part of an answer. -/
theorem chain_lt_shakeSlots (chain : ChainIndex) : chain.val < shakeSlots :=
  lt_of_lt_of_le chain.isLt (le_max_left _ _)

/-- A FORS leaf is a part of an answer. -/
theorem leaf_lt_shakeSlots (leaf : FLeaf) : leaf.val < shakeSlots :=
  lt_of_lt_of_le leaf.isLt (le_max_right _ _)

/-- The part of the answer of the surrogates' derivation that the surrogate of a level of the top
layer is: `level - k` at a level above the kept part (`k = keptHeight topLayer`), the parts that the
signer reads; the levels below `k`, which have no surrogate, take the parts after them. -/
def surrogateSlot (level : Nat) : Nat :=
  (level + (maxLayerHeight - keptHeight topLayer)) % maxLayerHeight

theorem keptHeight_top_eq :
    keptHeight topLayer = subtreeHeight - lowerHeight * (numLayers - 1) :=
  ite_eq_left rfl

theorem keptHeight_top_le : keptHeight topLayer ≤ maxLayerHeight := by
  have h1 := Params.subtreeHeight_le
  rw [keptHeight_top_eq, maxLayerHeight]
  omega

/-- The levels of the top layer above its kept part: `h - b` of them. -/
theorem maxLayerHeight_sub_keptHeight :
    maxLayerHeight - keptHeight topLayer = totalHeight - subtreeHeight := by
  have h1 := Params.subtreeHeight_le
  have h2 := Params.below_le
  rw [keptHeight_top_eq, maxLayerHeight]
  omega

theorem surrogateSlot_of_le {level : Nat} (hlow : keptHeight topLayer ≤ level)
    (hhigh : level < maxLayerHeight) : surrogateSlot level = level - keptHeight topLayer := by
  have hk := keptHeight_top_le
  unfold surrogateSlot
  rw [show level + (maxLayerHeight - keptHeight topLayer) =
    level - keptHeight topLayer + maxLayerHeight by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem surrogateSlot_lt (level : Fin maxLayerHeight) : surrogateSlot level.val < maxLayerHeight :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt level.isLt)

theorem surrogateSlot_injective {level level' : Fin maxLayerHeight}
    (h : surrogateSlot level.val = surrogateSlot level'.val) : level = level' := by
  have h' : level.val % maxLayerHeight = level'.val % maxLayerHeight :=
    Nat.ModEq.add_right_cancel' (maxLayerHeight - keptHeight topLayer) h
  rw [Nat.mod_eq_of_lt level.isLt, Nat.mod_eq_of_lt level'.isLt] at h'
  exact Fin.ext h'

/-- A surrogate is a part of an answer: the top layer has at most 32 levels. -/
theorem surrogateSlot_lt_shakeSlots (level : Fin maxLayerHeight) :
    surrogateSlot level.val < shakeSlots := by
  have h := Params.topHeight_le
  have hv := numChains_eq
  have hle : maxLayerHeight ≤ shakeSlots := by
    refine le_trans ?_ (le_max_left _ _)
    unfold maxLayerHeight
    omega
  exact lt_of_lt_of_le (surrogateSlot_lt level) hle

/-- A bit vector is a number below `2^w`. -/
def bitVecEquivFin (w : Nat) : BitVec w ≃ Fin (2 ^ w) :=
  ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

/-- A SHAKE256 answer is its parts: part `j` is its bytes `n j .. n j + n - 1`. -/
def slotEquiv : ShakeOutput ≃ (Fin shakeSlots → Digest) :=
  (bitVecEquivFin shakeOutputBits).trans ((finCongr two_pow_shakeOutputBits).trans
    (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (bitVecEquivFin digestBits).symm)))

theorem slotEquiv_toNat (output : ShakeOutput) (j : Fin shakeSlots) :
    (slotEquiv output j).toNat = output.toNat / 2 ^ (digestBits * j.val) % 2 ^ digestBits := by
  simp [slotEquiv, bitVecEquivFin, finFunctionFinEquiv, pow_mul]

/-- The secret `i` of a derivation is part `i` of its answer. -/
theorem secretOf_eq {i : Nat} (hi : i < shakeSlots) (output : ShakeOutput) :
    secretOf i output = slotEquiv output ⟨i, hi⟩ := by
  apply BitVec.eq_of_toNat_eq
  rw [slotEquiv_toNat, secretOf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The SHAKE256 answer with the given parts. -/
def joinSlots (parts : Fin shakeSlots → Digest) : ShakeOutput := slotEquiv.symm parts

@[simp] theorem slotEquiv_joinSlots (parts : Fin shakeSlots → Digest) :
    slotEquiv (joinSlots parts) = parts := slotEquiv.apply_symm_apply parts

@[simp] theorem joinSlots_slotEquiv (output : ShakeOutput) :
    joinSlots (slotEquiv output) = output := slotEquiv.symm_apply_apply output

/-- Every secret is read back from the answer made of the parts. -/
theorem secretOf_joinSlots {i : Nat} (hi : i < shakeSlots) (parts : Fin shakeSlots → Digest) :
    secretOf i (joinSlots parts) = parts ⟨i, hi⟩ := by
  rw [secretOf_eq hi, slotEquiv_joinSlots]

end leanSphincs
