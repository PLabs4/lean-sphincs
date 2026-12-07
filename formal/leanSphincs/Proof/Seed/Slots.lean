module

public import Mathlib.Algebra.BigOperators.Fin
public import leanSphincs.Scheme.Definitions

@[expose] public section

/-!
The parts of a SHAKE256 answer. A derivation reads `s = secretsPerHash` hash values from one call:
the answer is the same thing as its `s` parts (`slotEquiv`), part `i mod s` being the secret
`secretOf i`. A uniform answer is therefore `s` independent uniform secrets.
-/

namespace leanSphincs

variable [Params]

theorem two_pow_shakeOutputBits : 2 ^ shakeOutputBits = (2 ^ digestBits) ^ secretsPerHash := by
  rw [shakeOutputBits, ← pow_mul, Nat.mul_comm]

/-- A bit vector is a number below `2^w`. -/
def bitVecEquivFin (w : Nat) : BitVec w ≃ Fin (2 ^ w) :=
  ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

/-- A SHAKE256 answer is its `s` parts: part `j` is its bytes `n j .. n j + n - 1`. -/
def slotEquiv : ShakeOutput ≃ (Fin secretsPerHash → Digest) :=
  (bitVecEquivFin shakeOutputBits).trans ((finCongr two_pow_shakeOutputBits).trans
    (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (bitVecEquivFin digestBits).symm)))

theorem slotEquiv_toNat (output : ShakeOutput) (j : Fin secretsPerHash) :
    (slotEquiv output j).toNat = output.toNat / 2 ^ (digestBits * j.val) % 2 ^ digestBits := by
  simp [slotEquiv, bitVecEquivFin, finFunctionFinEquiv, pow_mul]

/-- The secret `i` of a derivation is part `i mod s` of its answer. -/
theorem secretOf_eq (i : Nat) (output : ShakeOutput) :
    secretOf i output = slotEquiv output ⟨i % secretsPerHash, Nat.mod_lt _ secretsPerHash_pos⟩ := by
  apply BitVec.eq_of_toNat_eq
  rw [slotEquiv_toNat, secretOf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The SHAKE256 answer with the given parts. -/
def joinSlots (parts : Fin secretsPerHash → Digest) : ShakeOutput := slotEquiv.symm parts

@[simp] theorem slotEquiv_joinSlots (parts : Fin secretsPerHash → Digest) :
    slotEquiv (joinSlots parts) = parts := slotEquiv.apply_symm_apply parts

@[simp] theorem joinSlots_slotEquiv (output : ShakeOutput) :
    joinSlots (slotEquiv output) = output := slotEquiv.symm_apply_apply output

/-- Every secret is read back from the answer made of the parts. -/
@[simp] theorem secretOf_joinSlots (i : Nat) (parts : Fin secretsPerHash → Digest) :
    secretOf i (joinSlots parts) = parts ⟨i % secretsPerHash, Nat.mod_lt _ secretsPerHash_pos⟩ := by
  rw [secretOf_eq, slotEquiv_joinSlots]

end leanSphincs
