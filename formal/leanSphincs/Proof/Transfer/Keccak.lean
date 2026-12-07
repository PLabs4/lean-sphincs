module

public import leanSphincs.Proof.Transfer.Transfer
public import leanSphincs.Proof.Transfer.Defs

-- Common/Keccak.lean
section

@[expose] public section

/-!
# Keccak-256 and SHAKE256 in the random-permutation model

The abstract results instantiated at the sponge of the two functions (`Common.Sponge`): states of
200 bytes, a capacity of 64 bytes (`|C| = 2^512`), the padding of the tagged inputs (`dualPadding`)
and the all-zero initial state. A distinguisher making at most `q` calls to Keccak-f[1600] in all
(its own forward and inverse calls, and the sponge's, one per 136-byte block of every padded message
it hashes with either function) tells the two functions over a random permutation from a random
oracle on the tagged inputs with the simulator with advantage at most `q² / 2^509`, and the same
bound moves ROM games to the RPM (`dual_transfer`).

Changed from leanVM's `formal/common/Common/Keccak.lean`: the instance is `dualPadding` on
`HashInput` with the 126-byte output, instead of Keccak-256's padding with the 32-byte digest; the
bound, which depends only on the sizes of the state and of the capacity, is the same. leanVM's
two-oracle part (direct permutation calls in a duplex, `keccak256_transfer2`) is left out.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

/-- There are 256 bytes. -/
theorem card_uInt8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

/-- There are `256 ^ n` byte vectors of length `n`. -/
theorem card_vector_uInt8 (n : ℕ) : Fintype.card (Vector UInt8 n) = 256 ^ n := by
  rw [instFintypeVector, Fintype.ofEquiv_card, Fintype.card_fun, card_uInt8, Fintype.card_fin]

/-- The Keccak capacity has `2^512` values. -/
theorem card_kCap : Fintype.card KCap = 2 ^ 512 := by
  rw [card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

/-- The Keccak state has `2^1600` values. -/
theorem card_kState : Fintype.card KState = 2 ^ 1600 := by
  simp only [KState, SpState, Fintype.card_prod, WideBytes, KRest, KCap, card_vector_uInt8]
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add]

/-- **The Keccak-256 bound**: `q² / 2^1600 + (q (2q + 1) + q (q + 1)) / 2^512 ≤ q² / 2^509`. -/
theorem keccak_indiffBound_le (q : ℕ) :
    indiffBound (Fintype.card KState) (Fintype.card KCap) q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  rw [indiffBound, card_kState, card_kCap]
  have hq : q ≤ q ^ 2 := by nlinarith
  have hN : ((2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ 509 * 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℝ≥0∞) = 2 ^ 3 by norm_num, ← pow_add]
  have hNS : ((2 ^ 512 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 1600 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hN0 : ((2 ^ 512 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  calc (q : ℝ≥0∞) * (q / ((2 ^ 1600 : ℕ) : ℝ≥0∞)) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞)
      ≤ ((q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        rw [mul_div_assoc', ← Nat.cast_mul, ← pow_two]
        exact ENNReal.div_le_div_left hNS _
    _ = ((q ^ 2 + (q * (2 * q + 1) + q * (q + 1)) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add (q ^ 2), ENNReal.add_div]
    _ ≤ ((8 * q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        nlinarith
    _ = (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
        rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ 509 : ℝ≥0∞),
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-- **The ROM-to-RPM transfer for Keccak-256 and SHAKE256**: for an RPM game with honest parts
hashing through `H` (the two functions on tagged inputs, read to 126 bytes) and an adversary with
`H`, `π` and `π⁻¹`, of cost `q` in all, every event has probabilities in the RPM and in the ROM
against `advS dualPadding KState.zero A` within `q² / 2^509`. -/
theorem dual_transfer {β γ δ : Type}
    (pre : OracleComp (unifSpec + roSpec HashInput WideBytes) β)
    (A : β → OracleComp (dSpec HashInput WideBytes KState) γ)
    (post : β → γ → OracleComp (unifSpec + roSpec HashInput WideBytes) δ) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame pre A post) (queryCost (Dg := WideBytes) dualPadding) q)
    (p : δ → Prop) :
    Pr{let a ← realGame dualPadding KState.zero (rpmGame pre A post)}[p a] ≤
        Pr{let a ← romRun (pre >>= fun x ↦ advS dualPadding KState.zero (A x) >>= fun a ↦
          post x a)}[p a] + (q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      Pr{let a ← romRun (pre >>= fun x ↦ advS dualPadding KState.zero (A x) >>= fun a ↦
          post x a)}[p a] ≤
        Pr{let a ← realGame dualPadding KState.zero (rpmGame pre A post)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  obtain ⟨h1, h2⟩ := transfer dualPadding KState.zero pre A post q hq p
  exact ⟨h1.trans (by gcongr; exact keccak_indiffBound_le q),
    h2.trans (by gcongr; exact keccak_indiffBound_le q)⟩

end Common
end

end
