module

public import Proof.Rpm.Bridge
public import Proof.Rpm.Cost
public import Proof.Transfer.StatementGame

@[expose] public section

/-! From the random-oracle model to the random-permutation model. `rpm_of_bits`: `bits` bits in the library's
game give `Q / 2^bits + Q² / 2^509` at `Q ≥ 1` calls of `π` and `π⁻¹` in all. `stronglyUnforgeable_of_bits`:
`(q + C + 1) · 2^-bits` at the adversary's own count `q`, `C = keygenCost + N · signCost + verifierCost`.
The adversary makes at most `N = signatureLimit` signing requests on every path: the game without counts
(`plainForgeryGame`) is then the game of `scheme` over `π`, whose winning condition has the limit
(`plainForgeryGame_rpmScheme`). -/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-- The random-oracle bound in the random-permutation model, at the game's total of permutation calls. -/
theorem rpm_of_bits {bits : ℕ}
    (h : Game.HasClassicalSecurityBits bits) (Q : ℕ) (hQ1 : 1 ≤ Q)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningSpec) (Message × Signature))
    (hn : ∀ pk, QueryCostAtMost (adversary pk) signingRequestCost signatureLimit)
    (hQ : QueryCostAtMost (plainForgeryGame rpmScheme adversary) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (plainForgeryGame rpmScheme adversary)}[b = true] ≤
      (Q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  rw [plainForgeryGame_rpmScheme adversary hn] at hQ ⊢
  have key := rpm_bound keccakReading shakeXofReading scheme
    (fun q ↦ ((max q 1 : ℕ) : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞))
    (fun q main hsupp ↦ romBound_of_bits h (max q 1) (le_max_right _ _) main
      (fun r hr ↦ (hsupp r hr).trans (le_max_left _ _)))
    (fun pk ↦ signedMessage <$> adversary pk) Q hQ
  rw [max_eq_left hQ1] at key
  exact key

open _root_.leanSphincs.Rpm.Cost in
/-- The same at the adversary's own count: `StronglyUnforgeableOnPaths` with the constant `C + 1`, `C` the
honest parties' worst-case permutation calls with `N` signatures. -/
theorem stronglyUnforgeable_of_bits {bits k : ℕ}
    (h : Game.HasClassicalSecurityBits bits)
    (hbits : bits ≤ k) (hk : 2 * k + 2 + bits ≤ 509)
    (hsmall : keygenCost + signatureLimit * signCost + verifierCost ≤ 2 ^ k) :
    StronglyUnforgeableOnPaths rpmScheme signatureLimit
      (keygenCost + signatureLimit * signCost + verifierCost + 1) bits := by
  intro q main hq hn
  have hK1 : 1 ≤ keygenCost := by
    simp only [keygenCost, shakeCost, leanSphincs.Cost.shakeCallCost, leanSphincs.Cost.callCost]
    omega
  rcases le_or_gt q (2 ^ k) with hcap | hcap
  · have hQ : QueryCostAtMost (plainForgeryGame rpmScheme main) permutationCallCost
        (keygenCost + (q + signCost * signatureLimit) + verifierCost) :=
      plainForgeryGame_cost rpmScheme main rpm_keygen_cost
        (fun sk r ↦ rpm_sign_cost sk r) (fun pk m signature ↦ rpm_verify_cost pk m signature) hq hn
    have hQeq : keygenCost + (q + signCost * signatureLimit) + verifierCost =
        q + (keygenCost + signatureLimit * signCost + verifierCost) := by ring
    rw [hQeq] at hQ
    have hQle : q + (keygenCost + signatureLimit * signCost + verifierCost) ≤ 2 ^ (k + 1) := by
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have key := rpm_of_bits h _ (by omega) main hn hQ
    refine key.trans ?_
    have := add_sq_le_succ (q := q) (slack := keygenCost + signatureLimit * signCost + verifierCost)
      hQle hk
    push_cast at this ⊢
    exact this
  · have := le_succ_mul_inv_two_pow_of_pow_lt
      (p := Pr{let b ← runWithRandomPermutation (plainForgeryGame rpmScheme main)}[b = true])
      (prEvent_le_one _) hbits
      (Q := q + (keygenCost + signatureLimit * signCost + verifierCost)) (by omega)
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

theorem stronglyUnforgeable_mono_slack {Seed PK SK M Sig : Type} [DecidableEq M] [DecidableEq Sig]
    {S : SignatureScheme Seed PK SK M Sig} {maxSignings slack slack' bits : ℕ}
    (h : StronglyUnforgeableOnPaths S maxSignings slack bits) (hle : slack ≤ slack') :
    StronglyUnforgeableOnPaths S maxSignings slack' bits := by
  intro q main hq hn
  refine (h q main hq hn).trans ?_
  gcongr

end leanSphincs.Rpm
