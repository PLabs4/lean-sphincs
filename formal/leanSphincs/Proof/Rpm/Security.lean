module

public import leanSphincs.Proof.Rpm.Bridge
public import leanSphincs.Proof.Rpm.Cost

@[expose] public section

/-!
# From the random-oracle model to the random-permutation model

`rpm_of_bits`: if the scheme has `bits` bits of classical security in the library's game (two
random oracles, Keccak-256 and SHAKE256; `Game.HasClassicalSecurityBits`, which `hardwareWallet` and `bots`
state at 143 bits), then in the statement's game over the random permutation (`Common.SufCma.forgeryGame`
of `rpmScheme`, SHAKE256's output 126 bytes: the adversary queries `π` and `π⁻¹`, every hash is a sponge over `π`), an adversary
whose game makes at most `Q ≥ 1` calls of `π` and `π⁻¹` on every path, the honest parties'
included, wins with probability at most `Q / 2^bits + Q² / 2^509`. The route: the library's
theorem in the transfer's form (`romBound_of_bits`, `Rpm/Bridge.lean`), then the transfer
(`Common.SufCma.rpm_bound`, the indifferentiability of the sponge: the term `Q² / 2^509`).

`stronglyUnforgeable_of_bits`: the same at the adversary's own count
(`Common.SufCma.StronglyUnforgeable`): the game's total is at most the adversary's own calls `q`
plus the honest parties' worst case `C = keygenCost + N · signCost + verifierCost` (`Rpm/Cost.lean`,
`Common.SufCma.forgeryGame_cost`), so the bound is `(q + C) / 2^bits + (q + C)² / 2^509`, and the
second term is less than one unit `2^-bits` while `q ≤ 2^k`, `C ≤ 2^k` and `2k + 2 + bits ≤ 509`
(past `q = 2^k` the bound exceeds 1): `(q + C + 1) · 2^-bits`. The honest parties' work is in the
constant because the library's theorem counts it (`Game.experiment` counts every hash call of
the game, of either hash): unlike leanVM's leanSPHINCS, whose random-oracle theorem is at the adversary's own count.
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace leanSphincs.Rpm

variable [Params]

/-- **The random-oracle bound in the random-permutation model**, at the game's total of
permutation calls. -/
theorem rpm_of_bits (hshake : shakeOutputBits = 8 * 126) {bits : ℕ}
    (h : Game.HasClassicalSecurityBits bits) (Q : ℕ) (hQ1 : 1 ≤ Q)
    (adversary : PublicKey → OracleComp (RandomPermutationOracles + SigningSpec) Forgery)
    (hQ : QueryCostAtMost (forgeryGame (rpmScheme hshake) adversary) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGame (rpmScheme hshake) adversary)}[b = true] ≤
      (Q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  have key := rpm_bound keccakReading (shakeReading hshake) scheme
    (fun q ↦ ((max q 1 : ℕ) : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞))
    (fun q main hsupp ↦ romBound_of_bits h (max q 1) (le_max_right _ _) main
      (fun r hr ↦ (hsupp r hr).trans (le_max_left _ _))) adversary Q hQ
  rw [max_eq_left hQ1] at key
  exact key

open _root_.leanSphincs.Rpm.Cost in
/-- **The random-oracle bound in the random-permutation model, at the adversary's own count**:
`StronglyUnforgeable` with the constant `C + 1`, `C` the honest parties' worst-case permutation
calls with `N` signatures. -/
theorem stronglyUnforgeable_of_bits (hshake : shakeOutputBits = 8 * 126) {bits k : ℕ}
    (h : Game.HasClassicalSecurityBits bits)
    (hbits : bits ≤ k) (hk : 2 * k + 2 + bits ≤ 509)
    (hsmall : keygenCost + signatureLimit * signCost + verifierCost ≤ 2 ^ k) :
    StronglyUnforgeable (rpmScheme hshake) signatureLimit
      (keygenCost + signatureLimit * signCost + verifierCost + 1) bits := by
  intro q main hq hn
  have hK1 : 1 ≤ keygenCost := by
    simp only [keygenCost, deriveCost, leanSphincs.Cost.callCost]
    omega
  rcases le_or_gt q (2 ^ k) with hcap | hcap
  · have hQ : QueryCostAtMost (forgeryGame (rpmScheme hshake) main) permutationCallCost
        (keygenCost + (q + signCost * signatureLimit) + verifierCost) :=
      forgeryGame_cost (rpmScheme hshake) main (rpm_keygen_cost hshake)
        (fun sk r ↦ rpm_sign_cost hshake sk r) (fun pk f ↦ rpm_verify_cost hshake pk f) hq hn
    have hQeq : keygenCost + (q + signCost * signatureLimit) + verifierCost =
        q + (keygenCost + signatureLimit * signCost + verifierCost) := by ring
    rw [hQeq] at hQ
    have hQle : q + (keygenCost + signatureLimit * signCost + verifierCost) ≤ 2 ^ (k + 1) := by
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have key := rpm_of_bits hshake h _ (by omega) main hQ
    refine key.trans ?_
    have := add_sq_le_succ (q := q) (slack := keygenCost + signatureLimit * signCost + verifierCost)
      hQle hk
    push_cast at this ⊢
    exact this
  · have := le_succ_mul_inv_two_pow_of_pow_lt
      (p := Pr{let b ← runWithRandomPermutation (forgeryGame (rpmScheme hshake) main)}[b = true])
      (prEvent_le_one _) hbits
      (Q := q + (keygenCost + signatureLimit * signCost + verifierCost)) (by omega)
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

/-- A larger constant is a weaker bound (leanVM's `stronglyUnforgeable_mono_slack`). -/
theorem stronglyUnforgeable_mono_slack {Seed PK SK Req Resp F : Type}
    {S : Scheme Seed PK SK Req Resp F} {maxSignings slack slack' bits : ℕ}
    (h : StronglyUnforgeable S maxSignings slack bits) (hle : slack ≤ slack') :
    StronglyUnforgeable S maxSignings slack' bits := by
  intro q main hq hn
  refine (h q main hq hn).trans ?_
  gcongr

end leanSphincs.Rpm
