module

public import Proof.ShortSearches.Signer
public import Proof.Rom.Budgeted

@[expose] public section

/-!
# The random-oracle bound at the adversary's own count, with short searches

An adversary of `q` hash queries of its own and at most `N = signatureLimit` signing requests wins
with probability at most `(q + keygenCost + N * shortSignCost ℓ Te + verifierCost + 1) / 2^bits`
(`romBoundAdv_of_budgeted`). A run in which every search of the signer stays short makes at most
`q + keygenCost + N * shortSignCost ℓ Te + verifierCost` hash queries, and security within that
budget (`Proof/Rom/Budgeted.lean`) bounds the wins of these runs. Every other run leaves a full short
cell (`Proof/ShortSearches/Signer.lean`); the potential of the cells
(`Proof/Correctness/Cells.lean`) bounds the probability of that by the hash queries of the game in
the worst case times `2^-(bits + k + 1)`, which is at most `2^-bits`.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.ShortSearches

open Model Transfer Rpm Rpm.Cost Signing Correctness

variable [Params]

/-- The budget term and the term of the full short cells, at most `2^(k + 1)` hash queries. -/
theorem budget_add_tail_le {q C Qw bits k : ℕ} (hQw : Qw ≤ 2 ^ (k + 1)) :
    ((q + C : ℕ) : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) +
        (Qw : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1) ≤
      ((q : ℝ≥0∞) + (C + 1 : ℕ)) / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
  have h1 : (Qw : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1) ≤ 1 / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
    have hQ : (Qw : ℝ≥0∞) ≤ 2 ^ (k + 1) := by exact_mod_cast hQw
    calc (Qw : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1)
        ≤ 2 ^ (k + 1) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1) := mul_le_mul' hQ le_rfl
      _ = 2 ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹ ^ (k + 1) * (2 : ℝ≥0∞)⁻¹ ^ bits) := by
          rw [← pow_add]
          congr 2
          omega
      _ = (2 : ℝ≥0∞)⁻¹ ^ bits := by
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow,
            one_mul]
      _ = 1 / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
          rw [one_div, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  refine (add_le_add le_rfl h1).trans (le_of_eq ?_)
  rw [ENNReal.div_add_div_same]
  push_cast
  ring_nf

/-- From security within every budget: the bound at the adversary's own count, with the hash queries
of a signer whose searches stay short. -/
theorem romBoundAdv_of_budgeted {bits k ℓ Te : ℕ} (hbud : Game.HasBudgetedSecurityBits bits)
    (hℓ : ℓ ≤ digestBits) (hTe0 : 0 < Te) (hTe : Te ≤ 2 ^ 32) (hbits : bits ≤ k)
    (hsmall : keygenCost + signatureLimit * signCost + verifierCost ≤ 2 ^ k)
    (hland : landFail ^ 2 ^ ℓ ≤ (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1))
    (henc : encodeFail ^ Te ≤ (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1)) :
    RomBoundAdv shakePrefix scheme bits
      (keygenCost + signatureLimit * shortSignCost ℓ Te + verifierCost + 1) signatureLimit := by
  intro q main hq hn
  rcases le_or_gt q (2 ^ bits) with hcap | hcap
  · -- a run within the short budget, or a full short cell
    have hshort : CountOrBad (HasShortCell ℓ Te)
        (keygenCost + (q + shortSignCost ℓ Te * signatureLimit) + verifierCost)
        (romGame shakePrefix scheme main) :=
      countOrBad_romGame HasShortCell.mono shakePrefix scheme main
        (fun seed ↦ Capped.of_cost (CostAtMost.keygenFromSeed seed))
        (fun sk r ↦ capped_sign hℓ hTe0 sk r)
        (fun pk f ↦ CountOrBad.of_twoHash shakePrefix ShakeRead.bytes
          (simulateQ_keccakOnly_cost (CostAtMost.verify pk f.message f.signature))) hq hn
    -- every run within the worst-case budget
    have hworst : CountOrBad (fun _ : Cache ↦ False)
        (keygenCost + (q + signCost * signatureLimit) + verifierCost)
        (romGame shakePrefix scheme main) :=
      countOrBad_romGame (fun _ _ _ h ↦ h) shakePrefix scheme main
        (fun seed ↦ CountOrBad.of_twoHash shakePrefix ShakeRead.bytes
          (CostAtMost.keygenFromSeed seed))
        (fun sk r ↦ CountOrBad.of_twoHash shakePrefix ShakeRead.bytes (CostAtMost.sign sk r))
        (fun pk f ↦ CountOrBad.of_twoHash shakePrefix ShakeRead.bytes
          (simulateQ_keccakOnly_cost (CostAtMost.verify pk f.message f.signature))) hq hn
    have hK1 : 1 ≤ keygenCost := by
      simp only [keygenCost, shakeCost, leanSphincs.Cost.shakeCallCost, leanSphincs.Cost.callCost]
      omega
    have hsplit := prEvent_win_le_budget_add_bad shakePrefix scheme main hshort
    -- the wins within the short budget
    have hwin : Pr{let r ← romExperiment shakePrefix scheme main}[r.1 = true ∧
        r.2 ≤ keygenCost + (q + shortSignCost ℓ Te * signatureLimit) + verifierCost] ≤
        ((keygenCost + (q + shortSignCost ℓ Te * signatureLimit) + verifierCost : ℕ) : ℝ≥0∞) /
          ((2 ^ bits : ℕ) : ℝ≥0∞) := by
      have h := hbud (keygenCost + (q + shortSignCost ℓ Te * signatureLimit) + verifierCost)
        (by omega) ⟨main⟩
      rw [Game.budgetedAdvantage, experiment_eq] at h
      exact h
    -- the full short cells
    have hbase : ∀ c : Cell, 0 < shortSize ℓ Te c →
        cellGain c none ^ shortSize ℓ Te c ≤ (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1) := by
      intro c hc
      rcases c with ⟨P, root, m, hi⟩ | ⟨P, lay, tree, leaf, msg⟩
      · rw [shortSize_digest P root m (digest_lt_of_lt_shortSize hc).1]
        exact hland
      · rw [shortSize_encoding P lay tree leaf (encoding_lt_of_lt_shortSize hc).1]
        exact henc
    have hfull : Pr{let o ← crun (romGame shakePrefix scheme main) (∅ : Cache)}[
        HasShortCell ℓ Te o.2] ≤
        ((keygenCost + (q + signCost * signatureLimit) + verifierCost : ℕ) : ℝ≥0∞) *
          (2 : ℝ≥0∞)⁻¹ ^ (bits + k + 1) :=
      prEvent_full_le (R₂ := ShakeOutput) (shortPoint ℓ) (shortSize ℓ Te) cellGain _
        (fun c c' j j' hj hj' h ↦ shortPoint_inj hℓ hTe c c' j j' hj hj' h) cellGain_mean hbase
        (romGame shakePrefix scheme main) _ fun o ho ↦ hworst.count_le ∅ ho
    have hQw : keygenCost + (q + signCost * signatureLimit) + verifierCost ≤ 2 ^ (k + 1) := by
      have h1 : signCost * signatureLimit = signatureLimit * signCost := Nat.mul_comm _ _
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      have h3 : 2 ^ bits ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hbits
      omega
    have hQ' : keygenCost + (q + shortSignCost ℓ Te * signatureLimit) + verifierCost =
        q + (keygenCost + signatureLimit * shortSignCost ℓ Te + verifierCost) := by ring
    rw [hQ'] at hwin hsplit
    refine (hsplit.trans (add_le_add hwin hfull)).trans ?_
    exact budget_add_tail_le hQw
  · -- more than `2^bits` hash queries: the bound is at least one
    have h2 : ((2 ^ bits : ℕ) : ℝ≥0∞) ≤ (q : ℝ≥0∞) +
        (keygenCost + signatureLimit * shortSignCost ℓ Te + verifierCost + 1 : ℕ) := by
      have : ((2 ^ bits : ℕ) : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hcap.le
      exact this.trans le_self_add
    calc Pr{let r ← romExperiment shakePrefix scheme main}[r.1 = true] ≤ 1 := prEvent_le_one _
      _ = ((2 ^ bits : ℕ) : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) :=
        (ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)).symm
      _ ≤ _ := ENNReal.div_le_div_right h2 _

end leanSphincs.ShortSearches

end
