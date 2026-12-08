module

public import Proof.Rom.Game

@[expose] public section

/-!
# Security within a budget

The probability that an adversary wins in a run of at most `q` hash queries, the honest parties'
included (`budgetedAdvantage`), and the bound `q / 2^bits` on it for every adversary
(`HasBudgetedSecurityBits`). No bound on the adversary's runs is assumed: a run of more than `q`
hash queries does not count as a win. For an adversary whose runs make at most `q` hash queries it
is the bound of `HasClassicalSecurityBits`.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs

namespace Game

variable [Params]

/-- The probability that the adversary wins in a run of at most `q` hash queries. -/
noncomputable def budgetedAdvantage (adversary : Adversary) (q : Nat) : ℝ≥0∞ :=
  Pr{let result ← experiment adversary}[result.1 = true ∧ result.2 ≤ q]

/-- `bits` bits within every budget: an adversary wins in a run of at most `q ≥ 1` hash queries with
probability at most `q / 2^bits`. -/
def HasBudgetedSecurityBits (bits : Nat) : Prop :=
  ∀ q, 1 ≤ q → ∀ adversary, budgetedAdvantage adversary q ≤ q / ((2 ^ bits : Nat) : ℝ≥0∞)

/-- An adversary whose runs make at most `q` hash queries wins within the budget `q`. -/
theorem forgeAdvantage_eq_budgeted (adversary : Adversary) (q : Nat)
    (hbound : HasHashQueryBound adversary q) :
    forgeAdvantage adversary = budgetedAdvantage adversary q :=
  prEvent_congr_of_support _ _ _ fun result hresult ↦
    ⟨fun h ↦ ⟨h, hbound result hresult⟩, And.left⟩

/-- Security within every budget is security against the adversaries with bounded runs. -/
theorem HasBudgetedSecurityBits.classical {bits : Nat} (h : HasBudgetedSecurityBits bits) :
    HasClassicalSecurityBits bits := fun q hq adversary hbound ↦ by
  rw [forgeAdvantage_eq_budgeted adversary q hbound]
  exact h q hq adversary

end Game

/-- The scheme with parameters `P` has `bits` bits of classical security within every budget. -/
abbrev BudgetedBits (P : Params) (bits : Nat) : Prop := @Game.HasBudgetedSecurityBits P bits

theorem BudgetedBits.securityBits {P : Params} {bits : Nat} (h : BudgetedBits P bits) :
    SecurityBits P bits :=
  @Game.HasBudgetedSecurityBits.classical P bits h

end leanSphincs

end
