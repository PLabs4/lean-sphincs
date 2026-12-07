module

public import leanSphincs.Scheme.OverPermutation

public import leanSphincs.Proof.Transfer.AdvBudget
@[expose] public section

/-!
# The random-oracle theorems in the form of the transfer

The transfer (`Common.SufCma.rpm_bound`) takes a random-oracle bound on the generic experiment of a
two-hash scheme (`Common.SufCma.romExperiment`): two independent random oracles, Keccak-256's and
SHAKE256's, an adversary that may query both, and the count of every hash call of the run, of either
hash. The library's game (`Game.experiment`, `Model/Game.lean`) is that experiment for `scheme`
(`experiment_eq`, an equality of computations): the same two random oracles from empty caches, the
same count, the same game. So the library's `bits` bits of classical security (`SecurityBits`) are the
transfer's hypothesis (`romBound_of_bits`).
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace leanSphincs.Rpm

variable [Params]

/-- The library's counted oracles are the transfer's. -/
theorem countedOracle_eq : Game.countedOracle = countedImpl HashOutput ShakeOutput := by
  unfold Game.countedOracle countedImpl
  congr 1
  funext t
  rcases t with _ | _ <;> rfl

/-- The verifier's Keccak-256 computation, as Keccak-256 queries of the two hashes, is the
computation lifted. -/
theorem simulateQ_keccakOnly_eq {β : Type} (X : OracleComp HashSpec β) :
    simulateQ keccakOnly X = (liftM X : OracleComp TwoHash β) := by
  have h := QueryImpl.simulateQ_liftComp_left_eq_of_apply (QueryImpl.id' TwoHash) keccakOnly
    (fun t ↦ by simp [keccakOnly]) X
  rw [simulateQ_id'] at h
  exact h.symm

/-- The verifier's Keccak-256 computation lifted to the two hashes, then to coins and the two
hashes, is the computation lifted at once. -/
theorem liftM_keccakOnly {β : Type} (X : OracleComp HashSpec β) :
    (liftM (simulateQ keccakOnly X) : OracleComp (World HashOutput ShakeOutput) β) =
      (liftM X : OracleComp HashWorld β) := by
  rw [simulateQ_keccakOnly_eq]
  rw [OracleComp.liftM_eq_liftComp_liftM (superSpec := HashesSpec) X]
  rfl

/-- **The library's game is the generic game of `scheme`.** -/
theorem gameCore_eq
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) Forgery) :
    Game.gameCore ⟨main⟩ = romGame scheme main := by
  simp only [Game.gameCore, romGame, scheme, liftM_keccakOnly]
  rfl

/-- **The library's experiment is the generic experiment of `scheme`.** -/
theorem experiment_eq
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) Forgery) :
    Game.experiment ⟨main⟩ = romExperiment scheme main := by
  unfold Game.experiment romExperiment
  rw [countedOracle_eq, gameCore_eq]

/-- **The library's random-oracle theorem in the transfer's form.** If the library's scheme has
`bits` bits of classical security in its own game (`Game.HasClassicalSecurityBits`: two random
oracles, every hash call counted), then in the generic game every adversary whose experiment makes
at most `q ≥ 1` hash calls on every outcome (of either hash, the honest parties' included) wins with
probability at most `q / 2^bits`. -/
theorem romBound_of_bits {bits : ℕ} (h : Game.HasClassicalSecurityBits bits) (q : ℕ)
    (hq : 1 ≤ q)
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) Forgery)
    (hsupp : ∀ r ∈ support (romExperiment scheme main), r.2 ≤ q) :
    Pr{let r ← romExperiment scheme main}[r.1 = true] ≤ q / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
  have hbound : Game.HasHashQueryBound ⟨main⟩ q := by
    intro r hr
    rw [experiment_eq] at hr
    exact hsupp r hr
  have := h q hq ⟨main⟩ hbound
  rw [Game.forgeAdvantage, experiment_eq] at this
  exact this

end leanSphincs.Rpm
