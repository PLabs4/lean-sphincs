module

public import Proof.Signing.Costed

@[expose] public section

/-! Toward the random permutation: the two hashes of the scheme over the permutation (`overPi`), the
flag of a slow or failed signature (`slowFlag`), and helpers. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

/-- The two hashes of the scheme over the permutation. -/
noncomputable abbrev overPi : QueryImpl TwoHash (OracleComp RandomPermutationOracles) :=
  twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)

open scoped Classical in
/-- The flag of a failed signature or of one that costs more than `X`. -/
noncomputable def slowFlag (X : ℕ) (out : Option Signature × ℕ) : Bool :=
  decide (out.1 = none ∨ X < out.2)

theorem slowFlag_eq_true (X : ℕ) (out : Option Signature × ℕ) :
    slowFlag X out = true ↔ (out.1 = none ∨ X < out.2) := by
  simp [slowFlag]

omit [Params] in
/-- A run with the random oracles of a computation that starts with coins. -/
theorem run'_romImpl_liftM_bind {ι : Type} {hs : OracleSpec.{0, 0} ι} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] {α β : Type} (p : ProbComp α)
    (F : α → OracleComp (unifSpec + hs) β) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (liftM p >>= F)).run' c =
      p >>= fun a ↦ (simulateQ hs.romImpl (F a)).run' c := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, simulateQ_romImpl_liftM_run,
    bind_map_left, map_bind]

end leanSphincs.Signing
