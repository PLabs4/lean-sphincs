module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.EvalDist.Monad.UniformTable

/-!
# The random permutation model

Keccak-f[1600] is modelled as a uniformly random permutation `π` of its state (`KeccakState`) that
every party queries, and that the adversary also inverts (`π⁻¹`): the two oracles lazily sampled
(`lazyRandomPermutation`), the oracles of the model and the run of a computation in it
(`RandomPermutationOracles`, `runWithRandomPermutation`), and the cost of a computation in calls of
`π` and `π⁻¹`, bounded on every path (`QueryCostAtMost`, `permutationCallCost`).
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

/-! ## The state of the permutation -/

/-- A Keccak state: `25` lanes of `64` bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

/-! ## The random permutation: `π` and `π⁻¹`, lazily sampled -/

/-- A query to a permutation `π` of `S`: forward `π x` or inverse `π⁻¹ y`. -/
inductive PermutationQuery (S : Type) where
  | forward (x : S)
  | inverse (y : S)
  deriving DecidableEq

/-- The two oracles of a permutation of `S`: a query, answered in `S`. -/
abbrev permutationOracleSpec (S : Type) : OracleSpec (PermutationQuery S) := PermutationQuery S →ₒ S

/-- The state of a lazily sampled permutation: the edges `(x, π x)` fixed so far, newest first. -/
abbrev PermutationEdges (S : Type) := List (S × S)

variable {S : Type} [DecidableEq S]

/-- `π x`, when the edges fix it. -/
def forwardLookup : PermutationEdges S → S → Option S
  | [], _ => none
  | (a, b) :: E, x => if a = x then some b else forwardLookup E x

/-- `π⁻¹ y`, when the edges fix it. -/
def inverseLookup : PermutationEdges S → S → Option S
  | [], _ => none
  | (a, b) :: E, y => if b = y then some a else inverseLookup E y

variable [Fintype S] [SampleableType S]

/-- A uniform draw from the points outside the list `excludedPoints`, or from all of `S` when
`excludedPoints` covers `S` (which the lazy permutation never needs: a full range is a full domain).
-/
noncomputable def uniformAvoiding (excludedPoints : List S) : ProbComp S :=
  if h : ∃ y : S, y ∉ excludedPoints then
    letI : Nonempty {y // y ∉ excludedPoints} := ⟨⟨h.choose, h.choose_spec⟩⟩
    letI : SampleableType {y // y ∉ excludedPoints} :=
      SampleableType.subtype S (· ∉ excludedPoints)
    Subtype.val <$> ($ᵗ {y // y ∉ excludedPoints})
  else $ᵗ S

/-- **The lazily sampled random permutation.** A recorded point is answered from the log; a
fresh forward query `π x` draws `π x` uniformly outside the current range and records `(x, π x)`;
a fresh inverse query `π⁻¹ y` draws `π⁻¹ y` uniformly outside the current domain and records
`(π⁻¹ y, y)`. -/
noncomputable def lazyRandomPermutation :
    QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .forward x => StateT.mk fun E =>
      match forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd)
  | .inverse y => StateT.mk fun E =>
      match inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst)

/-! ## A query cost bounded on every path of a computation -/

/-- **`oa` makes queries of total cost at most `Q` on every path**: whatever the oracles answer, the
costs of the queries `oa` makes add up to at most `Q`, a query `t` costing `cost t`. A worst-case
count, not an expected one. With `permutationCallCost` (below) it counts the calls of `π` and
`π⁻¹`, coins free. -/
def QueryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (oa : OracleComp spec α)
    (cost : ι → ℕ) (Q : ℕ) : Prop :=
  IsQueryBound oa Q (fun t b ↦ cost t ≤ b) (fun t b ↦ b - cost t)

/-! ## The oracles of the model and a game's run -/

/-- **The oracles of the random-permutation model**: coins, `π` and `π⁻¹` on Keccak states, and
nothing else. Every party hashes with Keccak-256 and SHAKE256 over `π` (`Scheme/Keccak.lean`,
`Scheme/Shake.lean`: `keccak256With queryPermutation`, `shake256With queryPermutation`). -/
abbrev RandomPermutationOracles := unifSpec + permutationOracleSpec KeccakState

/-- The cost of a query of the model in permutation calls: one for `π` or `π⁻¹`, none for a coin. -/
def permutationCallCost : RandomPermutationOracles.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- A call `π x` of the permutation. Keccak-256 and SHAKE256 over `π` make one per block of the padded
message (`⌊n / 136⌋ + 1` for `n` bytes), and SHAKE256 one more per block of 136 bytes of output read
after the first. -/
def queryPermutation (x : KeccakState) : OracleComp RandomPermutationOracles KeccakState :=
  liftM (RandomPermutationOracles.query (.inr (.forward x)))

/-- The oracles of the model answered: the coins as they are, `π` and `π⁻¹` lazily sampled. -/
noncomputable def lazyRandomPermutationOracles :
    QueryImpl RandomPermutationOracles (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => lazyRandomPermutation q

/-- **A computation run in the model**: its queries answered by the lazily sampled random
permutation, from no edge fixed. -/
noncomputable def runWithRandomPermutation {α : Type}
    (game : OracleComp RandomPermutationOracles α) : ProbComp α :=
  (simulateQ lazyRandomPermutationOracles game).run' []

end leanSphincs.Model
