module

public import leanSphincs.Model.RandomPermutationModel
public import leanSphincs.Scheme.DigestBytes

public import leanSphincs.Scheme.TwoHashes
@[expose] public section

/-!
# The sponge over byte states

The definitions the proofs of the random-permutation model are written in: the sponge over a
permutation of a state `(Dg × E) × C` (digest part, rest of the rate, capacity) with a padding and
its decoder (`spongeWith`, `Padding`); the Keccak state as `200` bytes, `136 + 0 + 64` (`KState`,
byte `8i + k` byte `k` of lane `i`), its blocks and the padding of the two functions, Keccak-256 and
SHAKE256 with its squeezing phase, on tagged inputs (`xofPadding`); the real
world of the indifferentiability game (`realGame`), the model's oracles on byte states (`KSpecB`,
`permCallsB`, `runKB`); and the simulator's bookkeeping replayed from a transcript of permutation
queries (`pathsOf`). The statement's own model is on lanes (`KState` of
`Model/RandomPermutation.lean`); `Proof/Transfer/Lanes.lean` relates the two.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace leanSphincs.Transfer

open Model

/-! ## The sponge over a permutation; the Keccak state, its blocks and the two paddings -/

/-- Byte vectors XOR bytewise: absorbing a block XORs it into the state. -/
instance (n : ℕ) : XorOp (Vector UInt8 n) where
  xor a b := Vector.zipWith (· ^^^ ·) a b

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]

/-- The state of a sponge with digest part `Dg`, rest of the rate `E` and capacity `C`. -/
abbrev SpState (Dg E C : Type) := (Dg × E) × C

/-- The digest part of a state: the first component of the rate. -/
abbrev SpState.out (s : SpState Dg E C) : Dg := s.1.1

/-- XOR on the rate, componentwise. -/
def rxor (a b : Dg × E) : Dg × E := (a.1 ^^^ b.1, a.2 ^^^ b.2)

/-- Absorbing a block: XOR it into the rate, keep the capacity. -/
def absorb (s : SpState Dg E C) (B : Dg × E) : SpState Dg E C := (rxor s.1 B, s.2)

/-- The block that takes the state `s` to the state `x` with the same capacity. -/
def blockTo (s x : SpState Dg E C) : Dg × E := rxor s.1 x.1

/-- Absorb the blocks `bs` from the state `s`: XOR each into the rate and permute with `π`. -/
def absorbAll {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C)) :
    SpState Dg E C → List (Dg × E) → m (SpState Dg E C)
  | s, [] => pure s
  | s, B :: bs => do
    let y ← π (absorb s B)
    absorbAll π y bs


/-- Absorb the blocks `bs` from the state `s`, and collect the state after every block. -/
def absorbStates {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C)) :
    SpState Dg E C → List (Dg × E) → m (List (SpState Dg E C))
  | _, [] => pure []
  | s, B :: bs => do
    let y ← π (absorb s B)
    let ys ← absorbStates π y bs
    pure (y :: ys)

/-- A sponge padding: messages to lists of blocks, with a decoder, and the messages whose digests
the sponge of a message outputs (`outs`: the message itself for a hash read from one state; for an
extendable output the messages that stand for its blocks, each of which pads to a prefix of the
padded message). The laws (`Padding.Lawful`: the decoder recognises exactly the paddings, which are
nonempty, and every message of `outs m` pads to a prefix of `pad m`) are proved for the padding of
the two functions in `Proof/Transfer/Sponge.lean`. -/
structure Padding (Msg Blk : Type) where
  /-- The padded message, as a list of blocks. -/
  pad : Msg → List Blk
  /-- The decoder: the message whose padding is the given block list, if any. -/
  unpad : List Blk → Option Msg
  /-- The messages whose digests the sponge of a message outputs, in order. -/
  outs : Msg → List Msg

/-- The digests that the sponge of `msg` outputs, read off the states `states` after each block of
its padded message: for every message `m'` of `outs msg`, the digest part of the state after the
blocks of `pad m'`. -/
def readOuts {Msg : Type} (P : Padding Msg (Dg × E)) (iv : SpState Dg E C)
    (states : List (SpState Dg E C)) (msg : Msg) : List Dg :=
  (P.outs msg).map fun m' ↦ SpState.out (states.getD ((P.pad m').length - 1) iv)

/-- **The sponge.** Absorb the padded message from the initial state `iv` with `π`, one call per
block, and output the digest parts of the states that the messages of `outs msg` end in: one
digest for a hash, every block of an extendable output read to several blocks. -/
def spongeWith {Msg : Type} {m : Type → Type} [Monad m] (P : Padding Msg (Dg × E))
    (iv : SpState Dg E C) (π : SpState Dg E C → m (SpState Dg E C)) (msg : Msg) : m (List Dg) :=
  (fun states ↦ readOuts P iv states msg) <$> absorbStates π iv (P.pad msg)

/-- The rate bytes of the Keccak state after the output: none, the output of a state is its whole
rate. -/
abbrev KRest := Vector UInt8 0

/-- The capacity of the Keccak state: bytes 136 to 199 (512 bits). -/
abbrev KCap := Vector UInt8 64

/-- The Keccak-f[1600] state as 200 bytes, split into the output part (the rate, 136 bytes: a block
of SHAKE256's output, whose first 32 bytes are Keccak-256's digest), the rest of the rate (empty)
and the capacity. Byte `i` of the state is byte `i % 8` of lane `i / 8`, little-endian, as in
`keccak_hash`. -/
abbrev KState := SpState RateBytes KRest KCap

/-- A block: the 136 rate bytes. -/
abbrev KBlock := RateBytes × KRest

/-- The 200 bytes of a Keccak state, in order. -/
def KState.toBytes (s : KState) : List UInt8 := s.1.1.toList ++ s.1.2.toList ++ s.2.toList

/-- The Keccak state of 200 bytes (missing bytes read as zero). -/
def KState.ofBytes (bs : List UInt8) : KState :=
  ((Vector.ofFn fun i : Fin 136 ↦ bs.getD i 0, Vector.ofFn fun i : Fin 0 ↦ bs.getD (136 + i) 0),
    Vector.ofFn fun i : Fin 64 ↦ bs.getD (136 + i) 0)

/-- The all-zero initial state. -/
def KState.zero : KState := ((Vector.replicate 136 0, Vector.replicate 0 0), Vector.replicate 64 0)

/-- The block of the 136 bytes `bs` (missing bytes read as zero). -/
def KBlock.ofBytes (bs : List UInt8) : KBlock :=
  (Vector.ofFn fun i : Fin 136 ↦ bs.getD i 0, Vector.ofFn fun i : Fin 0 ↦ bs.getD (136 + i) 0)

/-- The 136 bytes of a block. -/
def KBlock.toBytes (B : KBlock) : List UInt8 := B.1.toList ++ B.2.toList

/-- The padded message for the padding's first byte `first` (`0x01` for Keccak-256, `0x1F` for
SHAKE256): `msg ‖ first ‖ 0^* ‖ 0x80`, with `first` and `0x80` merged into `first ^^^ 0x80` (`0x81`,
`0x9F`) when `msg` leaves one byte in its last block; the length is the next multiple of 136. -/
def padBytes (first : UInt8) (msg : List UInt8) : List UInt8 :=
  if msg.length % 136 = 135 then msg ++ [first ^^^ 0x80]
  else msg ++ [first] ++ List.replicate (134 - msg.length % 136) 0 ++ [0x80]

/-- Split a byte list into 136-byte blocks. -/
def toBlocks : List UInt8 → List KBlock
  | [] => []
  | b :: bs => KBlock.ofBytes ((b :: bs).take 136) :: toBlocks ((b :: bs).drop 136)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The bytes of a block list. -/
def blocksToBytes (β : List KBlock) : List UInt8 := β.flatMap KBlock.toBytes

/-- Undo the padding of a padded byte list (arbitrary on other inputs): a last byte other than
`0x80` is the merged one; after a last byte `0x80`, the zeros and the first padding byte go. -/
def stripPad (bs : List UInt8) : List UInt8 :=
  match bs.reverse with
  | b :: rest => if b = 0x80 then ((rest.dropWhile (· = 0)).drop 1).reverse else rest.reverse
  | [] => []

/-- The first padding byte of a padded byte list (arbitrary on other inputs): the merged last byte
with its top bit flipped, or the byte before the zeros that precede a last byte `0x80`. -/
def padFirstOf (bs : List UInt8) : UInt8 :=
  match bs.reverse with
  | b :: rest => if b = 0x80 then (rest.dropWhile (· = 0)).headD 0 else b ^^^ 0x80
  | [] => 0

/-- **A hash input**: `.inl msg` is the Keccak-256 input `msg`, `.inr msg` the SHAKE256 input
`msg`. The two functions are one sponge on these tagged messages. -/
abbrev HashInput := List UInt8 ⊕ List UInt8

/-- The bytes of a hash input. -/
def HashInput.bytes : HashInput → List UInt8
  | .inl msg => msg
  | .inr msg => msg

/-- The first padding byte of a hash input's function: `0x01` for Keccak-256, `0x1F` for
SHAKE256. -/
def HashInput.first : HashInput → UInt8
  | .inl _ => 0x01
  | .inr _ => 0x1F

/-- The padding of a hash input into blocks: Keccak-256's of a Keccak-256 input, SHAKE256's of a
SHAKE256 input. -/
def dualPad (m : HashInput) : List KBlock := toBlocks (padBytes m.first m.bytes)

/-- The decoder: strip the padding, read the function off the first padding byte, and accept when
the message pads back. -/
def dualUnpad (β : List KBlock) : Option HashInput :=
  let bytes := blocksToBytes β
  let msg := stripPad bytes
  if padFirstOf bytes = 0x01 then
    if dualPad (.inl msg) = β then some (.inl msg) else none
  else if padFirstOf bytes = 0x1F then
    if dualPad (.inr msg) = β then some (.inr msg) else none
  else none

/-- **The padding of the two functions' inputs**, Keccak-256's and SHAKE256's on the tagged inputs,
with its decoder. The two paddings never give the same blocks (their first padding bytes differ), so
it is injective (`Padding.Lawful`, `Proof/Transfer/Sponge.lean`). The sponge of the two functions
with SHAKE256's squeezing phase is `xofPadding`, built on it. -/
def dualPadding : Padding HashInput KBlock := ⟨dualPad, dualUnpad, fun m ↦ [m]⟩

/-! ## The squeezing phase: SHAKE256's output, block by block -/

/-- The zero block. Squeezing one more block of output is absorbing it: the state is permuted
unchanged. -/
def zeroBlock : KBlock := (Vector.replicate 136 0, Vector.replicate 0 0)

/-- **An input of the sponge of the two functions**: `.inl msg` is the Keccak-256 input `msg`, whose
digest is in the state after its padded blocks; `.inr (msg, i)` is block `i` of SHAKE256's output on
`msg`, the rate of the state after its padded blocks and `i` more permutations. -/
abbrev XofInput := List UInt8 ⊕ (List UInt8 × ℕ)

/-- The blocks that lead to the state of an input: the padded message, and for block `i` of
SHAKE256's output `i` zero blocks after it. -/
def xofPad : XofInput → List KBlock
  | .inl msg => dualPad (.inl msg)
  | .inr (msg, i) => dualPad (.inr msg) ++ List.replicate i zeroBlock

/-- The decoder: take the zero blocks off the end, decode the rest as a padded message, and accept
a Keccak-256 input with no zero block after it, a SHAKE256 input with any number. -/
def xofUnpad (β : List KBlock) : Option XofInput :=
  let core := (β.reverse.dropWhile (· == zeroBlock)).reverse
  match dualUnpad core with
  | some (.inl msg) => if β.length = core.length then some (.inl msg) else none
  | some (.inr msg) => some (.inr (msg, β.length - core.length))
  | none => none

/-- The states whose rate a hash query reads: the one of a Keccak-256 input; for block `i` of
SHAKE256's output every block up to it, `0` to `i` (a call read to `i + 1` blocks). -/
def xofOuts : XofInput → List XofInput
  | .inl msg => [.inl msg]
  | .inr (msg, i) => (List.range (i + 1)).map fun j ↦ .inr (msg, j)

/-- **The sponge of the two functions, with SHAKE256's squeezing phase**: a hash query at
`.inl msg` gives the rate of the state after the padded Keccak-256 input (whose first 32 bytes are
the digest), one at `.inr (msg, i)` the first `i + 1` blocks of SHAKE256's output on `msg`. The
laws are in `Proof/Transfer/Sponge.lean`. -/
def xofPadding : Padding XofInput KBlock := ⟨xofPad, xofUnpad, xofOuts⟩

/-- The permutation calls of a hash query: the blocks of its padded message, and for SHAKE256 one
more per block read after the first. -/
def XofInput.calls : XofInput → ℕ
  | .inl msg => msg.length / 136 + 1
  | .inr (msg, i) => msg.length / 136 + 1 + i

/-! ## A block: a Keccak-256 digest and 104 more bytes -/

/-- The first 32 bytes of a block: the Keccak-256 digest. -/
def RateBytes.digest (w : RateBytes) : DigestBytes := Vector.ofFn fun i : Fin 32 ↦ w[i.val]

/-- The last 104 bytes of a block. -/
def RateBytes.ext (w : RateBytes) : ExtBytes := Vector.ofFn fun i : Fin 104 ↦ w[32 + i.val]

/-- The block of a digest and 104 more bytes. -/
def RateBytes.join (d : DigestBytes) (x : ExtBytes) : RateBytes :=
  Vector.ofFn fun i : Fin 136 ↦ if h : i.val < 32 then d[i.val] else x[i.val - 32]

/-! ## The hash over the random permutation -/

/-- A hash `Msg → Dg` as an oracle. -/
abbrev roSpec (Msg Dg : Type) : OracleSpec Msg := Msg →ₒ Dg

/-- The distinguisher's oracles: uniform coins, the hash `H`, whose answer at a message is the
list of the digests of its `outs`, and the permutation `π` and its inverse. -/
abbrev dSpec (Msg Dg St : Type) := unifSpec + (roSpec Msg (List Dg) + permutationOracleSpec St)

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) (iv : SpState Dg E C)

/-- The real world: coins forwarded, `H` the sponge over the lazy random permutation, `π` and
`π⁻¹` the lazy random permutation. -/
noncomputable def realImpl (P : Padding Msg (Dg × E)) (iv : SpState Dg E C) :
    QueryImpl (dSpec Msg Dg (SpState Dg E C)) (StateT (PermutationEdges (SpState Dg E C)) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => (spongeWith P iv (fun x ↦ lazyRandomPermutation (.forward x)) m :
      StateT (PermutationEdges (SpState Dg E C)) ProbComp (List Dg))
  | .inr (.inr q) => lazyRandomPermutation q

/-- **The real world** run of a distinguisher, from the empty permutation. -/
noncomputable def realGame (P : Padding Msg (Dg × E)) (iv : SpState Dg E C) {α : Type}
    (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) : ProbComp α :=
  (simulateQ (realImpl P iv) D).run' []

/-- **The oracles of the random-permutation model on byte states**: coins, the hash `H` (Keccak-256
on `.inl msg`, one block; SHAKE256 read to `i + 1` blocks on `.inr (msg, i)`), `π` and `π⁻¹`
(`RandomPermutationOracles` of the statement, its states read as bytes). -/
abbrev KSpecB := dSpec XofInput RateBytes KState

/-- Calls of the permutation, on byte states (`permutationCallCost`): a hash of `n` bytes costs
`⌊n / 136⌋ + 1` for either function, and SHAKE256 one more per block read after the first. -/
def permCallsB : KSpecB.Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => m.calls
  | .inr (.inr _) => 1

/-- A game on byte states, run against the lazily sampled random permutation, the hash the sponge
over it (`runK` of the statement, its states read as bytes). -/
noncomputable def runKB {α : Type} (G : OracleComp KSpecB α) : ProbComp α :=
  realGame xofPadding KState.zero G

/-- The simulator's state: the edges it has answered, newest first, and the rooted states with
their paths, newest first, ending with the initial state and the empty path. -/
structure SimState (Dg E C : Type) where
  /-- The answered edges `(x, π x)`, newest first. -/
  edges : PermutationEdges (SpState Dg E C)
  /-- The rooted states with their block paths, newest first. -/
  chains : List (SpState Dg E C × List (Dg × E))

/-- The initial simulator state: no edges, and the initial state rooted at the empty path. -/
def SimState.init (iv : SpState Dg E C) : SimState Dg E C := ⟨[], [(iv, [])]⟩

/-- The rooted state whose capacity is that of `x`, with its path: the first such chain. -/
def chainOf (VC : List (SpState Dg E C × List (Dg × E))) (x : SpState Dg E C) :
    Option (SpState Dg E C × List (Dg × E)) :=
  VC.find? fun p ↦ decide (p.1.2 = x.2)

/-! ## The hash evaluations a transcript of permutation queries contains -/

/-- One step of the simulator's bookkeeping, replayed from a query and its answer. -/
def replayStep (σ : SimState Dg E C) :
    PermutationQuery (SpState Dg E C) × SpState Dg E C → SimState Dg E C
  | (.forward x, y) =>
    match forwardLookup σ.edges x with
    | some _ => σ
    | none =>
      match chainOf σ.chains x with
      | some (s, β) => ⟨(x, y) :: σ.edges, (y, β ++ [blockTo s x]) :: σ.chains⟩
      | none => ⟨(x, y) :: σ.edges, σ.chains⟩
  | (.inverse y, x) =>
    match inverseLookup σ.edges y with
    | some _ => σ
    | none => ⟨(x, y) :: σ.edges, σ.chains⟩

/-- The simulator's bookkeeping replayed from a transcript of permutation queries and answers,
oldest first. -/
def replay (log : List (PermutationQuery (SpState Dg E C) × SpState Dg E C)) : SimState Dg E C :=
  log.foldl replayStep (SimState.init iv)

/-- The hash queries whose whole sponge paths a simulator state has rooted, with the digests of
the paths' ends. -/
def simPaths (σ : SimState Dg E C) : List (Msg × Dg) :=
  σ.chains.filterMap fun p ↦ (P.unpad p.2).map fun m ↦ (m, p.1.1.1)

/-- **The hash queries of a permutation transcript**: the messages whose whole padded sponge path
the transcript (oldest first) contains as a chain of forward queries from the initial state,
each with the digest part of the path's last answer. -/
def pathsOf (log : List (PermutationQuery (SpState Dg E C) × SpState Dg E C)) : List (Msg × Dg) :=
  simPaths P (replay iv log)

/-! ## A digest's bytes as a number -/

section SufCma

/-- The little-endian number of a list of bytes is the sum of its bytes' weights. -/
theorem foldr_bytes_eq_sum : ∀ l : List UInt8,
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      ∑ i ∈ Finset.range l.length, (l.getD i 0).toNat * 256 ^ i
  | [] => rfl
  | b :: l => by
    rw [List.foldr_cons, foldr_bytes_eq_sum l, List.length_cons, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- **`digestBytesEquivBitVec` is the bytes' little-endian number**, the fold the statement's
`keccakHash` reads. -/
theorem digestBytesEquivBitVec_apply (d : DigestBytes) :
    digestBytesEquivBitVec d =
      BitVec.ofNat 256 (d.toList.foldr (fun b acc ↦ b.toNat + 256 * acc) 0) := by
  have hval : (digestBytesEquivBitVec d).toNat =
      ∑ i : Fin 32, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) := by
    change ((finFunctionFinEquiv
      (fun i : Fin 32 ↦ uInt8EquivFin (d[(i : ℕ)])) : Fin (256 ^ 32)) : ℕ) = _
    rw [finFunctionFinEquiv_apply]
    rfl
  have hsum : ∑ i : Fin 32, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) =
      ∑ i ∈ Finset.range d.toList.length, (d.toList.getD i 0).toNat * 256 ^ i := by
    rw [Vector.length_toList,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (d.toList.getD i 0).toNat * 256 ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, foldr_bytes_eq_sum, ← hsum, ← hval,
    Nat.mod_eq_of_lt (digestBytesEquivBitVec d).isLt]

end SufCma

end leanSphincs.Transfer
