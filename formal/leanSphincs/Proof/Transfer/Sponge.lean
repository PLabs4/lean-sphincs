module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import leanSphincs.Proof.Transfer.Defs
public import leanSphincs.Proof.Transfer.Game2

-- Common/Model.lean
section

@[expose] public section

/-!
# The random-permutation model

A *random permutation* of a finite state type `S` is a uniformly random bijection `π : S ≃ S`
that every party may query in both directions: forward, `π x`, and inverse, `π⁻¹ y`
(`permutationOracleSpec S`).

Sampling `π` eagerly is out of reach for `S` the 1600-bit Keccak state, so the model samples it
lazily, as the lazily sampled random oracle samples a function. The state of the lazy
permutation (`lazyRandomPermutation`) is the list of edges `(x, π x)` fixed so far, newest first. A forward
query at a point `x` the list answers returns the recorded `π x`; a fresh forward query draws
`π x` uniformly from the points outside the current range, records the edge and returns it. An
inverse query is the same with domain and range exchanged.

What is proved here: a fresh answer is uniform over the points not yet used
(`prEvent_uniformAvoiding`), and the lazily sampled random function in both directions
(`lazyFun`) that the indifferentiability proof compares the lazy permutation with.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

variable {S : Type}

section Lookup

variable [DecidableEq S]

/-- A recorded forward answer comes from an edge of the log. -/
theorem mem_of_fwdLookup_eq_some {E : PermutationEdges S} {x y : S} (h : forwardLookup E x = some y) :
    (x, y) ∈ E := by
  induction E with
  | nil => simp [forwardLookup] at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases hx : a = x
    · subst hx
      simp only [forwardLookup, ↓reduceIte, Option.some.injEq] at h
      simp [h]
    · simp only [forwardLookup, hx, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A recorded inverse answer comes from an edge of the log. -/
theorem mem_of_invLookup_eq_some {E : PermutationEdges S} {x y : S} (h : inverseLookup E y = some x) :
    (x, y) ∈ E := by
  induction E with
  | nil => simp [inverseLookup] at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases hy : b = y
    · subst hy
      simp only [inverseLookup, ↓reduceIte, Option.some.injEq] at h
      simp [h]
    · simp only [inverseLookup, hy, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The log has no forward answer at `x` exactly when `x` is not an input of the log. -/
theorem fwdLookup_eq_none_iff {E : PermutationEdges S} {x : S} :
    forwardLookup E x = none ↔ x ∉ E.map Prod.fst := by
  induction E with
  | nil => simp [forwardLookup]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases hx : a = x
    · subst hx
      simp [forwardLookup]
    · simp [forwardLookup, hx, ih, Ne.symm hx]

/-- The log has no inverse answer at `y` exactly when `y` is not an output of the log. -/
theorem invLookup_eq_none_iff {E : PermutationEdges S} {y : S} :
    inverseLookup E y = none ↔ y ∉ E.map Prod.snd := by
  induction E with
  | nil => simp [inverseLookup]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases hy : b = y
    · subst hy
      simp [inverseLookup]
    · simp [inverseLookup, hy, ih, Ne.symm hy]

end Lookup

section Sampling

variable [Fintype S] [DecidableEq S] [SampleableType S]

/-- **A fresh answer is uniform over the unused points:** a draw outside `l` satisfies an event
`p` with probability `#{y ∉ l | p y} / #{y ∉ l}`. -/
theorem prEvent_uniformAvoiding {l : List S} (h : ∃ y, y ∉ l) (p : S → Prop)
    [DecidablePred p] :
    Pr{let y ← uniformAvoiding l}[p y] =
      (Finset.univ.filter fun y ↦ y ∉ l ∧ p y).card /
        ((Finset.univ.filter fun y ↦ y ∉ l).card : ℝ≥0∞) := by
  rw [uniformAvoiding, dite_eq_left_of_eq_true (eq_true h), prEvent_map]
  let : Nonempty {y // y ∉ l} := ⟨⟨h.choose, h.choose_spec⟩⟩
  let : SampleableType {y // y ∉ l} := SampleableType.subtype S (· ∉ l)
  rw [SampleableType.prEvent_uniformSample, Fintype.card_subtype]
  congr 2
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∉ l) p)

end Sampling

section LazyPerm

variable [Fintype S] [DecidableEq S] [SampleableType S]

/-- A lazily sampled random *function* in both directions: a recorded point is answered from the
log, a fresh answer is uniform over all of `S` (it may repeat a used point). Not a model of a
permutation: the indifferentiability proof compares `lazyRandomPermutation` with it. -/
noncomputable def lazyFun : QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .forward x => StateT.mk fun A =>
      match forwardLookup A x with
      | some y => pure (y, A)
      | none => (fun y ↦ (y, (x, y) :: A)) <$> ($ᵗ S)
  | .inverse y => StateT.mk fun A =>
      match inverseLookup A y with
      | some x => pure (x, A)
      | none => (fun x ↦ (x, (x, y) :: A)) <$> ($ᵗ S)

end LazyPerm

end Common
end

end

-- Common/Sponge.lean
section

@[expose] public section

/-!
# The sponge construction, Keccak-256 and SHAKE256

The sponge construction of Bertoni, Daemen, Peeters and Van Assche ("On the indifferentiability
of the sponge construction", EUROCRYPT 2008) over a permutation `π` of a state split into an
outer part, the *rate*, and an inner part, the *capacity*. A message is padded into rate-sized
blocks; each block is XORed into the rate and the state is permuted; the output is a prefix of
the rate of the final state.

The abstract sponge here (`absorbAll`, `spongeWith`) works over states `(Dg × E) × C`: the rate
is `Dg × E`, of which the output is the first component `Dg`, and the capacity is `C`. The
padding is any injective map from messages to nonempty block lists with a decoder
(`Padding`). The monad `m` is arbitrary: `π` may be a pure function (`Id`), a query to a random
permutation oracle (`OracleComp`), or any other effect.

The concrete instance is the sponge of Keccak-256 and SHAKE256 together (`dualHashWith`): the
state is 200 bytes, the 25 little-endian 64-bit lanes of Keccak-f[1600]; the rate is its first 136
bytes, the capacity its last 64 bytes (512 bits); the output is its first 126 bytes; the padding of
a Keccak-256 input is `0x01 ‖ 0^* ‖ 0x80` (Keccak's domain byte `0x01`, not SHA-3's `0x06`), merged
into `0x81` when one byte is left in the last block, and that of a SHAKE256 input
`0x1F ‖ 0^* ‖ 0x80`, merged into `0x9F`.

The padding of the tagged inputs is injective with a computable decoder (`dualPadding`): the decoder
strips the padding, reads the function off the first padding byte, and accepts exactly the padded
messages. So the two functions never absorb the same blocks (`dualPad_inl_ne_inr`), and are one
sponge on the disjoint union of their inputs.

Changed from leanVM's `formal/common/Common/Sponge.lean`: its section on Keccak-256's padding is
proved here for a padding with any nonzero first byte (`stripPad_padBytes`), and the laws for the
two functions' padding (`dualPadding.Lawful`); the model and the abstract sponge are leanVM's.
-/

set_option linter.unusedSectionVars false

namespace Common

/-! ## Exclusive-or with cancellation -/

/-- An exclusive-or such that `a ^^^ (a ^^^ b) = b`: absorbing a block into a state is
invertible, and the block is recovered from the states before and after. -/
class XorCancel (α : Type) [XorOp α] : Prop where
  /-- XOR with `a` is an involution. -/
  xor_cancel : ∀ a b : α, a ^^^ (a ^^^ b) = b

/-- Byte vectors XOR bytewise. -/
instance (n : ℕ) : XorCancel (Vector UInt8 n) where
  xor_cancel a b := by
    apply Vector.ext
    intro i hi
    change (Vector.zipWith (· ^^^ ·) a (Vector.zipWith (· ^^^ ·) a b))[i] = b[i]
    simp only [Vector.getElem_zipWith]
    rw [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]

/-! ## The abstract sponge -/

variable {Dg E C : Type}

section Xor

variable [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]

/-- XOR on the rate is an involution in its second argument. -/
theorem rxor_cancel (a b : Dg × E) : rxor a (rxor a b) = b := by
  simp [rxor, XorCancel.xor_cancel]

/-- Absorbing `blockTo s x` into `s` gives `x` when `s` and `x` share their capacity. -/
theorem absorb_blockTo {s x : SpState Dg E C} (h : s.2 = x.2) : absorb s (blockTo s x) = x := by
  obtain ⟨⟨a, b⟩, c⟩ := s
  obtain ⟨⟨a', b'⟩, c'⟩ := x
  simp only at h
  subst h
  simp only [absorb, blockTo]
  rw [rxor_cancel]

/-- The block absorbed into `s` is recovered from the result. -/
theorem blockTo_absorb (s : SpState Dg E C) (B : Dg × E) : blockTo s (absorb s B) = B :=
  rxor_cancel s.1 B

/-- Absorbing keeps the capacity. -/
@[simp] theorem absorb_cap (s : SpState Dg E C) (B : Dg × E) : (absorb s B).2 = s.2 := rfl

/-- Absorbing is injective in the block. -/
theorem absorb_injective (s : SpState Dg E C) : Function.Injective (absorb s) := by
  intro B B' h
  rw [← blockTo_absorb s B, h, blockTo_absorb]

@[simp] theorem absorbAll_nil {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C))
    (s : SpState Dg E C) : absorbAll π s [] = pure s := rfl

theorem absorbAll_cons {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C))
    (s : SpState Dg E C) (B : Dg × E) (bs : List (Dg × E)) :
    absorbAll π s (B :: bs) = (π (absorb s B) >>= fun y ↦ absorbAll π y bs) := rfl

end Xor

namespace Padding

variable {Msg Blk : Type}

/-- The laws of a padding: the decoder recognises exactly the paddings, and a padded message has
at least one block. -/
class Lawful (P : Padding Msg Blk) : Prop where
  /-- The decoder recognises exactly the paddings. -/
  unpad_eq_some_iff : ∀ β m, P.unpad β = some m ↔ P.pad m = β
  /-- A padded message has at least one block. -/
  pad_ne_nil : ∀ m, P.pad m ≠ []

variable (P : Padding Msg Blk) [P.Lawful]

/-- The decoder recognises exactly the paddings. -/
theorem unpad_eq_some_iff (β : List Blk) (m : Msg) : P.unpad β = some m ↔ P.pad m = β :=
  Lawful.unpad_eq_some_iff β m

/-- A padded message has at least one block. -/
theorem pad_ne_nil (m : Msg) : P.pad m ≠ [] := Lawful.pad_ne_nil m

/-- The decoder inverts the padding. -/
@[simp] theorem unpad_pad (m : Msg) : P.unpad (P.pad m) = some m :=
  (P.unpad_eq_some_iff _ m).mpr rfl

end Padding

variable [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]

/-! ## The two paddings -/

/-- The bytes of a block made of 136 bytes are those bytes. -/
theorem KBlock.toBytes_ofBytes {bs : List UInt8} (h : bs.length = 136) :
    (KBlock.ofBytes bs).toBytes = bs := by
  apply List.ext_getElem
  · simp [KBlock.toBytes, KBlock.ofBytes, h]
  intro i h1 h2
  simp only [KBlock.toBytes, KBlock.ofBytes] at h1 ⊢
  rw [List.getElem_append]
  split_ifs with hi
  · simp only [Vector.toList_ofFn, List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · simp only [Vector.toList_ofFn, List.getElem_ofFn, List.length_ofFn]
    simp only [Vector.toList_ofFn, List.length_ofFn] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]

/-- Splitting a list whose length is a multiple of 136 into blocks and back gives the list. -/
theorem blocksToBytes_toBlocks (bs : List UInt8) (h : bs.length % 136 = 0) :
    blocksToBytes (toBlocks bs) = bs := by
  induction bs using toBlocks.induct with
  | case1 => simp [toBlocks, blocksToBytes]
  | case2 b bs ih =>
    rw [toBlocks]
    simp only [blocksToBytes, List.flatMap_cons] at ih ⊢
    have hlen : 136 ≤ (b :: bs).length := by
      have : 0 < (b :: bs).length := by simp
      omega
    rw [KBlock.toBytes_ofBytes (by simp only [List.length_take]; omega),
      ih (by simp only [List.length_drop]; omega), List.take_append_drop]

/-- The padded bytes have a length that is a positive multiple of 136. -/
theorem padBytes_length (first : UInt8) (msg : List UInt8) :
    (padBytes first msg).length = 136 * (msg.length / 136 + 1) := by
  unfold padBytes
  split_ifs with h
  · simp; omega
  · simp; omega

/-- A nonzero byte with its top bit flipped is not `0x80`. -/
theorem xor_top_ne {first : UInt8} (h : first ≠ 0) : first ^^^ 0x80 ≠ 0x80 := by
  intro h'
  apply h
  have := congrArg (· ^^^ (0x80 : UInt8)) h'
  simpa [UInt8.xor_assoc] using this

/-- Leading zeros before a nonzero byte are dropped up to it. -/
theorem dropWhile_zeros {first : UInt8} (h : first ≠ 0) (k : ℕ) (l : List UInt8) :
    List.dropWhile (· = (0 : UInt8)) (List.replicate k 0 ++ (first :: l)) = first :: l := by
  induction k with
  | zero => simp [h]
  | succ k ih => simp [List.replicate_succ, ih]

/-- Stripping the padding recovers the message, for a nonzero first padding byte. -/
theorem stripPad_padBytes {first : UInt8} (hf : first ≠ 0) (msg : List UInt8) :
    stripPad (padBytes first msg) = msg := by
  unfold padBytes
  split_ifs with h
  · simp [stripPad, xor_top_ne hf]
  · simp only [stripPad, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate]
    simp [dropWhile_zeros hf]

/-- The first padding byte is read back from the padded bytes, when it is not zero. -/
theorem padFirstOf_padBytes {first : UInt8} (hf : first ≠ 0) (msg : List UInt8) :
    padFirstOf (padBytes first msg) = first := by
  unfold padBytes
  split_ifs with h
  · simp [padFirstOf, xor_top_ne hf, UInt8.xor_assoc]
  · simp only [padFirstOf, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate]
    simp [dropWhile_zeros hf]

/-- The first padding bytes of the two functions are not zero. -/
theorem HashInput.first_ne_zero (m : HashInput) : m.first ≠ 0 := by
  cases m <;> simp [HashInput.first]

/-- Padded block lists are never empty. -/
theorem dualPad_ne_nil (m : HashInput) : dualPad m ≠ [] := by
  unfold dualPad
  have hlen := padBytes_length m.first m.bytes
  cases h : padBytes m.first m.bytes with
  | nil => rw [h] at hlen; simp at hlen
  | cons b bs => rw [toBlocks]; exact List.cons_ne_nil _ _

/-- The bytes of a padded block list are the padded bytes. -/
theorem blocksToBytes_dualPad (m : HashInput) :
    blocksToBytes (dualPad m) = padBytes m.first m.bytes :=
  blocksToBytes_toBlocks _ (by rw [padBytes_length]; omega)

/-- **The decoder inverts the padding**: the blocks of a Keccak-256 input decode to it, and so do
those of a SHAKE256 input, since the first padding byte read back tells the two apart. -/
theorem dualUnpad_dualPad (m : HashInput) : dualUnpad (dualPad m) = some m := by
  have hs := stripPad_padBytes m.first_ne_zero m.bytes
  have hp := padFirstOf_padBytes m.first_ne_zero m.bytes
  cases m with
  | inl msg =>
    simp only [HashInput.first, HashInput.bytes] at hs hp
    simp [dualUnpad, blocksToBytes_dualPad, HashInput.first, HashInput.bytes, hs, hp]
  | inr msg =>
    simp only [HashInput.first, HashInput.bytes] at hs hp
    simp [dualUnpad, blocksToBytes_dualPad, HashInput.first, HashInput.bytes, hs, hp]

/-- **The laws of the two functions' padding**: in particular it is injective, so no Keccak-256
input and SHAKE256 input have the same padded blocks. -/
instance : dualPadding.Lawful where
  unpad_eq_some_iff β m := by
    constructor
    · intro h
      simp only [dualPadding, dualUnpad] at h
      split_ifs at h with h1 hp h2 hp
      · cases h; exact hp
      · cases h; exact hp
    · rintro rfl
      exact dualUnpad_dualPad m
  pad_ne_nil := dualPad_ne_nil

/-- **The paddings of the two functions are disjoint**: no Keccak-256 input and SHAKE256 input have
the same padded blocks. -/
theorem dualPad_inl_ne_inr (a b : List UInt8) : dualPad (.inl a) ≠ dualPad (.inr b) := by
  intro h
  have h1 := dualUnpad_dualPad (.inl a)
  rw [h, dualUnpad_dualPad] at h1
  cases h1

/-! ## The hash: Keccak-256 and SHAKE256 as one sponge -/

/-- **The hash over a permutation `π` of the state**, in any monad: the sponge with rate 136 bytes,
capacity 64 bytes, the padding of the input's function (Keccak-256's or SHAKE256's), the all-zero
initial state, and the first 126 bytes of the final state as the output: SHAKE256 read to 126 bytes
on `.inr msg`, and on `.inl msg` the 126 bytes whose first 32 are Keccak-256's digest. -/
def dualHashWith {m : Type → Type} [Monad m] (π : KState → m KState) (msg : HashInput) :
    m WideBytes :=
  spongeWith dualPadding KState.zero π msg

/-! ## The wide output and its two parts -/

@[simp] theorem WideBytes.digest_join (d : DigestBytes) (x : ExtBytes) :
    (WideBytes.join d x).digest = d := by
  refine Vector.ext fun i hi ↦ ?_
  simp [WideBytes.digest, WideBytes.join]

@[simp] theorem WideBytes.ext_join (d : DigestBytes) (x : ExtBytes) :
    (WideBytes.join d x).ext = x := by
  refine Vector.ext fun i hi ↦ ?_
  simp [WideBytes.ext, WideBytes.join]

@[simp] theorem WideBytes.join_digest_ext (w : WideBytes) : WideBytes.join w.digest w.ext = w := by
  refine Vector.ext fun i hi ↦ ?_
  simp only [WideBytes.join, WideBytes.digest, WideBytes.ext, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · congr 1; omega

/-- **The wide output is a digest and 94 more bytes.** -/
def WideBytes.splitEquiv : WideBytes ≃ DigestBytes × ExtBytes where
  toFun w := (w.digest, w.ext)
  invFun p := WideBytes.join p.1 p.2
  left_inv := WideBytes.join_digest_ext
  right_inv p := by simp

end Common
end

end
