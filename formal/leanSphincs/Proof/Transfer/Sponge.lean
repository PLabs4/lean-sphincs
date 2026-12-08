module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import leanSphincs.Proof.Transfer.Defs
public import leanSphincs.Proof.Transfer.Game2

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

namespace leanSphincs.Transfer

open Model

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

end leanSphincs.Transfer
end

end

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

The concrete instance is the sponge of Keccak-256 and SHAKE256 together (`xofHashWith`): the
state is 200 bytes, the 25 little-endian 64-bit lanes of Keccak-f[1600]; the rate is its first 136
bytes, the capacity its last 64 bytes (512 bits); the output of a state is its rate; the padding of
a Keccak-256 input is `0x01 ‖ 0^* ‖ 0x80` (Keccak's domain byte `0x01`, not SHA-3's `0x06`), merged
into `0x81` when one byte is left in the last block, and that of a SHAKE256 input
`0x1F ‖ 0^* ‖ 0x80`, merged into `0x9F`.

The padding of the tagged inputs is injective with a computable decoder (`dualPadding`): the decoder
strips the padding, reads the function off the first padding byte, and accepts exactly the padded
messages. So the two functions never absorb the same blocks (`dualPad_inl_ne_inr`), and are one
sponge on the disjoint union of their inputs.

SHAKE256's output is read block by block in a squeezing phase: after the padded message the state is
permuted once more per block. Permuting a state unchanged is absorbing a zero block, so block `i` of
the output is the rate of the state after the padded message and `i` zero blocks
(`xofPad`, `spongeWith_xof_inr`). A padded message never ends with a zero block
(`dualPad_getLast_ne_zeroBlock`: its last byte is nonzero), so these block lists decode
(`xofPadding.Lawful`): the sponge with the squeezing phase is still one sponge with an injective
padding, on the inputs tagged with a block index.
-/

set_option linter.unusedSectionVars false

namespace leanSphincs.Transfer

open Model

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

@[simp] theorem absorbStates_nil {m : Type → Type} [Monad m]
    (π : SpState Dg E C → m (SpState Dg E C)) (s : SpState Dg E C) :
    absorbStates π s [] = pure [] := rfl

theorem absorbStates_cons {m : Type → Type} [Monad m] (π : SpState Dg E C → m (SpState Dg E C))
    (s : SpState Dg E C) (B : Dg × E) (bs : List (Dg × E)) :
    absorbStates π s (B :: bs) =
      (π (absorb s B) >>= fun y ↦ absorbStates π y bs >>= fun ys ↦ pure (y :: ys)) := rfl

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
  /-- Every message whose digest the sponge of `m` outputs pads to a prefix of the padding of `m`. -/
  outs_prefix : ∀ m m', m' ∈ P.outs m → P.pad m' <+: P.pad m

variable (P : Padding Msg Blk) [P.Lawful]

/-- The decoder recognises exactly the paddings. -/
theorem unpad_eq_some_iff (β : List Blk) (m : Msg) : P.unpad β = some m ↔ P.pad m = β :=
  Lawful.unpad_eq_some_iff β m

/-- A padded message has at least one block. -/
theorem pad_ne_nil (m : Msg) : P.pad m ≠ [] := Lawful.pad_ne_nil m

/-- Every message whose digest the sponge of `m` outputs pads to a prefix of the padding of `m`. -/
theorem outs_prefix {m m' : Msg} (h : m' ∈ P.outs m) : P.pad m' <+: P.pad m :=
  Lawful.outs_prefix m m' h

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
  outs_prefix m m' h := by
    have h' : m' = m := by simpa [dualPadding] using h
    subst h'
    exact List.prefix_refl _

/-- **The paddings of the two functions are disjoint**: no Keccak-256 input and SHAKE256 input have
the same padded blocks. -/
theorem dualPad_inl_ne_inr (a b : List UInt8) : dualPad (.inl a) ≠ dualPad (.inr b) := by
  intro h
  have h1 := dualUnpad_dualPad (.inl a)
  rw [h, dualUnpad_dualPad] at h1
  cases h1

/-! ## The squeezing phase -/

theorem KBlock.toBytes_zeroBlock : KBlock.toBytes zeroBlock = List.replicate 136 0 := by
  simp [KBlock.toBytes, zeroBlock]

/-- The last byte of a padded message is nonzero. -/
theorem padBytes_getLast? {first : UInt8} (msg : List UInt8) :
    (padBytes first msg).getLast? = some (first ^^^ 0x80) ∨
      (padBytes first msg).getLast? = some 0x80 := by
  unfold padBytes
  split_ifs
  · left; exact List.getLast?_concat
  · right; exact List.getLast?_concat

/-- The merged last padding byte is nonzero. -/
theorem HashInput.first_xor_ne_zero : ∀ m : HashInput, m.first ^^^ 0x80 ≠ 0
  | .inl _ => by show (0x01 : UInt8) ^^^ 0x80 ≠ 0; decide
  | .inr _ => by show (0x1F : UInt8) ^^^ 0x80 ≠ 0; decide

/-- **A padded message never ends with a zero block**: its last byte is `0x80` or the merged
`first ^^^ 0x80`. -/
theorem dualPad_getLast_ne_zeroBlock (m : HashInput) :
    (dualPad m).getLast (dualPad_ne_nil m) ≠ zeroBlock := by
  intro h
  have hb := blocksToBytes_dualPad m
  rw [← List.dropLast_append_getLast (dualPad_ne_nil m), h, blocksToBytes, List.flatMap_append,
    List.flatMap_singleton, KBlock.toBytes_zeroBlock] at hb
  have hl : (padBytes m.first m.bytes).getLast? = some 0 := by
    rw [← hb, List.getLast?_append]
    simp
  have hne := m.first_xor_ne_zero
  rcases padBytes_getLast? (first := m.first) m.bytes with h1 | h1
  · rw [hl] at h1
    exact hne (Option.some.inj h1).symm
  · rw [hl] at h1
    exact absurd (Option.some.inj h1) (by decide)

/-- Zero blocks at the head of a list are dropped up to the first other block. -/
theorem dropWhile_zeroBlocks {B : KBlock} (h : B ≠ zeroBlock) (k : ℕ) (l : List KBlock) :
    (List.replicate k zeroBlock ++ B :: l).dropWhile (· == zeroBlock) = B :: l := by
  induction k with
  | zero => simp [h]
  | succ k ih => simp [List.replicate_succ, ih]

/-- The blocks of a list before its trailing zero blocks, after a padded message and `i` zero
blocks: the padded message. -/
theorem core_dualPad_append (m : HashInput) (i : ℕ) :
    ((dualPad m ++ List.replicate i zeroBlock).reverse.dropWhile (· == zeroBlock)).reverse =
      dualPad m := by
  have hl := List.dropLast_append_getLast (dualPad_ne_nil m)
  have hrev : (dualPad m).reverse =
      (dualPad m).getLast (dualPad_ne_nil m) :: (dualPad m).dropLast.reverse := by
    conv_lhs => rw [← hl]
    simp
  rw [List.reverse_append, List.reverse_replicate, hrev,
    dropWhile_zeroBlocks (dualPad_getLast_ne_zeroBlock m), ← hrev, List.reverse_reverse]

/-- The zero blocks at the head of a list are a list of zero blocks. -/
theorem takeWhile_zeroBlock_eq_replicate : ∀ l : List KBlock,
    l.takeWhile (· == zeroBlock) =
      List.replicate (l.takeWhile (· == zeroBlock)).length zeroBlock
  | [] => rfl
  | b :: l => by
    by_cases h : b = zeroBlock
    · subst h
      simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.replicate_succ]
      rw [← takeWhile_zeroBlock_eq_replicate l]
    · simp [h]

/-- A block list is its blocks before the trailing zero blocks, then these zero blocks. -/
theorem core_append_zeroBlocks (β : List KBlock) :
    β = (β.reverse.dropWhile (· == zeroBlock)).reverse ++
      List.replicate (β.length - (β.reverse.dropWhile (· == zeroBlock)).reverse.length)
        zeroBlock := by
  have h := List.takeWhile_append_dropWhile (p := (· == zeroBlock)) (l := β.reverse)
  have ht := takeWhile_zeroBlock_eq_replicate β.reverse
  have hlen : β.length = (β.reverse.takeWhile (· == zeroBlock)).length +
      (β.reverse.dropWhile (· == zeroBlock)).length := by
    rw [← List.length_append, h, List.length_reverse]
  have hβ : β = (β.reverse.dropWhile (· == zeroBlock)).reverse ++
      (β.reverse.takeWhile (· == zeroBlock)).reverse := by
    rw [← List.reverse_append, h, List.reverse_reverse]
  conv_lhs => rw [hβ]
  congr 1
  rw [ht, List.reverse_replicate, List.length_reverse]
  congr 1
  omega

/-- **The decoder inverts the padding with the squeezing phase.** -/
theorem xofUnpad_xofPad (m : XofInput) : xofUnpad (xofPad m) = some m := by
  rcases m with msg | ⟨msg, i⟩
  · have h := core_dualPad_append (.inl msg) 0
    simp only [List.replicate_zero, List.append_nil] at h
    simp only [xofUnpad, xofPad, h, dualUnpad_dualPad, ↓reduceIte]
  · simp only [xofUnpad, xofPad, core_dualPad_append, dualUnpad_dualPad, List.length_append,
      List.length_replicate, Nat.add_sub_cancel_left]

/-- **The laws of the padding with the squeezing phase**: it is injective, and every block of an
output read to several blocks is the rate of a state on the way to the last one. -/
instance : xofPadding.Lawful where
  unpad_eq_some_iff β m := by
    constructor
    · intro h
      have hβ := core_append_zeroBlocks β
      simp only [xofPadding, xofUnpad] at h
      split at h
      · next msg hd =>
        have hpad : dualPad (.inl msg) = _ := (dualPadding.unpad_eq_some_iff _ _).mp hd
        split_ifs at h with hlen
        cases h
        rw [hlen, Nat.sub_self, List.replicate_zero, List.append_nil] at hβ
        show dualPad (.inl msg) = β
        rw [hpad, ← hβ]
      · next msg hd =>
        have hpad : dualPad (.inr msg) = _ := (dualPadding.unpad_eq_some_iff _ _).mp hd
        cases h
        show dualPad (.inr msg) ++ List.replicate _ zeroBlock = β
        rw [hpad, ← hβ]
      · cases h
    · rintro rfl
      exact xofUnpad_xofPad m
  pad_ne_nil m := by
    rcases m with msg | ⟨msg, i⟩
    · exact dualPad_ne_nil _
    · exact fun h ↦ dualPad_ne_nil _ (List.append_eq_nil_iff.mp h).1
  outs_prefix m m' h := by
    rcases m with msg | ⟨msg, i⟩
    · have h' : m' = .inl msg := by simpa [xofPadding, xofOuts] using h
      subst h'
      exact List.prefix_refl _
    · simp only [xofPadding, xofOuts, List.mem_map, List.mem_range] at h
      obtain ⟨j, hj, rfl⟩ := h
      show dualPad (.inr msg) ++ List.replicate j zeroBlock <+:
        dualPad (.inr msg) ++ List.replicate i zeroBlock
      refine (List.prefix_append_right_inj _).mpr ?_
      refine ⟨List.replicate (i - j) zeroBlock, ?_⟩
      rw [← List.replicate_add]
      congr 1
      omega

/-! ## The hash: Keccak-256 and SHAKE256 as one sponge -/

/-- **The hash over a permutation `π` of the state**, in any monad: the sponge with rate 136 bytes,
capacity 64 bytes, the padding of the input's function (Keccak-256's or SHAKE256's), the all-zero
initial state, and the rates of the states that the input reads: on `.inl msg` the one block whose
first 32 bytes are Keccak-256's digest, on `.inr (msg, i)` the first `i + 1` blocks of SHAKE256's
output. -/
def xofHashWith {m : Type → Type} [Monad m] (π : KState → m KState) (msg : XofInput) :
    m (List RateBytes) :=
  spongeWith xofPadding KState.zero π msg

/-- The squeezing phase on byte states: the rate of the state, then `more` times the permutation
and the rate of the new state. -/
def squeezeB {m : Type → Type} [Monad m] (π : KState → m KState) : ℕ → KState → m (List RateBytes)
  | 0, s => pure [s.1.1]
  | more + 1, s => do
    let y ← π s
    let rest ← squeezeB π more y
    pure (s.1.1 :: rest)

/-- Absorbing the zero block changes nothing. -/
theorem absorb_zeroBlock (s : KState) : absorb s zeroBlock = s := by
  obtain ⟨⟨a, b⟩, c⟩ := s
  simp only [absorb, rxor, zeroBlock]
  refine Prod.ext (Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)) rfl
  · change (Vector.zipWith (· ^^^ ·) a (Vector.replicate 136 0))[i] = a[i]
    simp
  · omega

section States

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The last of the collected states is the state after absorbing. -/
theorem map_absorbStates_last {Dg E C α : Type} [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
    (π : SpState Dg E C → m (SpState Dg E C)) (f : SpState Dg E C → α) (d : SpState Dg E C) :
    ∀ (bs : List (Dg × E)) (s : SpState Dg E C), bs ≠ [] →
      (fun ss ↦ f (ss.getD (bs.length - 1) d)) <$> absorbStates π s bs = f <$> absorbAll π s bs
  | [], _, h => absurd rfl h
  | [B], s, _ => by
    rw [absorbStates_cons, absorbAll_cons, map_bind, map_bind]
    refine bind_congr fun y ↦ ?_
    simp
  | B :: B' :: bs, s, _ => by
    rw [absorbStates_cons, absorbAll_cons, map_bind, map_bind]
    refine bind_congr fun y ↦ ?_
    rw [← map_absorbStates_last π f d (B' :: bs) y (by simp), map_bind, map_eq_bind_pure_comp]
    refine bind_congr fun ys ↦ ?_
    simp

/-- The states after `i` zero blocks are the squeezing phase. -/
theorem map_absorbStates_zeroBlocks (π : KState → m KState) (d : KState) :
    ∀ (i : ℕ) (y : KState),
      (fun ys ↦ (List.range (i + 1)).map fun j ↦ ((y :: ys).getD j d).1.1) <$>
        absorbStates π y (List.replicate i zeroBlock) = squeezeB π i y
  | 0, y => by simp [squeezeB]
  | i + 1, y => by
    rw [List.replicate_succ, absorbStates_cons, absorb_zeroBlock, squeezeB, map_bind]
    refine bind_congr fun y' ↦ ?_
    rw [← map_absorbStates_zeroBlocks π d i y', map_bind, bind_map_left]
    refine bind_congr fun ys ↦ ?_
    rw [map_pure, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- **The squeezing phase is absorbing zero blocks**: the rates of the states from the end of the
blocks `bs` on, after `bs` and `i` zero blocks, are the squeezing phase after absorbing `bs`. -/
theorem map_absorbStates_append_zeroBlocks (π : KState → m KState) (d : KState) (i : ℕ) :
    ∀ (bs : List KBlock) (s : KState), bs ≠ [] →
      (fun ss ↦ (List.range (i + 1)).map fun j ↦ (ss.getD (bs.length - 1 + j) d).1.1) <$>
        absorbStates π s (bs ++ List.replicate i zeroBlock) = absorbAll π s bs >>= squeezeB π i
  | [], _, h => absurd rfl h
  | [B], s, _ => by
    rw [List.singleton_append, absorbStates_cons, absorbAll_cons, map_bind, bind_assoc]
    refine bind_congr fun y ↦ ?_
    rw [absorbAll_nil, pure_bind, ← map_absorbStates_zeroBlocks π d i y, map_bind,
      map_eq_bind_pure_comp]
    refine bind_congr fun ys ↦ ?_
    simp
  | B :: B' :: bs, s, _ => by
    rw [List.cons_append, absorbStates_cons, absorbAll_cons, map_bind, bind_assoc]
    refine bind_congr fun y ↦ ?_
    rw [← map_absorbStates_append_zeroBlocks π d i (B' :: bs) y (by simp), map_bind,
      map_eq_bind_pure_comp]
    refine bind_congr fun ys ↦ ?_
    rw [map_pure, Function.comp_apply]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    rw [List.length_cons, List.length_cons,
      show bs.length + 1 + 1 - 1 + j = (bs.length + 1 - 1 + j) + 1 by omega, List.getD_cons_succ]

/-- **Keccak-256 as the sponge**: the rate of the state after the padded input. -/
theorem spongeWith_xof_inl (π : KState → m KState) (msg : List UInt8) :
    xofHashWith π (.inl msg) =
      (fun s : KState ↦ [s.1.1]) <$> absorbAll π KState.zero (dualPad (.inl msg)) := by
  rw [xofHashWith, spongeWith, ← map_absorbStates_last π (fun s : KState ↦ [s.1.1]) KState.zero
    (dualPad (.inl msg)) KState.zero (dualPad_ne_nil _)]
  rfl

/-- **SHAKE256 read to `i + 1` blocks as the sponge**: absorb the padded input, then squeeze. -/
theorem spongeWith_xof_inr (π : KState → m KState) (msg : List UInt8) (i : ℕ) :
    xofHashWith π (.inr (msg, i)) =
      absorbAll π KState.zero (dualPad (.inr msg)) >>= squeezeB π i := by
  rw [xofHashWith, spongeWith, ← map_absorbStates_append_zeroBlocks π KState.zero i
    (dualPad (.inr msg)) KState.zero (dualPad_ne_nil _)]
  congr 1
  funext ss
  have hpos : 0 < (dualPad (.inr msg)).length := List.length_pos_iff.mpr (dualPad_ne_nil _)
  simp only [readOuts, xofPadding, xofOuts, List.map_map]
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, xofPad, List.length_append, List.length_replicate]
  rw [show (dualPad (.inr msg)).length + j - 1 = (dualPad (.inr msg)).length - 1 + j by omega]

end States

/-! ## A block and its two parts -/

@[simp] theorem RateBytes.digest_join (d : DigestBytes) (x : ExtBytes) :
    (RateBytes.join d x).digest = d := by
  refine Vector.ext fun i hi ↦ ?_
  simp [RateBytes.digest, RateBytes.join]

@[simp] theorem RateBytes.ext_join (d : DigestBytes) (x : ExtBytes) :
    (RateBytes.join d x).ext = x := by
  refine Vector.ext fun i hi ↦ ?_
  simp [RateBytes.ext, RateBytes.join]

@[simp] theorem RateBytes.join_digest_ext (w : RateBytes) : RateBytes.join w.digest w.ext = w := by
  refine Vector.ext fun i hi ↦ ?_
  simp only [RateBytes.join, RateBytes.digest, RateBytes.ext, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · congr 1; omega

/-- **A block is a digest and 104 more bytes.** -/
def RateBytes.splitEquiv : RateBytes ≃ DigestBytes × ExtBytes where
  toFun w := (w.digest, w.ext)
  invFun p := RateBytes.join p.1 p.2
  left_inv := RateBytes.join_digest_ext
  right_inv p := by simp

end leanSphincs.Transfer
end

end
