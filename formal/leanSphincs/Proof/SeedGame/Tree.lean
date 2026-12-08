module

public import leanSphincs.Proof.Seed.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Proof of seed: the top layer as a function of its secrets

Key generation builds the root of the top layer from the seed's derivations (`Seeded.treeRoot`).
Under a fixed answer function `g` and a table of SHAKE256 answers, this file writes that root as a
plain function of `g` and of one 256-bit value per secret, whose first `n` bytes are the secret
(`rootVal`, `Secrets`, the material's shape `SeedModel.SecretOutputs`): a chain start is its part of
the SHAKE256 answer of its one-time key, a surrogate its part of the SHAKE256 answer of the
surrogates. It proves:

* `eval_keygenFromSeed`: key generation from a seed reads `P` from the SHAKE256 answer at `T || ADRS || S`, then the root
  of the secrets of the answers at `P || ADRS || S` under `P` (`secretsOf`);
* `rootVal_congr`: the root reads `g` only at tweakable inputs under `P`, never at a seed
  derivation, so two seeds with the same secrets under `g` get the same root;
* `rootVal_congr_truncate`: the root reads the first `n` bytes of each secret alone.
-/

open OracleComp

namespace leanSphincs.SeedGame.Tree

variable [Params]

open Concrete Completeness Seeded

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- A table of secrets: one 256-bit value per secret (a chain start, a FORS secret or a surrogate),
whose first `n` bytes are the secret. -/
abbrev Secrets := Security.SeedModel.SecretOutputs

/-- A hash value as a 256-bit value, its first `n` bytes. -/
def widen (value : Digest) : HashOutput := value.setWidth hashOutputBits

theorem truncateHash_widen (value : Digest) : truncateHash (widen value) = value := by
  apply BitVec.eq_of_toNat_eq
  rw [Security.SeedModel.truncateHash_toNat, widen, BitVec.toNat_setWidth]
  have h : digestBits ≤ hashOutputBits := digestBits_le_output
  have hlt := value.isLt
  have hle : 2 ^ digestBits ≤ 2 ^ hashOutputBits := Nat.pow_le_pow_right (by norm_num) h
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle), Nat.mod_eq_of_lt hlt]

/-- The secrets of a seed under `P`: the chain starts, the FORS secrets and the surrogates read
from the table of SHAKE256 answers `shake`. -/
def secretsOf (shake : HashInput → ShakeOutput) (parameter : PublicParameter)
    (seed : MasterSeed) : Secrets := fun position : Security.SeedModel.SecretPosition =>
  match position with
  | .inl (lay, tree, leaf, chain) =>
      widen (secretOf chain.val (shake (keygenHashInput parameter (.ots lay tree leaf) seed)))
  | .inr (.inl (index, κ, leaf)) =>
      widen (secretOf leaf.val (shake (keygenHashInput parameter (.fors index κ) seed)))
  | .inr (.inr level) =>
      widen (secretOf (surrogateSlot level.val) (shake (keygenHashInput parameter .surrogates seed)))

/-- One tweakable hash under `g`. -/
def th (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : Digest :=
  truncateHash (g (tweakableHashInput parameter domain payload))

/-- `steps` chain steps from position `start` (`chainWalk`). -/
def chainVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) : Nat → Nat → Digest → Digest
  | _, 0, value => value
  | start, steps + 1, value =>
      if hstep : start + steps < chainLength - 1 then
        th g parameter (.chain lay tree leaf chainIdx ⟨start + steps, hstep⟩)
          (bytesLE hashBytes (chainVal g parameter lay tree leaf chainIdx start steps value))
      else 0

/-- The one-time leaf of the secrets: the hash of the `v` chain ends. -/
def leafVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (secrets : Secrets) : Digest :=
  th g parameter (.leaf lay tree leaf) (leafPayload fun chainIdx =>
    chainVal g parameter lay tree leaf chainIdx 0 (chainLength - 1)
      (truncateHash (secrets (.inl (lay, tree, leaf, chainIdx)))))

/-- A node of the tree of the secrets (`Seeded.treeNode`). -/
def nodeVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) : Nat → Nat → Digest
  | 0, nodeIdx => leafVal g parameter lay tree (leafOfNat nodeIdx) secrets
  | level + 1, nodeIdx =>
      th g parameter (.node lay tree (level + 1) nodeIdx)
        (nodePayload (nodeVal g parameter lay tree secrets level (2 * nodeIdx))
          (nodeVal g parameter lay tree secrets level (2 * nodeIdx + 1)))

/-- A surrogate of the secrets (`Seeded.surrogates`). -/
def surVal (secrets : Secrets) (level : Nat) : Digest :=
  if hlevel : level < maxLayerHeight then truncateHash (secrets (.inr (.inr ⟨level, hlevel⟩))) else 0

/-- The spine of the secrets (`Seeded.spineNode`). -/
def spineVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) : Nat → Digest
  | 0 => nodeVal g parameter lay tree secrets (keptHeight lay) 0
  | steps + 1 =>
      let below := spineVal g parameter lay tree secrets steps
      let sibling := surVal secrets (keptHeight lay + steps)
      th g parameter (.node lay tree (keptHeight lay + steps + 1) 0) (nodePayload below sibling)

/-- The root of the top layer of the secrets under `P`. -/
def rootVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (secrets : Secrets) : Digest :=
  spineVal g parameter topLayer rootTree secrets (layerHeight topLayer - keptHeight topLayer)

/-! ### Key generation is `rootVal` of the seed's secrets -/

theorem walk_eq (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (start steps : Nat)
    (value : Digest) :
    walk g parameter lay tree leaf chainIdx start steps value =
      chainVal g parameter lay tree leaf chainIdx start steps value := by
  induction steps with
  | zero => simp [walk, chainWalk, chainVal]
  | succ steps ih =>
      simp only [walk] at ih ⊢
      rw [chainWalk, evalWithAnswerFn_bind, ih, chainVal]
      split
      · simp [th]
      · simp

section Table

variable [ShakeTable]

theorem eval_leaf (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    evalWithAnswerFn g (do
        let endpoints ← oneTimePublicKey parameter lay tree leaf seed
        leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) =
      leafVal g parameter lay tree leaf (secretsOf ShakeTable.fn parameter seed) := by
  rw [evalWithAnswerFn_bind, eval_oneTimePublicKey]
  have hends : otsEndpoint g parameter lay tree leaf seed = fun chainIdx =>
      chainVal g parameter lay tree leaf chainIdx 0 (chainLength - 1)
        (truncateHash (secretsOf ShakeTable.fn parameter seed (.inl (lay, tree, leaf, chainIdx)))) := by
    funext chainIdx
    rw [otsEndpoint, walk_eq, otsSecret_eq, secretsOf, truncateHash_widen]
  simp only [leafHash, eval_tweakableHash, leafVal, th, hends]

theorem eval_treeNode (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    evalWithAnswerFn g (treeNode parameter lay tree seed level nodeIdx : OracleComp HashSpec Digest) =
      nodeVal g parameter lay tree (secretsOf ShakeTable.fn parameter seed) level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero =>
      rw [treeNode, nodeVal]
      exact eval_leaf g parameter lay tree _ seed
  | succ level ih =>
      rw [treeNode, nodeVal]
      simp only [evalWithAnswerFn_bind, ih, eval_tweakableHash, th]

/-- A surrogate of the secrets of the seed is the surrogate that the seed derives. -/
theorem surVal_secretsOf (parameter : PublicParameter) (seed : MasterSeed) {level : Nat}
    (hlevel : level < maxLayerHeight) :
    surVal (secretsOf ShakeTable.fn parameter seed) level = surrogateValue parameter seed level := by
  unfold surVal
  rw [dite_eq_left hlevel]
  simp only [secretsOf, truncateHash_widen, surrogateValue]

theorem eval_spineNode (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (seed : MasterSeed) (steps : Nat)
    (hsteps : keptHeight lay + steps ≤ maxLayerHeight) :
    evalWithAnswerFn g (spineNode parameter lay tree (surrogateValue parameter seed)
        (node g parameter lay tree seed (keptHeight lay) 0) steps : OracleComp HashSpec Digest) =
      spineVal g parameter lay tree (secretsOf ShakeTable.fn parameter seed) steps := by
  induction steps with
  | zero =>
      rw [spineNode, spineVal, evalWithAnswerFn_pure]
      exact eval_treeNode g parameter lay tree seed _ _
  | succ steps ih =>
      rw [spineNode, spineVal]
      simp only [evalWithAnswerFn_bind, ih (by omega), surVal_secretsOf parameter seed
        (show keptHeight lay + steps < maxLayerHeight by omega)]
      simp [th]

theorem eval_treeRoot (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) :
    evalWithAnswerFn g (treeRoot parameter topLayer rootTree seed : OracleComp HashSpec Digest) =
      rootVal g parameter (secretsOf ShakeTable.fn parameter seed) := by
  have hb := keptHeight_le topLayer
  have hl := layerHeight_le topLayer
  rw [Completeness.eval_treeRoot_spine]
  exact eval_spineNode g parameter topLayer rootTree seed _ (by omega)

/-- Key generation from a seed: `P` from the table's answer at the key derivation `T || ADRS || S`,
then the root of its secrets under `P`. -/
theorem eval_keygenFromSeed (g : QueryImpl HashSpec Id) (seed : MasterSeed) :
    (evalWithAnswerFn g (keygenFromSeed seed :
        OracleComp HashSpec (PublicKey × Seeded.SecretKey))).1 =
      ⟨rootVal g (keyParameter (ShakeTable.fn (keygenHashInput keyTag .keys seed)))
        (secretsOf ShakeTable.fn (keyParameter (ShakeTable.fn (keygenHashInput keyTag .keys seed))) seed),
        keyParameter (ShakeTable.fn (keygenHashInput keyTag .keys seed))⟩ := by
  simp only [keygenFromSeed, evalWithAnswerFn_bind, eval_deriveKeys, keyParameter_shakePrefix,
    eval_treeRoot, evalWithAnswerFn_pure]

end Table

/-! ### The root reads only tweakable inputs -/

/-- `g` and `g'` agree on every tweakable input under `P`. -/
def TweakAgree (g g' : QueryImpl HashSpec Id) (parameter : PublicParameter) : Prop :=
  ∀ domain payload, g (tweakableHashInput parameter domain payload) =
    g' (tweakableHashInput parameter domain payload)

theorem chainVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (start steps : Nat) (value : Digest) :
    chainVal g parameter lay tree leaf chainIdx start steps value =
      chainVal g' parameter lay tree leaf chainIdx start steps value := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      unfold TweakAgree at h
      rw [chainVal, chainVal, ih]
      simp only [th, h]

theorem leafVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (secrets : Secrets) :
    leafVal g parameter lay tree leaf secrets = leafVal g' parameter lay tree leaf secrets := by
  have hc : ∀ chainIdx, chainVal g parameter lay tree leaf chainIdx 0 (chainLength - 1)
      (truncateHash (secrets (.inl (lay, tree, leaf, chainIdx)))) = chainVal g' parameter lay tree leaf chainIdx 0
        (chainLength - 1) (truncateHash (secrets (.inl (lay, tree, leaf, chainIdx)))) :=
    fun chainIdx => chainVal_congr h _ _ _ _ _ _ _
  unfold TweakAgree at h
  rw [leafVal, leafVal, funext hc]
  simp only [th, h]

theorem nodeVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (lay : Layer) (tree : TreeIndex) (secrets : Secrets)
    (level nodeIdx : Nat) :
    nodeVal g parameter lay tree secrets level nodeIdx =
      nodeVal g' parameter lay tree secrets level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => exact leafVal_congr h _ _ _ _
  | succ level ih =>
      unfold TweakAgree at h
      rw [nodeVal, nodeVal, ih, ih]
      simp only [th, h]

theorem spineVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (lay : Layer) (tree : TreeIndex) (secrets : Secrets)
    (steps : Nat) :
    spineVal g parameter lay tree secrets steps = spineVal g' parameter lay tree secrets steps := by
  induction steps with
  | zero => exact nodeVal_congr h _ _ _ _ _
  | succ steps ih =>
      unfold TweakAgree at h
      rw [spineVal, spineVal, ih]
      simp only [th, h]

theorem rootVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (secrets : Secrets) :
    rootVal g parameter secrets = rootVal g' parameter secrets :=
  spineVal_congr h _ _ _ _

/-! ### The root reads the first `n` bytes of each secret -/

section Truncate

variable (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
  {secrets secrets' : Secrets} (h : ∀ slot, truncateHash (secrets slot) = truncateHash (secrets' slot))
include h

theorem leafVal_congr_truncate (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    leafVal g parameter lay tree leaf secrets = leafVal g parameter lay tree leaf secrets' := by
  simp only [leafVal, h]

theorem nodeVal_congr_truncate (lay : Layer) (tree : TreeIndex) (level nodeIdx : Nat) :
    nodeVal g parameter lay tree secrets level nodeIdx = nodeVal g parameter lay tree secrets' level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => exact leafVal_congr_truncate g parameter h _ _ _
  | succ level ih => rw [nodeVal, nodeVal, ih, ih]

theorem surVal_congr_truncate (level : Nat) : surVal secrets level = surVal secrets' level := by
  unfold surVal
  split <;> simp only [h]

theorem spineVal_congr_truncate (lay : Layer) (tree : TreeIndex) (steps : Nat) :
    spineVal g parameter lay tree secrets steps = spineVal g parameter lay tree secrets' steps := by
  induction steps with
  | zero => exact nodeVal_congr_truncate g parameter h _ _ _ _
  | succ steps ih =>
      rw [spineVal, spineVal, ih, surVal_congr_truncate h]

theorem rootVal_congr_truncate : rootVal g parameter secrets = rootVal g parameter secrets' :=
  spineVal_congr_truncate g parameter h _ _ _

end Truncate

end leanSphincs.SeedGame.Tree
