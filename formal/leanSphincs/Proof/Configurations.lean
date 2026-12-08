module

public import leanSphincs.Proof.Scheme.VerificationCost
public import leanSphincs.Proof.GraphView.HashCalls

@[expose] public section

/-! **The key: signature size, verification cost and key-generation cost.** Hash values of 18 bytes
(`hashBytes = 18`), WOTS+C of 36 chains of length 16 with the target sum 340, a hypertree of three
layers of heights 22, 6 and 6 (`totalHeight = 34`, `numLayers = 3`, `lowerHeight = 6`) and FORS of 18
trees of height 9. The hash is Keccak-256; the signer's secrets are derived with SHAKE256, one call
per WOTS+C key, per FORS tree and for the surrogates, read to the bytes of its secrets (`shake_h18`).

The size of a signature and the Keccak-f permutations of an accepted verification depend only on the
hash size, the code, the height, the number of layers and FORS (`Layout.signature_size`,
`Cost.verification_compressions`): the two theorems below hold for every `Params` of this shape,
whatever its kept subtree and signature limit, so for the two keys of
`Statements/Security.lean`. Key generation does not depend on FORS: its cost (`Cost.keygen_permutations`) is stated
for the kept subtrees of the two keys, `2^9` and `2^22` leaves of the top layer (`keygen_h34_b21`,
`keygen_h34_b34`; `b = subtreeHeight` counts the index bits, 12 more). -/

open OracleComp

/-! ### Key generation in Keccak-f permutations

The Keccak-f permutations (`Cost.permutations`) of key generation from a seed, on any answer function
of the two hashes of the scheme (`SchemeHashSpec`: Keccak-256, and SHAKE256 read to a length). A
Keccak-256 call of `x` costs `⌊|x| / 136⌋ + 1` (`callCost`); a SHAKE256 call of `x` read to `L` bytes
costs that and one more per block of 136 bytes read after the first (`shakeCallCost`): its input
`P || ADRS || S` has `n + 64` bytes (82 for the key: one permutation), so the key derivation costs 1,
the chain starts of a WOTS+C key 5 (648 bytes) and the surrogates of the key that keeps `2^9` leaves 2
(234 bytes). Key generation makes, in this order: the key derivation of `P` and `SK.prf`; the
derivation of the surrogates, when the top layer is pruned; the `2^k` one-time leaves of the kept
subtree of the top layer (`k = keptHeight topLayer`), each one SHAKE256 derivation, `v (2^w - 1)` chain
steps and the leaf hash of `n + 32 + n v` bytes; the `2^k - 1` nodes of that subtree; and a node per
level of the spine above it:
`KEYS + SURROGATES + 2^k LEAF + (2^k - 1) NODE + (t - k) NODE`, `t` the height of the top layer. -/

namespace leanSphincs.Cost

variable [Params]

open Concrete Completeness

attribute [local irreducible] Seeded.treeNode Seeded.spineNode Seeded.treeRoot chainWalk
set_option backward.isDefEq.respectTransparency false

/-- The Keccak-f permutations of a hash call of the scheme: a Keccak-256 call of `x`,
`⌊|x| / 136⌋ + 1`; a SHAKE256 call of `x` read to `read`, that and one more per further block of 136
bytes read. -/
def hashCallCost : SchemeHashSpec.Domain → Nat
  | .inl input => callCost input.length
  | .inr call => shakeCallCost call.1.length call.2

/-- The hash calls of the execution selected by an answer function of the two hashes. -/
def schemeTrace {α : Type} (f : QueryImpl SchemeHashSpec Id) (oa : OracleComp SchemeHashSpec α) :
    List SchemeHashSpec.Domain := ((simulateQ f.withLogging oa).run).2.map Sigma.fst

/-- **The Keccak-f permutations of an execution of the scheme**: those of its hash calls, Keccak-256
and SHAKE256, on the execution selected by an answer function of both. -/
def permutations {α : Type} (f : QueryImpl SchemeHashSpec Id) (oa : OracleComp SchemeHashSpec α) :
    Nat := ((schemeTrace f oa).map hashCallCost).sum

@[simp] theorem schemeTrace_pure {α : Type} (f : QueryImpl SchemeHashSpec Id) (x : α) :
    schemeTrace f (pure x) = [] := rfl

@[simp] theorem schemeTrace_query_bind {α : Type} (f : QueryImpl SchemeHashSpec Id)
    (call : SchemeHashSpec.Domain) (next : SchemeHashSpec.Range call → OracleComp SchemeHashSpec α) :
    schemeTrace f (liftM (SchemeHashSpec.query call) >>= next) =
      call :: schemeTrace f (next (f call)) := by
  simp [schemeTrace]
  rfl

theorem schemeTrace_bind {α β : Type} (f : QueryImpl SchemeHashSpec Id)
    (oa : OracleComp SchemeHashSpec α) (next : α → OracleComp SchemeHashSpec β) :
    schemeTrace f (oa >>= next) = schemeTrace f oa ++
      schemeTrace f (next (evalWithAnswerFn f oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind call rest ih =>
      rw [bind_assoc, schemeTrace_query_bind, schemeTrace_query_bind, ih,
        evalWithAnswerFn_bind,
        show evalWithAnswerFn f (liftM (SchemeHashSpec.query call)) = f call from
          simulateQ_spec_query f call, List.cons_append]

@[simp] theorem permutations_pure {α : Type} (f : QueryImpl SchemeHashSpec Id) (x : α) :
    permutations f (pure x) = 0 := rfl

theorem permutations_bind {α β : Type} (f : QueryImpl SchemeHashSpec Id)
    (oa : OracleComp SchemeHashSpec α) (next : α → OracleComp SchemeHashSpec β) :
    permutations f (oa >>= next) = permutations f oa +
      permutations f (next (evalWithAnswerFn f oa)) := by
  simp [permutations, schemeTrace_bind]

/-- One hash call costs its permutations. -/
theorem permutations_query (f : QueryImpl SchemeHashSpec Id) (call : SchemeHashSpec.Domain) :
    permutations f (liftM (SchemeHashSpec.query call) : OracleComp SchemeHashSpec _) =
      hashCallCost call := by
  have h := schemeTrace_query_bind f call pure
  rw [bind_pure, schemeTrace_pure] at h
  simp [permutations, h]

@[simp] theorem permutations_oracleHash (f : QueryImpl SchemeHashSpec Id) (input : HashInput) :
    permutations f (oracleHash input : OracleComp SchemeHashSpec HashOutput) =
      callCost input.length :=
  permutations_query f (.inl input)

/-- A tweakable hash: the `n + 32` bytes of `P` and the address, then the payload. -/
theorem permutations_tweakableHash (f : QueryImpl SchemeHashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    permutations f (Concrete.tweakableHash parameter domain payload : OracleComp SchemeHashSpec Digest) =
      callCost (hashBytes + 32 + payload.length) := by
  rw [Concrete.tweakableHash, permutations_bind, permutations_oracleHash,
    permutations_pure, Nat.add_zero, tweakableHashInput_length]

theorem permutations_sequenceFin {α : Type} {n : Nat} (f : QueryImpl SchemeHashSpec Id)
    (computation : Fin n → OracleComp SchemeHashSpec α) :
    permutations f (sequenceFin computation) = ∑ i : Fin n, permutations f (computation i) := by
  induction n with
  | zero => simp [sequenceFin]
  | succ n ih =>
      rw [sequenceFin, permutations_bind]
      simp only [permutations_bind, permutations_pure, Nat.add_zero, ih, Fin.sum_univ_succ]

theorem permutations_chainWalk (f : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainLength - 1) :
    permutations f (chainWalk parameter lay tree leaf chain start steps value :
      OracleComp SchemeHashSpec Digest) = steps * stepCost := by
  induction steps with
  | zero => simp [chainWalk]
  | succ steps ih =>
      rw [chainWalk, permutations_bind, dite_eq_left (by omega),
        permutations_tweakableHash, bytesLE_length, ih (by omega), Nat.succ_mul]

/-- A derivation with an address, `P || ADRS || S` (`n + 64` bytes), read to `read`: for the key 82
bytes, one permutation, and one more per block of 136 bytes read after the first. -/
abbrev deriveCost (read : ShakeRead) : Nat := shakeCallCost (hashBytes + 64) read

/-- The hash of a one-time leaf, its `v` chain ends: `n + 32 + n v` bytes (698 for the key: 6
permutations). -/
abbrev leafHashCost : Nat := callCost (hashBytes + 32 + hashBytes * numChains)

/-- One one-time leaf of key generation: the SHAKE256 derivation of its chain starts, its
`v (2^w - 1)` chain steps and its leaf hash. For the key `5 + 540 + 6 = 551` permutations (`leaf` of
the parameter search's cost model). -/
def keygenLeafCost : Nat :=
  deriveCost .chains + numChains * (chainLength - 1) * stepCost + leafHashCost

/-- The derivation of the surrogates of a layer: one SHAKE256 call for a pruned layer, none for a
whole one. -/
def surrogatesPermutations (lay : Layer) : Nat :=
  if keptHeight lay < layerHeight lay then deriveCost .surrogates else 0

/-- The Keccak-f permutations of key generation: the key derivation (`P` and `SK.prf`, one SHAKE256
call), the derivation of the surrogates (one SHAKE256 call, when the top layer is pruned), the `2^k`
leaves and `2^k - 1` nodes of the kept subtree, then a node per level of the spine. -/
def keygenPermutationCost : Nat :=
  deriveCost .keys + surrogatesPermutations topLayer + keygenLeafCost * 2 ^ keptHeight topLayer +
    (2 ^ keptHeight topLayer - 1) * nodeCost +
    (layerHeight topLayer - keptHeight topLayer) * nodeCost

/-- A SHAKE256 derivation of secrets: its input, `n + 64` bytes, read to `read`. -/
theorem permutations_deriveSecrets (f : QueryImpl SchemeHashSpec Id) (read : ShakeRead)
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    permutations f (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      deriveCost read := by
  have h := permutations_query f (.inr (keygenHashInput parameter domain seed, read))
  rw [hashCallCost, Security.keygenHashInput_length'] at h
  exact h

theorem permutations_otsSecrets (f : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    permutations f (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp SchemeHashSpec (ChainIndex → Digest)) = deriveCost .chains := by
  simp only [Seeded.otsSecrets, permutations_bind, permutations_deriveSecrets, permutations_pure,
    Nat.add_zero]

theorem permutations_oneTimePublicKey (f : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    permutations f (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp SchemeHashSpec (ChainIndex → Digest)) =
      deriveCost .chains + numChains * (chainLength - 1) * stepCost := by
  simp only [Seeded.oneTimePublicKey, permutations_bind, permutations_otsSecrets,
    permutations_sequenceFin]
  have walk (chain : ChainIndex) (value : Digest) :
      permutations f (chainWalk parameter lay tree leaf chain 0 (chainLength - 1) value :
        OracleComp SchemeHashSpec Digest) = (chainLength - 1) * stepCost :=
    permutations_chainWalk f parameter lay tree leaf chain 0 (chainLength - 1) value (by omega)
  simp only [walk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]

/-- A one-time leaf hashes its `v` chain ends: `n + 32 + n v = 698` bytes. -/
theorem permutations_leafHash (f : QueryImpl SchemeHashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    permutations f (leafHash parameter lay tree leaf endpoints : OracleComp SchemeHashSpec Digest) =
      leafHashCost := by
  rw [leafHash, permutations_tweakableHash, leafPayload, digest_vector_length, Nat.mul_comm]

/-- A node at level `level` of a tree: `2^level` one-time leaves and `2^level - 1` nodes. -/
theorem permutations_treeNode (f : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    permutations f (Seeded.treeNode parameter lay tree seed level nodeIdx :
      OracleComp SchemeHashSpec Digest) = keygenLeafCost * 2 ^ level + (2 ^ level - 1) * nodeCost := by
  induction level generalizing nodeIdx with
  | zero =>
      simp only [Seeded.treeNode, permutations_bind, permutations_oneTimePublicKey,
        permutations_leafHash, keygenLeafCost, pow_zero, Nat.mul_one, Nat.sub_self, Nat.zero_mul,
        Nat.add_zero]
  | succ level ih =>
      simp only [Seeded.treeNode, permutations_bind, ih, permutations_tweakableHash, nodePayload,
        List.length_append, bytesLE_length]
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ level = q + 1 :=
        ⟨2 ^ level - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
      rw [pow_succ, hq, show (q + 1) * 2 - 1 = 2 * q + 1 by omega, Nat.add_sub_cancel]
      ring

/-- The surrogates of a layer: one SHAKE256 derivation for a pruned layer. -/
theorem permutations_surrogates (f : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (lay : Layer) :
    permutations f (Seeded.surrogates parameter seed lay : OracleComp SchemeHashSpec (Nat → Digest)) =
      surrogatesPermutations lay := by
  unfold Seeded.surrogates surrogatesPermutations
  split
  · simp only [permutations_bind, permutations_deriveSecrets, permutations_pure, Nat.add_zero]
  · rfl

/-- The spine above the kept part of a layer: a node per step. -/
theorem permutations_spineNode (f : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (sibling : Nat → Digest) (keptRoot : Digest) (steps : Nat) :
    permutations f (Seeded.spineNode parameter lay tree sibling keptRoot steps :
      OracleComp SchemeHashSpec Digest) = steps * nodeCost := by
  induction steps with
  | zero => simp only [Seeded.spineNode, permutations_pure, Nat.zero_mul]
  | succ steps ih =>
      rw [Seeded.spineNode, permutations_bind, ih, permutations_tweakableHash]
      simp only [nodePayload, List.length_append, bytesLE_length]
      ring

/-- **Key-generation cost.** Key generation from any seed costs exactly `keygenPermutationCost`
Keccak-f permutations, on any answer function of the two hashes. -/
theorem keygen_permutations (f : QueryImpl SchemeHashSpec Id) (seed : MasterSeed) :
    permutations f (Seeded.keygenFromSeed seed :
      OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey)) = keygenPermutationCost := by
  simp only [Seeded.keygenFromSeed, deriveKeys, permutations_bind, permutations_deriveSecrets,
    permutations_pure, Nat.add_zero]
  rw [Seeded.treeRoot]
  simp only [permutations_bind, permutations_surrogates, permutations_treeNode,
    permutations_spineNode, keygenPermutationCost]
  ring

end leanSphincs.Cost

namespace leanSphincs.Configurations

variable [Params]

open Concrete Cost

/-- The bottom layer is a layer: at least 5 and at most `h` high. -/
theorem bottomHeight_bounds : 5 ≤ bottomHeight ∧ bottomHeight ≤ totalHeight := by
  refine ⟨?_, bottomHeight_le⟩
  have := Params.lowerHeight_ge
  have := lowerHeight_le_max
  unfold bottomHeight layerHeight
  split <;> omega

/-- The digest calls of a configuration: its `DIGEST_BYTES` fixes them whatever the height of the
bottom layer. -/
theorem digestCalls_of {h k a : Nat} (c : Nat) (hH : totalHeight = h) (hk : forsTrees = k)
    (ha : forsHeight = a)
    (hc : ∀ B, 5 ≤ B → B ≤ h → ((h - B + 7) / 8 + (B + 7) / 8 + (k * a + 7) / 8 + 31) / 32 = c) :
    digestCalls = c := by
  obtain ⟨h5, hle⟩ := bottomHeight_bounds
  unfold digestCalls digestBytes forsMessageBytes treeIndexBytes leafIndexBytes
  rw [hk, ha, hH] at *
  exact hc _ h5 hle

/-- With FORS trees of height 9 an answer of the SHAKE256 oracle has 9,216 bytes, the longest read:
the key derivation is read to 50 bytes, the chain starts of a WOTS+C key to 648 and the secrets of a
FORS tree to 9,216, that is 1, 5 and 68 blocks of 136 bytes. -/
theorem shake_h18 (ha : forsHeight = 9) :
    shakeBytes = 9216 ∧ shakeOutputBits = 8 * 9216 ∧
      ShakeRead.keys.bytes = 50 ∧ ShakeRead.chains.bytes = 648 ∧ ShakeRead.leaves.bytes = 9216 ∧
      ShakeRead.keys.blocks = 1 ∧ ShakeRead.chains.blocks = 5 ∧ ShakeRead.leaves.blocks = 68 := by
  simp only [shakeOutputBits, shakeBytes, ShakeRead.blocks, ShakeRead.bytes, hashBytes_eq,
    numChains_eq, ha]
  decide

/-- The verifier of the code of 36 chains of length 16 with the target sum 340 walks
`36 · 15 - 340 = 200` chain steps per key. -/
theorem verifierChainSteps_of_340 : Completeness.verifierChainSteps = 200 := by
  rw [Completeness.verifierChainSteps, numChains_eq, chainLength_eq, targetSum_eq]

section h34

variable (hH : totalHeight = 34) (hd : numLayers = 3) (hk : forsTrees = 18) (ha : forsHeight = 9)
include hH hd hk ha

/-- Signature size: 5,826 bytes (the randomizer, 18; the 18 FORS openings of 180; per layer the
counter and the 36 chain values, 652; the paths, `18 · 34 = 612`). -/
theorem size_h34 (signature : Signature) : (serializeSignature signature).length = 5826 := by
  rw [signature_size, hH, hd, hk, ha, numChains_eq, hashBytes_eq]

/-- Verification cost: an accepted signature costs 839 Keccak-f permutations. The digest is 26
bytes, one call: 5 of index (4 of the bottom tree, 1 of its leaf) and 21 of FORS leaves. Every hash
is one permutation but the `T_k` of the 18 roots (374 bytes, 3) and the one-time leaves (698
bytes, 6 each): `1 + 18 · 10 + 3 + 3 · (1 + 200 + 6) + 34 = 839`. -/
theorem keccak256_h34 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 839 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_340, numChains_eq]
  simp only [stepCost, nodeCost, hashBytes_eq]
  rfl

end h34

section keygen34

variable (hH : totalHeight = 34) (hd : numLayers = 3) (hl : lowerHeight = 6)
include hH hd hl

/-- With three layers of heights 22, 6 and 6 the top layer has height 22, and its kept part the
subtree of height `b - 12`, `b = subtreeHeight` counting the index bits. -/
theorem keptHeight_layerHeight_h34 :
    keptHeight topLayer = subtreeHeight - 12 ∧ layerHeight topLayer = 22 := by
  refine ⟨?_, ?_⟩
  · rw [Completeness.keptHeight_top, Completeness.heightBelow_top, hd, hl]
  · rw [Completeness.layerHeight_top, maxLayerHeight, hd, hH, hl]

/-- Key generation of a key keeping `2^c` leaves of its top layer (`c = b - 12`) costs
`552 · 2^c + (22 - c)` Keccak-f permutations and those of the surrogates' derivation: the key
derivation (1), `2^c` leaves of 551 (the SHAKE256 derivation of the chain starts, 5; 540 chain steps;
the leaf hash of 698 bytes, 6 permutations), `2^c - 1` nodes of 1 and `22 - c` nodes of the spine of 1;
for a pruned top layer (`c < 22`) the SHAKE256 derivation of its `22 - c` surrogates, read to
`18 (22 - c)` bytes. The layers below the top are not built by key generation. -/
theorem keygenPermutationCost_h34 :
    keygenPermutationCost =
      552 * 2 ^ (subtreeHeight - 12) + (22 - (subtreeHeight - 12)) +
        (if subtreeHeight - 12 < 22 then (18 * (34 - subtreeHeight) - 1) / 136 + 1 else 0) := by
  obtain ⟨hk, hlt⟩ := keptHeight_layerHeight_h34 hH hd hl
  have hp : 1 ≤ 2 ^ (subtreeHeight - 12) := Nat.one_le_two_pow
  rw [keygenPermutationCost, keygenLeafCost, surrogatesPermutations, hk, hlt]
  simp only [deriveCost, shakeCallCost, ShakeRead.blocks, ShakeRead.bytes, leafHashCost, stepCost,
    nodeCost, callCost, hashBytes_eq, numChains_eq, chainLength_eq, hH]
  generalize 2 ^ (subtreeHeight - 12) = p at *
  split <;> norm_num <;> omega

/-- Key generation of a key keeping `2^c` leaves of its top layer makes
`543 · 2^c + (22 - c)` hash calls, and one more for the surrogates of a pruned top layer (`c < 22`)
(`Prefix.hashCalls_keygenFromSeed`, a SHAKE256 call counting one): `2^c + 1` or `2^c + 2` SHAKE256
calls, the rest Keccak-256. -/
theorem keygenHashCost_h34 :
    Security.Prefix.keygenHashCost =
      543 * 2 ^ (subtreeHeight - 12) + (22 - (subtreeHeight - 12)) +
        (if subtreeHeight - 12 < 22 then 1 else 0) := by
  obtain ⟨hk, hlt⟩ := keptHeight_layerHeight_h34 hH hd hl
  rw [Security.Prefix.keygenHashCost, Security.Prefix.leafCost, Security.Prefix.surrogatesCost, hk,
    hlt, numChains_eq, chainLength_eq]

/-- Key generation of the key that keeps all `2^22` leaves of the top layer
(`b = 34`): 2,315,255,808 Keccak-f permutations, `552 · 2^22` (no surrogate). -/
theorem keygen_h34_b34 (hb : subtreeHeight = 34) (f : QueryImpl SchemeHashSpec Id)
    (seed : MasterSeed) :
    permutations f (Seeded.keygenFromSeed seed :
      OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey)) = 2_315_255_808 := by
  rw [keygen_permutations, keygenPermutationCost_h34 hH hd hl, hb]
  norm_num

/-- Key generation of the key that keeps `2^9` leaves of the top layer (`b = 21`):
282,639 Keccak-f permutations, `552 · 2^9 + 13 + 2` (the 13 surrogates are 234 bytes of one SHAKE256
call, 2 permutations). -/
theorem keygen_h34_b21 (hb : subtreeHeight = 21) (f : QueryImpl SchemeHashSpec Id)
    (seed : MasterSeed) :
    permutations f (Seeded.keygenFromSeed seed :
      OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey)) = 282_639 := by
  rw [keygen_permutations, keygenPermutationCost_h34 hH hd hl, hb]
  norm_num

end keygen34

section keygenCalls34

variable [ShakeTable] (hH : totalHeight = 34) (hd : numLayers = 3) (hl : lowerHeight = 6)
include hH hd hl

/-- Key generation of the key that keeps all `2^22` leaves of the top layer in hash calls:
2,277,507,072, `543 · 2^22` (`2^22 + 1` SHAKE256 calls, the rest Keccak-256). -/
theorem keygenCalls_h34_b34 (hb : subtreeHeight = 34) (f : QueryImpl HashSpec Id)
    (seed : MasterSeed) :
    Security.Prefix.hashCalls f (Seeded.keygenFromSeed seed) = 2_277_507_072 := by
  rw [Security.Prefix.hashCalls_keygenFromSeed, keygenHashCost_h34 hH hd hl, hb]
  norm_num

/-- Key generation of the key that keeps `2^9` leaves of the top layer in hash calls: 278,030,
`543 · 2^9 + 13 + 1` (`2^9 + 2` SHAKE256 calls, the rest Keccak-256). -/
theorem keygenCalls_h34_b21 (hb : subtreeHeight = 21) (f : QueryImpl HashSpec Id)
    (seed : MasterSeed) :
    Security.Prefix.hashCalls f (Seeded.keygenFromSeed seed) = 278_030 := by
  rw [Security.Prefix.hashCalls_keygenFromSeed, keygenHashCost_h34 hH hd hl, hb]
  norm_num

end keygenCalls34

end leanSphincs.Configurations
