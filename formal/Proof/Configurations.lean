module

public import Proof.Scheme.VerificationCost
public import Proof.GraphView.HashCalls

@[expose] public section

/-! The sizes and the exact costs of the two keys (18-byte hashes, WOTS+C 36 × 16 with target sum 340, layers
22 + 6 + 6, FORS 18 × 9). The signature size and the cost of an accepted verification hold for every `Params`
of this shape; key generation is stated for `subtreeHeight` 21 and 34 (`keygen_h34_b21`, `keygen_h34_b34`). -/

open OracleComp

namespace leanSphincs.Cost

variable [Params]

open Concrete Completeness

attribute [local irreducible] Seeded.treeNode Seeded.treeNodes Seeded.spineNode Seeded.treeRoot chainWalk
set_option backward.isDefEq.respectTransparency false

def hashCallCost : SchemeHashSpec.Domain → Nat
  | .inl input => callCost input.length
  | .inr call => shakeCallCost call.1.length call.2

/-- The hash calls of the execution selected by an answer function of the two hashes. -/
def schemeTrace {α : Type} (f : QueryImpl SchemeHashSpec Id) (oa : OracleComp SchemeHashSpec α) :
    List SchemeHashSpec.Domain := ((simulateQ f.withLogging oa).run).2.map Sigma.fst

/-- The Keccak-f permutations of the hash calls of an execution, under an answer function of the two hashes. -/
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

theorem permutations_tweakableHash (f : QueryImpl SchemeHashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    permutations f (Concrete.tweakableHash parameter domain payload : OracleComp SchemeHashSpec Digest) =
      callCost (hashBytes + 22 + payload.length) := by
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

/-- A SHAKE256 derivation `P ‖ ADRS ‖ S` (`n + 54` bytes), read to `read`. -/
abbrev deriveCost (read : ShakeRead) : Nat := shakeCallCost (hashBytes + 54) read

/-- The hash of a WOTS+C public key over its `v` chain ends: `n + 22 + n v` bytes (688, 6 permutations). -/
abbrev leafHashCost : Nat := callCost (hashBytes + 22 + hashBytes * numChains)

/-- One one-time leaf of key generation: the SHAKE256 derivation of its chain starts, its
`v (w - 1)` chain steps and its leaf hash, `5 + 540 + 6 = 551` permutations. -/
def keygenLeafCost : Nat :=
  deriveCost .chains + numChains * (chainLength - 1) * stepCost + leafHashCost

def surrogatesPermutations (lay : Layer) : Nat :=
  if keptHeight lay < layerHeight lay then deriveCost .surrogates else 0

/-- Key generation: the key derivation, the surrogates, the leaves and nodes of the kept subtree, the spine. -/
def keygenPermutationCost : Nat :=
  deriveCost .keys + surrogatesPermutations topLayer + keygenLeafCost * 2 ^ keptHeight topLayer +
    (2 ^ keptHeight topLayer - 1) * nodeCost +
    (layerHeight topLayer - keptHeight topLayer) * nodeCost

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

theorem permutations_leafHash (f : QueryImpl SchemeHashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    permutations f (leafHash parameter lay tree leaf endpoints : OracleComp SchemeHashSpec Digest) =
      leafHashCost := by
  rw [leafHash, permutations_tweakableHash, leafPayload, digest_vector_length, Nat.mul_comm]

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

theorem permutations_treeNodes (f : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    permutations f (Seeded.treeNodes parameter lay tree seed level nodeIdx :
      OracleComp SchemeHashSpec (Digest × (Nat → Nat → Digest))) = keygenLeafCost * 2 ^ level + (2 ^ level - 1) * nodeCost := by
  induction level generalizing nodeIdx with
  | zero =>
      simp only [Seeded.treeNodes, permutations_bind, permutations_oneTimePublicKey,
        permutations_leafHash, permutations_pure, keygenLeafCost, pow_zero, Nat.mul_one, Nat.sub_self, Nat.zero_mul,
        Nat.add_zero]
  | succ level ih =>
      simp only [Seeded.treeNodes, permutations_bind, ih, permutations_tweakableHash,
        permutations_pure, nodePayload,
        List.length_append, bytesLE_length]
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ level = q + 1 :=
        ⟨2 ^ level - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
      rw [pow_succ, hq, show (q + 1) * 2 - 1 = 2 * q + 1 by omega, Nat.add_sub_cancel]
      ring

theorem permutations_surrogates (f : QueryImpl SchemeHashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (lay : Layer) :
    permutations f (Seeded.surrogates parameter seed lay : OracleComp SchemeHashSpec (Nat → Digest)) =
      surrogatesPermutations lay := by
  unfold Seeded.surrogates surrogatesPermutations
  split
  · simp only [permutations_bind, permutations_deriveSecrets, permutations_pure, Nat.add_zero]
  · rfl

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

/-- Key generation from any seed costs exactly `keygenPermutationCost` Keccak-f permutations. -/
theorem keygen_permutations (f : QueryImpl SchemeHashSpec Id) (seed : MasterSeed) :
    permutations f (Seeded.keygenFromSeed seed :
      OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey)) = keygenPermutationCost := by
  simp only [Seeded.keygenFromSeed, deriveKeys, permutations_bind, permutations_deriveSecrets,
    permutations_pure, Nat.add_zero, permutations_surrogates, permutations_treeNodes,
    permutations_spineNode, keygenPermutationCost]
  ring

end leanSphincs.Cost

namespace leanSphincs.Configurations

variable [Params]

open Concrete Cost

theorem bottomHeight_bounds : 5 ≤ bottomHeight ∧ bottomHeight ≤ totalHeight := by
  refine ⟨?_, bottomHeight_le⟩
  have := Params.lowerHeight_ge
  have := lowerHeight_le_max
  unfold bottomHeight layerHeight
  split <;> omega

/-- The number of digest calls is `c` when the digest bytes give `c` whatever the height of the bottom layer. -/
theorem digestCalls_of {h k a : Nat} (c : Nat) (hH : totalHeight = h) (hk : forsTrees = k)
    (ha : forsHeight = a)
    (hc : ∀ B, 5 ≤ B → B ≤ h → ((h - B + 7) / 8 + (B + 7) / 8 + (k * a + 7) / 8 + 31) / 32 = c) :
    digestCalls = c := by
  obtain ⟨h5, hle⟩ := bottomHeight_bounds
  unfold digestCalls digestBytes forsMessageBytes treeIndexBytes leafIndexBytes
  rw [hk, ha, hH] at *
  exact hc _ h5 hle

/-- With FORS trees of height 9: reads of 50, 648 and 9,216 bytes, that is 1, 5 and 68 blocks of 136 bytes. -/
theorem shake_h18 (ha : forsHeight = 9) :
    shakeBytes = 9216 ∧ shakeOutputBits = 8 * 9216 ∧
      ShakeRead.keys.bytes = 50 ∧ ShakeRead.chains.bytes = 648 ∧ ShakeRead.leaves.bytes = 9216 ∧
      ShakeRead.keys.blocks = 1 ∧ ShakeRead.chains.blocks = 5 ∧ ShakeRead.leaves.blocks = 68 := by
  simp only [shakeOutputBits, shakeBytes, ShakeRead.blocks, ShakeRead.bytes, hashBytes_eq,
    numChains_eq, ha]
  decide

/-- The verifier walks `36 · 15 - 340 = 200` chain steps per WOTS+C key. -/
theorem verifierChainSteps_of_340 : Completeness.verifierChainSteps = 200 := by
  rw [Completeness.verifierChainSteps, numChains_eq, chainLength_eq, targetSum_eq]

section h34

variable (hH : totalHeight = 34) (hd : numLayers = 3) (hk : forsTrees = 18) (ha : forsHeight = 9)
include hH hd hk ha

/-- A signature is 5,826 bytes: the randomizer, 18; the 18 FORS openings of 180; per layer the
counter and the 36 chain values, 652; the paths, `18 · 34 = 612`. -/
theorem size_h34 (signature : Signature) : (serializeSignature signature).length = 5826 := by
  rw [signature_size, hH, hd, hk, ha, numChains_eq, hashBytes_eq]

/-- An accepted verification costs 839 Keccak-f permutations, `1 + 18 · 10 + 3 + 3 · (1 + 200 + 6) + 34`: one
per hash but 3 for the FORS key (364 bytes) and 6 for a WOTS+C public key (688 bytes). -/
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

theorem keptHeight_layerHeight_h34 :
    keptHeight topLayer = subtreeHeight - 12 ∧ layerHeight topLayer = 22 := by
  refine ⟨?_, ?_⟩
  · rw [Completeness.keptHeight_top, Completeness.heightBelow_top, hd, hl]
  · rw [Completeness.layerHeight_top, maxLayerHeight, hd, hH, hl]

/-- Key generation keeping `2^c` leaves of the top layer (`c = subtreeHeight - 12`) costs `552 · 2^c + (22 - c)`
Keccak-f permutations, plus the SHAKE256 derivation of the `22 - c` surrogates (`18 (22 - c)` bytes) if `c < 22`. -/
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

/-- Key generation of a key keeping `2^c` leaves of its top layer makes `543 · 2^c + (22 - c)` hash
calls, and one more for the surrogates of a pruned top layer. A SHAKE256 call counts one. -/
theorem keygenHashCost_h34 :
    Security.Prefix.keygenHashCost =
      543 * 2 ^ (subtreeHeight - 12) + (22 - (subtreeHeight - 12)) +
        (if subtreeHeight - 12 < 22 then 1 else 0) := by
  obtain ⟨hk, hlt⟩ := keptHeight_layerHeight_h34 hH hd hl
  rw [Security.Prefix.keygenHashCost, Security.Prefix.leafCost, Security.Prefix.surrogatesCost, hk,
    hlt, numChains_eq, chainLength_eq]

/-- Key generation of the key that keeps all `2^22` leaves of the top layer (`subtreeHeight = 34`)
costs 2,315,255,808 Keccak-f permutations, `552 · 2^22`. -/
theorem keygen_h34_b34 (hb : subtreeHeight = 34) (f : QueryImpl SchemeHashSpec Id)
    (seed : MasterSeed) :
    permutations f (Seeded.keygenFromSeed seed :
      OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey)) = 2_315_255_808 := by
  rw [keygen_permutations, keygenPermutationCost_h34 hH hd hl, hb]
  norm_num

/-- Key generation of the key that keeps `2^9` leaves of the top layer costs 282,639 Keccak-f permutations,
`552 · 2^9 + 13 + 2` (the 13 surrogates: 234 bytes of one SHAKE256 call, 2 permutations). -/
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

/-- Key generation keeping all `2^22` leaves of the top layer makes 2,277,507,072 hash calls, `543 · 2^22`. -/
theorem keygenCalls_h34_b34 (hb : subtreeHeight = 34) (f : QueryImpl HashSpec Id)
    (seed : MasterSeed) :
    Security.Prefix.hashCalls f (Seeded.keygenFromSeed seed) = 2_277_507_072 := by
  rw [Security.Prefix.hashCalls_keygenFromSeed, keygenHashCost_h34 hH hd hl, hb]
  norm_num

/-- Key generation keeping `2^9` leaves of the top layer makes 278,030 hash calls, `543 · 2^9 + 13 + 1`. -/
theorem keygenCalls_h34_b21 (hb : subtreeHeight = 21) (f : QueryImpl HashSpec Id)
    (seed : MasterSeed) :
    Security.Prefix.hashCalls f (Seeded.keygenFromSeed seed) = 278_030 := by
  rw [Security.Prefix.hashCalls_keygenFromSeed, keygenHashCost_h34 hH hd hl, hb]
  norm_num

end keygenCalls34

end leanSphincs.Configurations
