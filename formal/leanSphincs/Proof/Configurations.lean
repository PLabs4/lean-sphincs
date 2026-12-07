module

public import leanSphincs.Proof.Scheme.VerificationCost
public import leanSphincs.Proof.GraphView.HashCalls

@[expose] public section

/-! **The key: signature size, verification cost and key-generation cost.** Hash values of 18 bytes
(`hashBytes = 18`), WOTS+C of 36 chains of length 16 with the target sum 340, a hypertree of three
layers of heights 22, 6 and 6 (`totalHeight = 34`, `numLayers = 3`, `lowerHeight = 6`) and FORS of 18
trees of height 9. The hash is Keccak-256; the signer's secrets are derived with SHAKE256, seven per
call (`shake_h18`).

The size of a signature and the Keccak-f permutations of an accepted verification depend only on the
hash size, the code, the height, the number of layers and FORS (`Layout.signature_size`,
`Cost.verification_compressions`): the two theorems below hold for every `Params` of this shape,
whatever its kept subtree and signature limit, so for the hardware wallet's and the bots' keys of
`Statements/Security.lean`. Key generation does not depend on FORS: its cost (`Cost.keygen_compressions`) is stated
for the kept subtrees of the two keys, `2^9` and `2^22` leaves of the top layer (`keygen_h34_b21`,
`keygen_h34_b34`; `b = subtreeHeight` counts the index bits, 12 more). -/

open OracleComp

/-! ### Key generation in Keccak-f permutations

The Keccak-f permutations (`Cost.compressions`) of key generation from a seed, on any answer
function, in the one-oracle world of the proofs (`Scheme/Table.lean`), where a SHAKE256 call is one
Keccak-256 query on the same input: it is counted by its input, `P || ADRS || S`, `n + 64` bytes (84
for the key: one permutation, and the `s n = 126` bytes read from it fit the rate of 136 bytes,
`shakeOutputBits_le`). Key generation makes, in this order: the two derivations from the seed `P` and
`SK.prf` (`tag || S || 0/1`, 44 bytes); the `2^k` one-time leaves of the kept subtree of the top
layer (`k = keptHeight topLayer`), each `⌈v / s⌉` SHAKE256 derivations, `v (2^w - 1)` chain steps and
the leaf hash of `n + 32 + n v` bytes; the `2^k - 1` nodes of that subtree; and per level of the spine
above it a surrogate (`P || ADRS || S`, a Keccak-256 call) and a node:
`2 + 2^b LEAF + (2^b - 1) NODE + (t - b) (DERIVE + NODE)`,
`b` the kept height of the top layer and `t` its height. -/

namespace leanSphincs.Cost

variable [Params] [ShakeTable]

open Concrete Completeness

attribute [local irreducible] Seeded.treeNode Seeded.spineNode Seeded.treeRoot chainWalk deriveKey
set_option backward.isDefEq.respectTransparency false

/-- The derivations from the seed, `tag || S || 0/1/2`: 44 bytes, one permutation. -/
abbrev seedDeriveCost : Nat := callCost 44

/-- A derivation with an address, `P || ADRS || S` (`n + 64` bytes): a SHAKE256 call of secrets or
a surrogate: 82 bytes, one permutation. -/
abbrev addressDeriveCost : Nat := callCost (hashBytes + 64)

/-- The hash of a one-time leaf, its `v` chain ends: `n + 32 + n v` bytes (852 for the key: 7
permutations). -/
abbrev leafHashCost : Nat := callCost (hashBytes + 32 + hashBytes * numChains)

/-- One one-time leaf of key generation: its `⌈v / s⌉` SHAKE256 derivations, its `v (2^w - 1)` chain
steps and its leaf hash. For the key `7 + 600 + 7 = 614` permutations (`leaf` of the parameter
search's cost model). -/
def keygenLeafCost : Nat :=
  groupCount numChains * addressDeriveCost + numChains * (chainLength - 1) * stepCost + leafHashCost

/-- The Keccak-f permutations of key generation: the two derivations from the seed (`P` and `SK.prf`),
the `2^k` leaves and `2^k - 1` nodes of the kept subtree, then per level
of the spine a surrogate and a node. -/
def keygenCompressionCost : Nat :=
  2 * seedDeriveCost + keygenLeafCost * 2 ^ keptHeight topLayer +
    (2 ^ keptHeight topLayer - 1) * nodeCost +
    (layerHeight topLayer - keptHeight topLayer) * (addressDeriveCost + nodeCost)

theorem compressions_deriveParameter (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    compressions f (deriveParameter seed : OracleComp HashSpec PublicParameter) = seedDeriveCost := by
  simp only [deriveParameter, compressions_bind, compressions_oracleHash, Security.seedHashInput_length,
    compressions_pure, Nat.add_zero]

theorem compressions_derivePrf (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    compressions f (derivePrf seed : OracleComp HashSpec HashOutput) = seedDeriveCost := by
  simp only [derivePrf, compressions_oracleHash, Security.seedHashInput_length]

/-- A surrogate's derivation: `n + 64` bytes. -/
theorem compressions_deriveKey (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    compressions f (deriveKey parameter domain seed : OracleComp HashSpec Digest) =
      addressDeriveCost := by
  simp only [deriveKey, compressions_bind, compressions_oracleHash,
    Security.keygenHashInput_length', compressions_pure, Nat.add_zero]

/-- A SHAKE256 derivation of secrets: the Keccak-256 query on its input, `n + 64` bytes. -/
theorem compressions_deriveSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    compressions f (deriveSecrets parameter domain seed : OracleComp HashSpec ShakeOutput) =
      addressDeriveCost := by
  rw [deriveSecrets_table, tableQuery, compressions_bind, compressions_pure, Nat.add_zero]
  have h := compressions_oracleHash f (keygenHashInput parameter domain seed)
  rw [Security.keygenHashInput_length'] at h
  exact h

theorem compressions_otsSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    compressions f (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) = groupCount numChains * addressDeriveCost := by
  simp only [Seeded.otsSecrets, compressions_bind, compressions_sequenceFin,
    compressions_deriveSecrets, compressions_pure, Nat.add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

theorem compressions_oneTimePublicKey (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    compressions f (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) =
      groupCount numChains * addressDeriveCost + numChains * (chainLength - 1) * stepCost := by
  simp only [Seeded.oneTimePublicKey, compressions_bind, compressions_otsSecrets,
    compressions_sequenceFin]
  have walk (chain : ChainIndex) (value : Digest) :
      compressions f (chainWalk parameter lay tree leaf chain 0 (chainLength - 1) value :
        OracleComp HashSpec Digest) = (chainLength - 1) * stepCost :=
    compressions_chainWalk f parameter lay tree leaf chain 0 (chainLength - 1) value (by omega)
  simp only [walk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]

/-- A node at level `level` of a tree: `2^level` one-time leaves and `2^level - 1` nodes. -/
theorem compressions_treeNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    compressions f (Seeded.treeNode parameter lay tree seed level nodeIdx :
      OracleComp HashSpec Digest) = keygenLeafCost * 2 ^ level + (2 ^ level - 1) * nodeCost := by
  induction level generalizing nodeIdx with
  | zero =>
      simp only [Seeded.treeNode, compressions_bind, compressions_oneTimePublicKey,
        compressions_leafHash, keygenLeafCost, pow_zero, Nat.mul_one, Nat.sub_self, Nat.zero_mul,
        Nat.add_zero]
  | succ level ih =>
      simp only [Seeded.treeNode, compressions_bind, ih, compressions_tweakableHash, nodePayload,
        List.length_append, bytesLE_length]
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ level = q + 1 :=
        ⟨2 ^ level - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
      rw [pow_succ, hq, show (q + 1) * 2 - 1 = 2 * q + 1 by omega, Nat.add_sub_cancel]
      ring

/-- The spine above the kept part of a layer: per step a surrogate and a node. -/
theorem compressions_spineNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (steps : Nat)
    (hsteps : steps ≤ layerHeight lay - keptHeight lay) :
    compressions f (Seeded.spineNode parameter lay tree seed steps : OracleComp HashSpec Digest) =
      keygenLeafCost * 2 ^ keptHeight lay + (2 ^ keptHeight lay - 1) * nodeCost +
        steps * (addressDeriveCost + nodeCost) := by
  induction steps with
  | zero => simp only [Seeded.spineNode, compressions_treeNode, Nat.zero_mul, Nat.add_zero]
  | succ steps ih =>
      have hkl := keptHeight_le lay
      have hll := layerHeight_le lay
      have hlevel : keptHeight lay + steps < maxLayerHeight := by omega
      rw [Seeded.spineNode, compressions_bind, ih (by omega), compressions_bind]
      simp only [Seeded.surrogate, dite_eq_left hlevel, compressions_deriveKey]
      rw [compressions_tweakableHash]
      simp only [nodePayload, List.length_append, bytesLE_length]
      ring

/-- **Key-generation cost.** Key generation from any seed costs exactly `keygenCompressionCost`
Keccak-f permutations, on any answer function. -/
theorem keygen_compressions (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    compressions f (Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × Seeded.SecretKey)) = keygenCompressionCost := by
  simp only [Seeded.keygenFromSeed, compressions_bind, compressions_deriveParameter,
    compressions_derivePrf, compressions_pure, Nat.add_zero]
  rw [Seeded.treeRoot, compressions_spineNode f _ _ _ seed _ le_rfl, keygenCompressionCost]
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

/-- A SHAKE256 derivation gives seven secrets, read to 126 bytes (1,008 bits): the two-oracle game's
SHAKE256 oracle answers 1,008-bit strings. -/
theorem shake_h18 : secretsPerHash = 7 ∧ shakeOutputBits = 8 * 126 := by
  refine ⟨secretsPerHash_eq, ?_⟩
  rw [shakeOutputBits, secretsPerHash_eq, digestBits_eq]

/-- A FORS tree of height 9 has its `2^9` secrets from `⌈2^9 / 7⌉ = 74` derivations (the last one
gives the `512 mod 7 = 1` remaining secret). -/
theorem forsGroups_h18 (ha : forsHeight = 9) : groupCount (2 ^ forsHeight) = 74 := by
  simp only [groupCount, secretsPerHash_eq, ha]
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

variable [ShakeTable] (hH : totalHeight = 34) (hd : numLayers = 3) (hl : lowerHeight = 6)
include hH hd hl

/-- With three layers of heights 22, 6 and 6 the top layer has height 22, and its kept part the
subtree of height `b - 12`, `b = subtreeHeight` counting the index bits. -/
theorem keptHeight_layerHeight_h34 :
    keptHeight topLayer = subtreeHeight - 12 ∧ layerHeight topLayer = 22 := by
  refine ⟨?_, ?_⟩
  · rw [Completeness.keptHeight_top, Completeness.heightBelow_top, hd, hl]
  · rw [Completeness.layerHeight_top, maxLayerHeight, hd, hH, hl]

/-- The derivations of a one-time key: `⌈36 / 7⌉ = 6`. -/
theorem groupCount_numChains_h34 : groupCount numChains = 6 := by
  rw [groupCount, secretsPerHash_eq, numChains_eq]

/-- Key generation of a key keeping `2^c` leaves of its top layer (`c = b - 12`) costs
`553 · 2^c + 2 (22 - c) + 1` Keccak-f permutations: the two derivations from the seed (1 each),
`2^c` leaves of 552 (6 SHAKE256 derivations, 540 chain steps and the leaf hash of 698 bytes, 6
permutations), `2^c - 1` nodes of 1 and `22 - c` surrogates and nodes of 1. The layers below the top
are not built by key generation. -/
theorem keygenCompressionCost_h34 :
    keygenCompressionCost =
      553 * 2 ^ (subtreeHeight - 12) + 2 * (22 - (subtreeHeight - 12)) + 1 := by
  obtain ⟨hk, hlt⟩ := keptHeight_layerHeight_h34 hH hd hl
  have hp : 1 ≤ 2 ^ (subtreeHeight - 12) := Nat.one_le_two_pow
  rw [keygenCompressionCost, keygenLeafCost, hk, hlt, groupCount_numChains_h34 hH hd hl]
  simp only [seedDeriveCost, addressDeriveCost, leafHashCost, stepCost, nodeCost, callCost,
    hashBytes_eq, numChains_eq, chainLength_eq]
  generalize 2 ^ (subtreeHeight - 12) = p at *
  norm_num
  omega

/-- Key generation of a key keeping `2^c` leaves of its top layer makes `548 · 2^c + 2 (22 - c) + 1`
hash calls (`Prefix.hashCalls_keygenFromSeed`, a SHAKE256 call counting one): `6 · 2^c` SHAKE256
calls and `542 · 2^c + 2 (22 - c) + 1` Keccak-256 calls. -/
theorem keygenHashCost_h34 :
    Security.Prefix.keygenHashCost =
      548 * 2 ^ (subtreeHeight - 12) + 2 * (22 - (subtreeHeight - 12)) + 1 := by
  obtain ⟨hk, hlt⟩ := keptHeight_layerHeight_h34 hH hd hl
  rw [Security.Prefix.keygenHashCost, Security.Prefix.leafCost, hk, hlt,
    groupCount_numChains_h34 hH hd hl, numChains_eq, chainLength_eq]

/-- Key generation of the bots' key, which keeps all `2^22` leaves of the top layer
(`b = 34`): 2,319,450,113 Keccak-f permutations, `553 · 2^22 + 1`. -/
theorem keygen_h34_b34 (hb : subtreeHeight = 34) (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    compressions f (Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × Seeded.SecretKey)) = 2_319_450_113 := by
  rw [keygen_compressions, keygenCompressionCost_h34 hH hd hl, hb]
  norm_num

/-- Key generation of the hardware wallet's key, which keeps `2^9` leaves of the top layer (`b = 21`):
283,163 Keccak-f permutations, `553 · 2^9 + 2 · 13 + 1`. -/
theorem keygen_h34_b21 (hb : subtreeHeight = 21) (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    compressions f (Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × Seeded.SecretKey)) = 283_163 := by
  rw [keygen_compressions, keygenCompressionCost_h34 hH hd hl, hb]
  norm_num

/-- Key generation of the bots' key in hash calls: 2,298,478,593, `548 · 2^22 + 1` (`6 · 2^22`
SHAKE256 calls, the rest Keccak-256). -/
theorem keygenCalls_h34_b34 (hb : subtreeHeight = 34) (f : QueryImpl HashSpec Id)
    (seed : MasterSeed) :
    Security.Prefix.hashCalls f (Seeded.keygenFromSeed seed) = 2_298_478_593 := by
  rw [Security.Prefix.hashCalls_keygenFromSeed, keygenHashCost_h34 hH hd hl, hb]
  norm_num

/-- Key generation of the hardware wallet's key in hash calls: 280,603, `548 · 2^9 + 2 · 13 + 1`. -/
theorem keygenCalls_h34_b21 (hb : subtreeHeight = 21) (f : QueryImpl HashSpec Id)
    (seed : MasterSeed) :
    Security.Prefix.hashCalls f (Seeded.keygenFromSeed seed) = 280_603 := by
  rw [Security.Prefix.hashCalls_keygenFromSeed, keygenHashCost_h34 hH hd hl, hb]
  norm_num

end keygen34

end leanSphincs.Configurations
