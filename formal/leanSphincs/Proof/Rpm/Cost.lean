module

public import leanSphincs.Scheme.OverPermutation
public import leanSphincs.Proof.Transfer.AdvBudget
public import leanSphincs.Proof.Scheme.VerificationCost
public import leanSphincs.Proof.Scheme.Lemmas
public import leanSphincs.Proof.Classification.Verifier
public import leanSphincs.Proof.Scheme.Domains
public import leanSphincs.Proof.Reduction.ShortInputs

@[expose] public section

/-!
# The permutation calls of key generation, the signer and the verifier, on every path

Worst-case bounds, whatever the hash answers (`QueryCostAtMost`), on the Keccak-f permutations of
the scheme's algorithms: a hash of `n` bytes costs `⌊n / 136⌋ + 1`, Keccak-256 or SHAKE256
(`Cost.callCost`, the weight `hashPermutationCost` of the transfer). Key generation and the signer
call both (the secrets come from SHAKE256 derivations of `n + 64` bytes, `⌈v / s⌉` per one-time key
and `⌈2^a / s⌉` per FORS tree, `s = secretsPerHash`); the verifier calls Keccak-256 alone. They are the hypotheses `hK`, `hs`, `hV` of the transfer at
the adversary's own count (`Common.SufCma.forgeryGame_cost`).

These are worst cases over all paths, where the answers need not be those of a function:

* the signer's grinding tries all its `digestAttemptLimit = 2^32` randomizers and its WOTS+C
  counter search all its `encodingAttemptLimit = 2^32` counters, one call each;
* the signer recomputes, at every signature, the kept subtree's nodes on the path
  (`Seeded.treePath`), the subtrees of heights `0 .. b - 1`, and the FORS key of the instance;
* a chain walk is charged its whole length (`2^w - 1` steps), whatever the digit.

The verifier's bound is that of any input (not only an accepted signature, `Cost.verifyCost`): a
chain walk is charged its whole length.
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma Finset

namespace leanSphincs.Rpm.Cost

variable [Params]

open Concrete leanSphincs.Cost

/-! ## The weight and its algebra -/

/-- The permutation calls of a hash of `x`: `⌊|x| / 136⌋ + 1`. -/
def perm (x : HashInput) : ℕ := callCost x.length

/-- **A world where the scheme's Keccak-256 calls are weighed by their permutation calls**: the
oracles `spec` of a computation of the scheme, with a weight on their queries under which a
Keccak-256 call (`Concrete.oracleHash`) of `x` costs `⌊|x| / 136⌋ + 1`. The library's hash alone
(`HashSpec`, weight `perm`) is one; the two hashes (`TwoHash`, weight `hashPermutationCost`) are
another, where the signer may also call SHAKE256. The bounds below hold in any such world. -/
class KeccakWeight {ι : Type} (spec : OracleSpec.{0, 0} ι) [HasQuery HashSpec (OracleComp spec)] where
  weight : ι → ℕ
  oracleHash_cost : ∀ x : HashInput,
    QueryCostAtMost (Concrete.oracleHash x : OracleComp spec HashOutput) weight (callCost x.length)

/-- The library's hash alone, each call weighed by its permutation calls. -/
instance : KeccakWeight HashSpec where
  weight := perm
  oracleHash_cost x := by
    simp only [Concrete.oracleHash, HasQuery.query]
    exact isWeightBound_query perm x

/-- The two hashes, each call weighed by its permutation calls (`hashPermutationCost`, of either
hash). -/
instance : KeccakWeight TwoHash where
  weight := hashPermutationCost
  oracleHash_cost x := by
    simp only [Concrete.oracleHash, HasQuery.query]
    exact isWeightBound_query hashPermutationCost (.inl x)

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} [HasQuery HashSpec (OracleComp spec)]
  [KeccakWeight spec]

/-- `oa` makes at most `C` permutation calls on every path. -/
abbrev CostAtMost {α : Type} (oa : OracleComp spec α) (C : ℕ) : Prop :=
  QueryCostAtMost oa (KeccakWeight.weight spec) C

theorem CostAtMost.pure {α : Type} (a : α) (C : ℕ) :
    CostAtMost (pure a : OracleComp spec α) C := trivial

theorem CostAtMost.bind {α β : Type} {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {a b c : ℕ} (ha : CostAtMost oa a) (hb : ∀ x, CostAtMost (ob x) b) (hc : a + b ≤ c) :
    CostAtMost (oa >>= ob) c :=
  (QueryCostAtMost.bind ha hb).mono hc

theorem CostAtMost.mono {α : Type} {oa : OracleComp spec α} {a b : ℕ} (h : CostAtMost oa a)
    (hab : a ≤ b) : CostAtMost oa b :=
  QueryCostAtMost.mono h hab

theorem CostAtMost.oracleHash (input : HashInput) :
    CostAtMost (Concrete.oracleHash input : OracleComp spec HashOutput)
      (callCost input.length) :=
  KeccakWeight.oracleHash_cost input

theorem CostAtMost.tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    CostAtMost (Concrete.tweakableHash parameter domain payload : OracleComp spec Digest)
      (callCost (hashBytes + 32 + payload.length)) := by
  unfold Concrete.tweakableHash
  refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
  rw [tweakableHashInput_length]
  omega

theorem CostAtMost.sequenceFin {α : Type} {n : ℕ} (computation : Fin n → OracleComp spec α)
    (c : Fin n → ℕ) (h : ∀ i, CostAtMost (computation i) (c i)) :
    CostAtMost (Concrete.sequenceFin computation) (∑ i, c i) := by
  induction n with
  | zero => exact CostAtMost.pure _ _
  | succ n ih =>
      rw [Concrete.sequenceFin, Fin.sum_univ_succ]
      exact (h 0).bind (fun _ ↦ (ih _ _ fun i ↦ h i.succ).bind (fun _ ↦ CostAtMost.pure _ 0)
        (Nat.add_zero _).le) le_rfl

theorem CostAtMost.sequenceFin_const {α : Type} {n : ℕ}
    (computation : Fin n → OracleComp spec α) (c : ℕ) (h : ∀ i, CostAtMost (computation i) c) :
    CostAtMost (Concrete.sequenceFin computation) (n * c) := by
  have := CostAtMost.sequenceFin computation (fun _ ↦ c) h
  simpa using this

/-- A sum of a sequence that at least doubles at every step is at most its next term. -/
theorem sum_range_le_of_double (f : ℕ → ℕ) (hf : ∀ l, 2 * f l ≤ f (l + 1)) :
    ∀ K, ∑ l ∈ range K, f l ≤ f K
  | 0 => by simp
  | K + 1 => by
      rw [sum_range_succ]
      have := sum_range_le_of_double f hf K
      have := hf K
      omega

/-! ## The costs, in permutation calls -/

/-- A seed derivation `P || ADRS || S`, `n + 64` bytes. -/
def deriveCost : ℕ := callCost (hashBytes + 64)
/-- A key derivation `tag || S || 0/1`, 44 bytes. -/
def seedCost : ℕ := callCost 44
/-- A chain step or a FORS leaf, `2 n + 32` bytes. -/
def chainStepCost : ℕ := callCost (hashBytes + 32 + hashBytes)
/-- A node of a tree or of a FORS tree, `3 n + 32` bytes. -/
def treeNodeHashCost : ℕ := callCost (hashBytes + 32 + 2 * hashBytes)
/-- A one-time leaf, `n + 32 + n v` bytes. -/
def leafCost : ℕ := callCost (hashBytes + 32 + hashBytes * numChains)
/-- `T_k`, `n + 32 + n k` bytes. -/
def rootsCost : ℕ := callCost (hashBytes + 32 + hashBytes * forsTrees)
/-- An encoding of an `n`-byte message, `2 n + 36` bytes. -/
def encodeCost : ℕ := callCost (hashBytes + 32 + (hashBytes + 4))
/-- A digest call, `3 n + 49` bytes. -/
def digestCallCost : ℕ := callCost (3 * hashBytes + 49)
/-- The randomizer `SK.prf || P || M'`, `n + 81` bytes. -/
def randomizerCost : ℕ := callCost (hashBytes + 81)

/-- The `v` chains of a one-time key walked to their ends. -/
def chainsCost : ℕ := numChains * ((chainLength - 1) * chainStepCost)
/-- The chain starts of a one-time key: `⌈v / s⌉` SHAKE256 derivations. -/
def secretsCost : ℕ := groupCount numChains * deriveCost
/-- A one-time public key: its chain starts and its chains. -/
def otsKeyCost : ℕ := secretsCost + chainsCost

/-- A node of a tree at level `l`: `2^l` one-time keys and leaves, `2^l - 1` nodes. -/
def treeNodeCost : ℕ → ℕ
  | 0 => otsKeyCost + leafCost
  | l + 1 => 2 * treeNodeCost l + treeNodeHashCost

/-- The root of a layer's tree: its kept part's root, then `steps` surrogates and nodes. -/
def spineCost (lay : Layer) (steps : ℕ) : ℕ :=
  treeNodeCost (keptHeight lay) + steps * (deriveCost + treeNodeHashCost)

def treeRootCost (lay : Layer) : ℕ := spineCost lay (layerHeight lay - keptHeight lay)

/-- **Key generation**: `P`, `SK.prf` and the root of the top layer. -/
def keygenCost : ℕ := 2 * seedCost + treeRootCost topLayer

/-! ## Key generation -/

/-- A SHAKE256 derivation of secrets, `P || ADRS || S`, `n + 64` bytes. -/
theorem CostAtMost.deriveSecrets (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    CostAtMost (leanSphincs.deriveSecrets parameter domain seed : OracleComp TwoHash ShakeOutput)
      deriveCost := by
  unfold leanSphincs.deriveSecrets
  have : QueryCostAtMost (HasQuery.query (spec := ShakeSpec) (keygenHashInput parameter domain seed) :
      OracleComp TwoHash ShakeOutput) hashPermutationCost
      ((keygenHashInput parameter domain seed).length / 136 + 1) := by
    simp only [HasQuery.query]
    exact isWeightBound_query hashPermutationCost (.inr _)
  rw [Security.keygenHashInput_length'] at this
  exact this

/-- A Keccak-256 seed derivation (a surrogate), `n + 64` bytes. -/
theorem CostAtMost.deriveKey (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    CostAtMost (leanSphincs.deriveKey parameter domain seed : OracleComp spec Digest) deriveCost := by
  unfold leanSphincs.deriveKey
  have := CostAtMost.oracleHash (spec := spec) (keygenHashInput parameter domain seed)
  rw [Security.keygenHashInput_length'] at this
  exact this.bind (fun _ ↦ CostAtMost.pure _ 0) (Nat.add_zero _).le

theorem CostAtMost.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : ℕ) :
    ∀ steps value, CostAtMost (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp spec Digest) (steps * chainStepCost)
  | 0, value => CostAtMost.pure _ _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine (CostAtMost.chainWalk parameter lay tree leaf chainIdx start steps value).bind
        (b := chainStepCost) (fun previous ↦ ?_) (by rw [Nat.succ_mul])
      split
      · have := CostAtMost.tweakableHash (spec := spec) parameter
          (.chain lay tree leaf chainIdx ⟨start + steps, by omega⟩) (bytesLE hashBytes previous)
        rwa [Security.Short.bytes16_length] at this
      · exact CostAtMost.pure _ _

theorem CostAtMost.otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    CostAtMost (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp TwoHash (ChainIndex → Digest)) secretsCost := by
  unfold Seeded.otsSecrets
  exact (CostAtMost.sequenceFin_const _ _ fun _ ↦ CostAtMost.deriveSecrets _ _ _).bind
    (fun _ ↦ CostAtMost.pure _ 0) (by simp [secretsCost])

theorem CostAtMost.oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    CostAtMost (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp TwoHash (ChainIndex → Digest)) otsKeyCost := by
  unfold Seeded.oneTimePublicKey
  exact (CostAtMost.otsSecrets _ _ _ _ _).bind
    (fun _ ↦ CostAtMost.sequenceFin_const _ _ fun _ ↦ CostAtMost.chainWalk _ _ _ _ _ _ _ _)
    (by simp [otsKeyCost, chainsCost])

theorem CostAtMost.leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    CostAtMost (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp spec Digest)
      leafCost := by
  have := CostAtMost.tweakableHash (spec := spec) parameter (.leaf lay tree leaf) (leafPayload endpoints)
  rwa [Security.Short.leafPayload_length] at this

theorem CostAtMost.nodeHash (parameter : PublicParameter) (domain : HashDomain) (left right : Digest) :
    CostAtMost (Concrete.tweakableHash parameter domain (nodePayload left right) :
      OracleComp spec Digest) treeNodeHashCost := by
  have := CostAtMost.tweakableHash (spec := spec) parameter domain (nodePayload left right)
  rwa [Security.Short.nodePayload_length] at this

theorem CostAtMost.treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, CostAtMost
      (Seeded.treeNode parameter lay tree seed level nodeIdx : OracleComp TwoHash Digest)
      (treeNodeCost level)
  | 0, nodeIdx => by
      rw [Seeded.treeNode]
      exact (CostAtMost.oneTimePublicKey _ _ _ _ _).bind (fun _ ↦ CostAtMost.leafHash _ _ _ _ _)
        le_rfl
  | level + 1, nodeIdx => by
      rw [Seeded.treeNode]
      exact (CostAtMost.treeNode parameter lay tree seed level _).bind (fun _ ↦
        (CostAtMost.treeNode parameter lay tree seed level _).bind (fun _ ↦
          CostAtMost.nodeHash _ _ _ _) le_rfl) (by simp [treeNodeCost]; omega)

theorem CostAtMost.surrogate (parameter : PublicParameter) (seed : MasterSeed) (level : ℕ) :
    CostAtMost (Seeded.surrogate parameter seed level : OracleComp TwoHash Digest) deriveCost := by
  unfold Seeded.surrogate
  split
  · exact CostAtMost.deriveKey _ _ _
  · exact CostAtMost.pure _ _

theorem CostAtMost.spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ steps, CostAtMost
      (Seeded.spineNode parameter lay tree seed steps : OracleComp TwoHash Digest)
      (spineCost lay steps)
  | 0 => by
      rw [Seeded.spineNode]
      exact (CostAtMost.treeNode _ _ _ _ _ _).mono (by simp [spineCost])
  | steps + 1 => by
      rw [Seeded.spineNode]
      refine (CostAtMost.spineNode parameter lay tree seed steps).bind
        (b := deriveCost + treeNodeHashCost) (fun _ ↦
          (CostAtMost.surrogate _ _ _).bind (b := treeNodeHashCost) (fun _ ↦ ?_) le_rfl)
        (by simp only [spineCost, Nat.succ_mul]; omega)
      exact CostAtMost.nodeHash _ _ _ _

theorem CostAtMost.treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) :
    CostAtMost (Seeded.treeRoot parameter lay tree seed : OracleComp TwoHash Digest)
      (treeRootCost lay) :=
  CostAtMost.spineNode _ _ _ _ _

theorem CostAtMost.seedHash (seed : MasterSeed) (domain : UInt8) :
    CostAtMost (Concrete.oracleHash (seedHashInput seed domain) : OracleComp spec HashOutput)
      seedCost := by
  have := CostAtMost.oracleHash (spec := spec) (seedHashInput seed domain)
  rwa [Security.seedHashInput_length] at this

theorem CostAtMost.keygenFromSeed (seed : MasterSeed) :
    CostAtMost (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey))
      keygenCost := by
  have hP : CostAtMost (leanSphincs.deriveParameter seed : OracleComp TwoHash PublicParameter)
      seedCost := by
    unfold leanSphincs.deriveParameter
    exact (CostAtMost.seedHash seed 0).bind (fun _ ↦ CostAtMost.pure _ 0) (Nat.add_zero _).le
  have hprf : CostAtMost (leanSphincs.derivePrf seed : OracleComp TwoHash HashOutput) seedCost :=
    CostAtMost.seedHash seed 1
  unfold Seeded.keygenFromSeed
  exact hP.bind (fun _ ↦ hprf.bind (fun _ ↦
    (CostAtMost.treeRoot _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl) le_rfl)
    (by simp only [keygenCost]; omega)

/-! ## Sums -/

/-- The levels of an opening: the levels `1 .. a - 1` of a FORS tree, the level `0` given. -/
theorem sum_fin_ite_zero_le (F : ℕ → ℕ) (hF : ∀ l, 2 * F l ≤ F (l + 1)) (a : ℕ) :
    ∑ level : Fin a, (if level.val = 0 then 0 else F level.val) ≤ F a := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ if l = 0 then 0 else F l)]
  refine le_trans (sum_le_sum fun l _ ↦ ?_) (sum_range_le_of_double F hF a)
  split <;> omega

/-- The levels of a path: the kept part's nodes below level `K`, surrogates above. -/
theorem sum_fin_ite_lt_le (T : ℕ → ℕ) (hT : ∀ l, 2 * T l ≤ T (l + 1)) (H K D : ℕ) :
    ∑ level : Fin H, (if level.val < K then T level.val else D) ≤ T K + H * D := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ if l < K then T l else D)]
  have h1 : ∑ l ∈ range H, (if l < K then T l else D) ≤
      ∑ l ∈ range H, ((if l < K then T l else 0) + D) :=
    sum_le_sum fun l _ ↦ by split <;> omega
  have h2 : ∑ l ∈ range H, (if l < K then T l else 0) ≤ ∑ l ∈ range K, T l := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset (fun l hl ↦ by simp at hl ⊢; omega)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h1
  have := sum_range_le_of_double T hT K
  omega

theorem treeNodeCost_double (l : ℕ) : 2 * treeNodeCost l ≤ treeNodeCost (l + 1) := by
  simp [treeNodeCost]

/-! ## The signer -/

/-- The secrets of a FORS tree: `⌈2^a / s⌉` SHAKE256 derivations. -/
def forsSecretsCost : ℕ := groupCount (2 ^ forsHeight) * deriveCost

/-- A FORS node at level `l` over the tree's secrets: `2^l` leaves, `2^l - 1` nodes. -/
def forsNodeCost : ℕ → ℕ
  | 0 => chainStepCost
  | l + 1 => 2 * forsNodeCost l + treeNodeHashCost

theorem forsNodeCost_double (l : ℕ) : 2 * forsNodeCost l ≤ forsNodeCost (l + 1) := by
  simp [forsNodeCost]

/-- The opening of one FORS tree: its secrets, and the nodes of the path (at most a root's worth). -/
def treeOpenCost : ℕ := forsSecretsCost + forsNodeCost forsHeight

/-- The FORS key of an instance: per tree its secrets and its root, then `T_k`. -/
def forsKeyCost : ℕ := forsTrees * (forsSecretsCost + forsNodeCost forsHeight) + rootsCost

/-- What a layer's key signs: the root of the tree below, or the FORS key at the bottom. -/
def keyMessageCost (lay : Layer) : ℕ :=
  if h : lay.val + 1 < numLayers then treeRootCost ⟨lay.val + 1, h⟩ else forsKeyCost

/-- A WOTS+C signature: all `encodingAttemptLimit` counters, then the chain starts and the chains. -/
def otsSignCost : ℕ := encodingAttemptLimit * encodeCost + otsKeyCost

/-- A path: the kept part's nodes below level `keptHeight` (at most a node at that level), and a
surrogate at every level. -/
def treePathCost (lay : Layer) : ℕ := treeNodeCost (keptHeight lay) + layerHeight lay * deriveCost

/-- A layer of the signature. -/
def signLayerCost (lay : Layer) : ℕ := keyMessageCost lay + otsSignCost + treePathCost lay

/-- **One signature**: the randomizer, all `digestAttemptLimit` grinding attempts, the digest, the
FORS openings, and every layer. -/
def signCost : ℕ :=
  randomizerCost + digestAttemptLimit * digestCallCost + digestCalls * digestCallCost +
    forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay

theorem CostAtMost.forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (secret : Digest) :
    CostAtMost (Concrete.forsLeafHash parameter index κ leaf secret : OracleComp spec Digest)
      chainStepCost := by
  have := CostAtMost.tweakableHash (spec := spec) parameter (.forsLeaf index κ leaf)
    (bytesLE hashBytes secret)
  rwa [Security.Short.bytes16_length] at this

theorem CostAtMost.forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree)
    (seed : MasterSeed) :
    CostAtMost (Seeded.forsSecrets parameter index κ seed : OracleComp TwoHash (FLeaf → Digest))
      forsSecretsCost := by
  unfold Seeded.forsSecrets
  exact (CostAtMost.sequenceFin_const _ _ fun _ ↦ CostAtMost.deriveSecrets _ _ _).bind
    (fun _ ↦ CostAtMost.pure _ 0) (by simp [forsSecretsCost])

theorem CostAtMost.forsNode (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) : ∀ level node,
      CostAtMost (Seeded.forsNode parameter index κ secrets level node : OracleComp spec Digest)
        (forsNodeCost level)
  | 0, node => by
      rw [Seeded.forsNode]
      exact CostAtMost.forsLeafHash _ _ _ _ _
  | level + 1, node => by
      rw [Seeded.forsNode]
      refine (CostAtMost.forsNode parameter index κ secrets level _).bind
        (b := forsNodeCost level + treeNodeHashCost)
        (fun _ ↦ (CostAtMost.forsNode parameter index κ secrets level _).bind
          (b := treeNodeHashCost) (fun _ ↦ ?_) le_rfl)
        (by simp only [forsNodeCost]; omega)
      split
      · exact CostAtMost.nodeHash _ _ _ _
      · exact CostAtMost.pure _ _

theorem CostAtMost.treeOpen (parameter : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (seed : MasterSeed) :
    CostAtMost (Seeded.treeOpen parameter index κ leaf seed : OracleComp TwoHash TreeOpening)
      treeOpenCost := by
  unfold Seeded.treeOpen
  refine (CostAtMost.forsSecrets _ _ _ _).bind (b := forsNodeCost forsHeight) (fun _ ↦
    (CostAtMost.sequenceFin _ (fun level : Fin forsHeight ↦ forsNodeCost level.val)
      fun level ↦ CostAtMost.forsNode _ _ _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_) le_rfl
  have h := sum_range_le_of_double forsNodeCost forsNodeCost_double forsHeight
  rw [← Fin.sum_univ_eq_sum_range] at h
  omega

theorem CostAtMost.forsOpen (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (seed : MasterSeed) :
    CostAtMost (Seeded.forsOpen parameter index leaves seed :
      OracleComp TwoHash (FTree → TreeOpening)) (forsTrees * treeOpenCost) :=
  CostAtMost.sequenceFin_const _ _ fun _ ↦ CostAtMost.treeOpen _ _ _ _ _

theorem CostAtMost.forsRootsHash (parameter : PublicParameter) (index : Index)
    (roots : FTree → Digest) :
    CostAtMost (Concrete.forsRootsHash parameter index roots : OracleComp spec ForsKey)
      rootsCost := by
  have := CostAtMost.tweakableHash (spec := spec) parameter (.forsRoots index) (rootsPayload roots)
  rwa [Security.Short.rootsPayload_length] at this

theorem CostAtMost.forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) :
    CostAtMost (Seeded.forsKey parameter index seed : OracleComp TwoHash ForsKey) forsKeyCost := by
  unfold Seeded.forsKey Seeded.forsRoot
  exact (CostAtMost.sequenceFin_const _ _ fun _ ↦ (CostAtMost.forsSecrets _ _ _ _).bind
    (fun _ ↦ CostAtMost.forsNode _ _ _ _ _ _) le_rfl).bind
    (fun _ ↦ CostAtMost.forsRootsHash _ _ _) le_rfl

theorem CostAtMost.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : message.length = hashBytes)
    (counter : Counter) :
    CostAtMost (Concrete.encode parameter lay tree leaf message counter :
      OracleComp spec (Option Encoding)) encodeCost := by
  unfold Concrete.encode
  refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
  have hc : (bytesBE 4 counter).length = 4 := bytesBE_length 4 counter
  rw [tweakableHashInput_length, List.length_append, hc, hmsg]
  simp [encodeCost]

theorem CostAtMost.otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput)
    (hmsg : message.length = hashBytes) :
    ∀ attempts counter, CostAtMost (Seeded.otsSignFrom parameter lay tree leaf seed message
      attempts counter : OracleComp TwoHash (Option (Counter × (ChainIndex → Digest))))
      (attempts * encodeCost + otsKeyCost)
  | 0, _ => CostAtMost.pure _ _
  | attempts + 1, counter => by
      rw [Seeded.otsSignFrom]
      refine (CostAtMost.encode _ _ _ _ _ hmsg _).bind (b := attempts * encodeCost + otsKeyCost)
        (fun encoding ↦ ?_) (by rw [Nat.succ_mul]; omega)
      cases encoding with
      | none => exact CostAtMost.otsSignFrom parameter lay tree leaf seed message hmsg attempts _
      | some encoding =>
          refine (CostAtMost.otsSecrets _ _ _ _ _).bind (b := chainsCost) (fun _ ↦
            (CostAtMost.sequenceFin_const _ ((chainLength - 1) * chainStepCost) fun chainIdx ↦
              (CostAtMost.chainWalk _ _ _ _ _ _ _ _).mono
                (Nat.mul_le_mul_right _ (by have := (encoding chainIdx).isLt; omega))).bind
              (fun _ ↦ CostAtMost.pure _ 0) (by simp [chainsCost])) ?_
          simp only [otsKeyCost]
          omega

theorem CostAtMost.treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) :
    CostAtMost (Seeded.treePath parameter lay tree seed leaf :
      OracleComp TwoHash (Fin (layerHeight lay) → Digest)) (treePathCost lay) := by
  unfold Seeded.treePath
  refine (CostAtMost.sequenceFin _ (fun level : Fin (layerHeight lay) ↦
    if level.val < keptHeight lay then treeNodeCost level.val else deriveCost)
      fun level ↦ ?_).mono
    (sum_fin_ite_lt_le treeNodeCost treeNodeCost_double _ _ _)
  by_cases h : level.val < keptHeight lay
  · simp only [h, ↓reduceIte]
    exact CostAtMost.treeNode _ _ _ _ _ _
  · simp only [h, ↓reduceIte]
    exact CostAtMost.surrogate _ _ _

theorem CostAtMost.signLayer (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer) :
    CostAtMost (Seeded.signLayer secretKey index lay :
      OracleComp TwoHash (Option (LayerSignature lay))) (signLayerCost lay) := by
  unfold Seeded.signLayer Seeded.layerMessage Seeded.keyMessage Seeded.otsSign
  dsimp only
  generalize treeIndexAt index lay = tree
  generalize leafIndexAt index lay = leaf
  have hrest : ∀ message : HashInput, message.length = hashBytes →
      CostAtMost (do
        let some (counter, values) ← Seeded.otsSignFrom secretKey.parameter lay tree leaf
          secretKey.seed message encodingAttemptLimit 0 | return none
        let path ← Seeded.treePath secretKey.parameter lay tree secretKey.seed leaf
        return some (⟨counter, values, path⟩ : LayerSignature lay) :
        OracleComp TwoHash (Option (LayerSignature lay))) (otsSignCost + treePathCost lay) := by
    intro message hmsg
    refine (CostAtMost.otsSignFrom _ _ _ _ _ _ hmsg _ _).bind (b := treePathCost lay)
      (fun result ↦ ?_) le_rfl
    rcases result with _ | ⟨counter, values⟩
    · exact CostAtMost.pure _ _
    · exact (CostAtMost.treePath _ _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl
  split
  · next hbelow =>
    simp only [bind_assoc, pure_bind]
    exact (CostAtMost.treeRoot _ _ _ _).bind (fun root ↦ hrest _ (bytesLE_length _ _))
      (by simp [signLayerCost, keyMessageCost, hbelow]; omega)
  · next hbelow =>
    simp only [bind_assoc, pure_bind]
    exact (CostAtMost.forsKey _ _ _).bind (fun key ↦ hrest _ (bytesLE_length _ _))
      (by simp [signLayerCost, keyMessageCost, hbelow]; omega)

theorem CostAtMost.sequenceDep : ∀ {n : ℕ} {α : Fin n → Type}
    (computation : (i : Fin n) → OracleComp spec (Option (α i))) (c : Fin n → ℕ),
    (∀ i, CostAtMost (computation i) (c i)) →
      CostAtMost (Concrete.sequenceDep computation) (∑ i, c i)
  | 0, _, _, _, _ => CostAtMost.pure _ _
  | _ + 1, α, computation, c, h => by
      unfold Concrete.sequenceDep
      rw [Fin.sum_univ_succ]
      refine (h 0).bind (fun head ↦ ?_) le_rfl
      rcases head with _ | head
      · exact CostAtMost.pure _ _
      · refine (CostAtMost.sequenceDep (α := fun i ↦ α i.succ) (fun i ↦ computation i.succ)
          (fun i ↦ c i.succ) fun i ↦ h i.succ).bind (fun tail ↦ ?_) (Nat.add_zero _).le
        rcases tail with _ | tail <;> exact CostAtMost.pure _ _

theorem CostAtMost.messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    CostAtMost (Concrete.messageDigest parameter root message randomness :
      OracleComp spec MessageDigest) (digestCalls * digestCallCost) := by
  unfold Concrete.messageDigest
  refine (CostAtMost.sequenceFin_const _ _ fun call ↦ ?_).bind (fun _ ↦ CostAtMost.pure _ 0)
    (Nat.add_zero _).le
  unfold Concrete.messageDigestCall
  have := CostAtMost.oracleHash (spec := spec) (messageDigestInput parameter root message randomness)
  rwa [Security.messageDigestInput_length'] at this

theorem CostAtMost.signDigestLoop (secretKey : Seeded.SecretKey) (message : Message)
    (step : Randomness) : ∀ attempts randomness,
      CostAtMost (Seeded.signDigestLoop secretKey message step attempts randomness :
        OracleComp TwoHash (Option (Randomness × Index))) (attempts * digestCallCost)
  | 0, _ => CostAtMost.pure _ _
  | attempts + 1, randomness => by
      rw [Seeded.signDigestLoop]
      have hattempt : CostAtMost (Seeded.signAttempt secretKey message randomness :
          OracleComp TwoHash (Option Index)) digestCallCost := by
        unfold Seeded.signAttempt Concrete.messageDigestCall
        refine (CostAtMost.oracleHash _).bind (b := 0) (fun _ ↦ ?_) ?_
        · split <;> exact CostAtMost.pure _ 0
        · rw [Security.messageDigestInput_length']
          simp [digestCallCost]
      refine hattempt.bind (b := attempts * digestCallCost) (fun result ↦ ?_)
        (by rw [Nat.succ_mul]; omega)
      rcases result with _ | index
      · exact CostAtMost.signDigestLoop secretKey message step attempts _
      · exact CostAtMost.pure _ _

theorem CostAtMost.sign (secretKey : Seeded.SecretKey) (message : Message) :
    CostAtMost (Seeded.sign secretKey message : OracleComp TwoHash (Option Signature)) signCost := by
  have hwalk : CostAtMost (leanSphincs.deriveRandomizer secretKey.prf secretKey.parameter message :
      OracleComp TwoHash (Randomness × Randomness)) randomizerCost := by
    unfold leanSphincs.deriveRandomizer
    refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
    rw [Security.randomizerHashInput_length]
    simp [randomizerCost]
  unfold Seeded.sign Concrete.sequenceLayers
  refine hwalk.bind (b := digestAttemptLimit * digestCallCost + (digestCalls * digestCallCost +
      (forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay))) (fun walk ↦
    (CostAtMost.signDigestLoop _ _ _ _ _).bind (fun found ↦ ?_) le_rfl)
    (by simp only [signCost]; omega)
  rcases found with _ | ⟨randomness, _⟩
  · exact CostAtMost.pure _ _
  · refine (CostAtMost.messageDigest _ _ _ _).bind
      (b := forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay) (fun digest ↦
      (CostAtMost.forsOpen _ _ _ _).bind (b := ∑ lay : Layer, signLayerCost lay) (fun _ ↦
        (CostAtMost.sequenceDep _ signLayerCost fun lay ↦ CostAtMost.signLayer _ _ _).bind
          (b := 0) (fun layers ↦ ?_) (Nat.add_zero _).le) le_rfl) le_rfl
    rcases layers with _ | layers <;> exact CostAtMost.pure _ _

/-! ## The verifier -/

/-- One layer of a verification: the encoding, every chain walked to its end, the one-time leaf
and the fold of the path. -/
def layerVerifyCost : ℕ :=
  encodeCost + chainsCost + leafCost + maxLayerHeight * treeNodeHashCost

/-- The FORS key an opening reaches: per tree its leaf and `a` nodes, then `T_k`. -/
def forsRecoverCost : ℕ := forsTrees * (chainStepCost + forsHeight * treeNodeHashCost) + rootsCost

/-- **One verification**, of any input: the digest, the FORS key, every layer. -/
def verifierCost : ℕ :=
  digestCalls * digestCallCost + forsRecoverCost + numLayers * layerVerifyCost

theorem CostAtMost.forsFold (parameter : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (path : Fin forsHeight → Digest) : ∀ levels value,
      CostAtMost (Concrete.forsFold parameter index κ leaf path levels value :
        OracleComp spec Digest) (levels * treeNodeHashCost)
  | 0, value => CostAtMost.pure _ _
  | levels + 1, value => by
      rw [Concrete.forsFold]
      refine (CostAtMost.forsFold parameter index κ leaf path levels value).bind
        (b := treeNodeHashCost) (fun current ↦ ?_) (by rw [Nat.succ_mul])
      dsimp only
      split
      · split
        · exact CostAtMost.nodeHash _ _ _ _
        · exact CostAtMost.nodeHash _ _ _ _
      · exact CostAtMost.pure _ _

theorem CostAtMost.forsRecover (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    CostAtMost (Concrete.forsRecover parameter index leaves opening : OracleComp spec ForsKey)
      forsRecoverCost := by
  unfold Concrete.forsRecover Concrete.treeRecover
  exact (CostAtMost.sequenceFin_const _ _ fun _ ↦ (CostAtMost.forsLeafHash _ _ _ _ _).bind
    (fun _ ↦ CostAtMost.forsFold _ _ _ _ _ _ _) le_rfl).bind
    (fun _ ↦ CostAtMost.forsRootsHash _ _ _) le_rfl

theorem CostAtMost.treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : ℕ → Digest) : ∀ levels value,
      CostAtMost (Concrete.treeFold parameter lay tree leaf path levels value :
        OracleComp spec Digest) (levels * treeNodeHashCost)
  | 0, value => CostAtMost.pure _ _
  | levels + 1, value => by
      rw [Concrete.treeFold]
      refine (CostAtMost.treeFold parameter lay tree leaf path levels value).bind
        (b := treeNodeHashCost) (fun current ↦ ?_) (by rw [Nat.succ_mul])
      dsimp only
      split
      · exact CostAtMost.nodeHash _ _ _ _
      · exact CostAtMost.nodeHash _ _ _ _

theorem CostAtMost.otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : message.length = hashBytes)
    (counter : Counter) (values : ChainIndex → Digest) :
    CostAtMost (Concrete.otsLeaf parameter lay tree leaf message counter values :
      OracleComp spec (Option Digest)) (encodeCost + chainsCost + leafCost) := by
  unfold Concrete.otsLeaf
  refine (CostAtMost.encode _ _ _ _ _ hmsg _).bind (b := chainsCost + leafCost)
    (fun encoding ↦ ?_) (by omega)
  cases encoding with
  | none => exact CostAtMost.pure _ _
  | some encoding =>
      exact (CostAtMost.sequenceFin_const _ ((chainLength - 1) * chainStepCost) fun chainIdx ↦
        (CostAtMost.chainWalk _ _ _ _ _ _ _ _).mono
          (Nat.mul_le_mul_right _ (by omega))).bind
        (fun _ ↦ (CostAtMost.leafHash _ _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl)
        (by simp [chainsCost])

theorem CostAtMost.verifyLayers (parameter : PublicParameter) (index : Index)
    (signature : Signature) : ∀ (n : ℕ) (message : HashInput), message.length = hashBytes →
      CostAtMost (Concrete.verifyLayers parameter index signature n message :
        OracleComp spec (Option Digest)) (n * layerVerifyCost)
  | 0, _, _ => CostAtMost.pure _ _
  | n + 1, message, hmsg => by
      rw [Concrete.verifyLayers]
      split
      · next hlayer =>
        refine (CostAtMost.otsLeaf _ _ _ _ _ hmsg _ _).bind
          (b := maxLayerHeight * treeNodeHashCost + n * layerVerifyCost) (fun value ↦ ?_)
          (by simp only [layerVerifyCost, Nat.succ_mul]; omega)
        cases value with
        | none => exact CostAtMost.pure _ _
        | some value =>
            refine ((CostAtMost.treeFold _ _ _ _ _ _ value).mono
              (Nat.mul_le_mul_right _ (layerHeight_le _))).bind
              (b := n * layerVerifyCost) (fun root ↦ ?_) le_rfl
            split
            · exact CostAtMost.pure _ _
            · exact CostAtMost.verifyLayers parameter index signature n _ (bytesLE_length _ _)
      · exact CostAtMost.pure _ _

theorem CostAtMost.verify (publicKey : PublicKey) (message : Message) (signature : Signature) :
    CostAtMost (Concrete.verify publicKey message signature : OracleComp HashSpec Bool)
      verifierCost := by
  rw [Security.verify_eq_layers]
  refine (CostAtMost.messageDigest _ _ _ _).bind
    (b := forsRecoverCost + numLayers * layerVerifyCost) (fun digest ↦ ?_)
    (by simp only [verifierCost]; omega)
  refine (CostAtMost.forsRecover _ _ _ _).bind (b := numLayers * layerVerifyCost)
    (fun key ↦ ?_) le_rfl
  refine (CostAtMost.verifyLayers _ _ _ _ _ (bytesLE_length _ _)).bind (b := 0)
    (fun value ↦ ?_) (Nat.add_zero _).le
  cases value <;> exact CostAtMost.pure _ _

/-! ## The algorithms with the two hashes, and over `π` -/

/-- The library's hashing as Keccak-256 queries of the two-hash oracle: the same permutation
calls. -/
theorem simulateQ_keccakOnly_cost {α : Type} {X : OracleComp HashSpec α} {C : ℕ}
    (h : CostAtMost (spec := HashSpec) X C) :
    QueryCostAtMost (simulateQ keccakOnly X) hashPermutationCost C :=
  isWeightBound_simulateQ _ _ _ (fun x ↦ isWeightBound_query hashPermutationCost (.inl x)) h

/-- **Key generation over `π`**: at most `keygenCost` permutation calls on every path. -/
theorem rpm_keygen_cost (hshake : shakeOutputBits = 8 * 126) (seed : MasterSeed) :
    QueryCostAtMost ((rpmScheme hshake).generateKeys seed) permutationCallCost keygenCost :=
  simulateQ_twoHashOverPermutation_cost _ _ (CostAtMost.keygenFromSeed seed)

/-- **The signer over `π`**: at most `signCost` permutation calls per request, on every path. -/
theorem rpm_sign_cost (hshake : shakeOutputBits = 8 * 126) (sk : Seeded.SecretKey)
    (message : Message) :
    QueryCostAtMost ((rpmScheme hshake).sign sk message) permutationCallCost signCost :=
  simulateQ_twoHashOverPermutation_cost _ _ (CostAtMost.sign sk message)

/-- **The verifier over `π`**: at most `verifierCost` permutation calls on every path. -/
theorem rpm_verify_cost (hshake : shakeOutputBits = 8 * 126) (pk : PublicKey) (forgery : Forgery) :
    QueryCostAtMost ((rpmScheme hshake).verify pk forgery) permutationCallCost verifierCost :=
  simulateQ_twoHashOverPermutation_cost _ _
    (simulateQ_keccakOnly_cost (CostAtMost.verify pk forgery.message forgery.signature))

end leanSphincs.Rpm.Cost
