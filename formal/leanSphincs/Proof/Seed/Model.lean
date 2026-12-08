module

public import leanSphincs.Proof.Seed.Guess
public import leanSphincs.Proof.Seed.Slots
public import leanSphincs.Proof.Scheme.Pruning

@[expose] public section

/-!
Seed-independent prepared key material and the table of SHAKE256 answers that carries it.

A *secret* is the start of one WOTS+C chain, the secret of one FORS leaf or a surrogate. Every
secret is derived with SHAKE256: the starts of the `v` chains of a one-time key are the first parts
of one answer, the secrets of the `2^a` leaves of a FORS tree those of another, and the surrogates of
the levels of the top layer those of a third (`secretOf`, `Seed/Slots.lean`). The seed enters
SHAKE256 only: nothing of the Keccak-256 oracle depends on it.

The material holds a 256-bit value whose first `n` bytes are the public parameter and one 256-bit
value per secret; the secret is its first `n` bytes (`truncateHash`), as for a scheme with one
derivation per secret. The answers of SHAKE256 are a table (`ShakeTable`, `Scheme/Table.lean`), which
agrees with the material when its answer at the key derivation `T || ADRS || S` gives the public
parameter and `SK.prf` (`KeysAgreement`) and the parts of its answers at the derivations of the seed
are the secrets of the material (`TableAgreement`). The parts of one answer are independent: the
answer is the same thing as its parts (`slotEquiv`), so a uniform answer gives uniform secrets, and
revealing one of them says nothing of the others. `materialTable` is a table that agrees with a given
material at every seed.
-/

open OracleComp OracleSpec

namespace leanSphincs.Security.SeedModel

variable [Params]

abbrev OtsPosition := Layer × TreeIndex × LeafIndex × ChainIndex
abbrev ForsPosition := Index × FTree × FLeaf
abbrev SecretPosition := OtsPosition ⊕ (ForsPosition ⊕ Fin maxLayerHeight)
abbrev SecretOutputs := SecretPosition → HashOutput

instance forsPositionDecEq : DecidableEq ForsPosition := inferInstance
instance otsPositionDecEq : DecidableEq OtsPosition := inferInstance
instance secretPositionDecEq : DecidableEq SecretPosition :=
  @instDecidableEqSum _ _ otsPositionDecEq (@instDecidableEqSum _ _ forsPositionDecEq inferInstance)
instance secretPositionFintype : Fintype SecretPosition := inferInstance
noncomputable instance secretOutputsFintype : Fintype SecretOutputs := Pi.instFintype

attribute [local instance] Classical.propDecidable

/-- Full 256-bit values are retained, including the bits that the scheme does not read: the parameter
derivation's (`material.1`) and every secret's (`material.2`). -/
abbrev Material := HashOutput × SecretOutputs

def parameter (material : Material) : PublicParameter := truncateHash material.1

noncomputable opaque secretOutputsSampleableType : SampleableType SecretOutputs :=
  SampleableType.ofFintype SecretOutputs

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- The value whose first `n` bytes are the public parameter. -/
noncomputable def sampleKeyOutputs : ProbComp HashOutput := $ᵗ HashOutput

/-- This sampling procedure has no master seed as an input: the value of the public parameter, then
the secrets. -/
noncomputable def sampleMaterial : ProbComp Material := do
  let keyOutput ← sampleKeyOutputs
  let outputs ← $ᵗ SecretOutputs
  return (keyOutput, outputs)

/-! ### Derivations and the secrets they give -/

/-- The hash domain of the derivation that gives a secret: the SHAKE256 call of its one-time key,
of its FORS tree, or of the surrogates. -/
def secretDomain : SecretPosition → KeygenDomain
  | .inl (lay, tree, leaf, _) => .ots lay tree leaf
  | .inr (.inl (index, κ, _)) => .fors index κ
  | .inr (.inr _) => .surrogates

/-- The part of the answer of its derivation that a secret is: the chain, the leaf, the part of
the level (`surrogateSlot`). -/
def secretSlot : SecretPosition → Fin shakeSlots
  | .inl (_, _, _, chain) => ⟨chain.val, chain_lt_shakeSlots chain⟩
  | .inr (.inl (_, _, leaf)) => ⟨leaf.val, leaf_lt_shakeSlots leaf⟩
  | .inr (.inr level) => ⟨surrogateSlot level.val, surrogateSlot_lt_shakeSlots level⟩

/-- A secret is named by its derivation and its part. -/
theorem secretDomain_slot_injective {p p' : SecretPosition}
    (hd : secretDomain p = secretDomain p') (hs : secretSlot p = secretSlot p') : p = p' := by
  rcases p with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level <;>
    rcases p' with ⟨lay', tree', leaf', chain'⟩ | ⟨index', κ', leaf'⟩ | level' <;>
    simp only [secretDomain, KeygenDomain.ots.injEq, KeygenDomain.fors.injEq, reduceCtorEq] at hd
  · obtain ⟨rfl, rfl, rfl⟩ := hd
    have := congrArg Fin.val hs
    simp only [secretSlot] at this
    rw [Fin.ext this]
  · obtain ⟨rfl, rfl⟩ := hd
    have := congrArg Fin.val hs
    simp only [secretSlot] at this
    rw [Fin.ext this]
  · have := congrArg Fin.val hs
    simp only [secretSlot] at this
    rw [surrogateSlot_injective this]

theorem truncateHash_toNat (output : HashOutput) :
    (truncateHash output).toNat = output.toNat % 2 ^ digestBits := by
  rw [truncateHash, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem upperHash_toNat (output : HashOutput) :
    (upperHash output).toNat = output.toNat / 2 ^ digestBits % 2 ^ digestBits := by
  rw [upperHash, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-! ### The inputs of the derivations -/

/-- `T || ADRS || S`, the key derivation of the seed (SHAKE256): its answer gives `P` and `SK.prf`.
`T = keyTag` is fixed by the parameters (the tag and the kept height of the top layer): the input is
one table key per seed. -/
def keysInput (seed : MasterSeed) : HashInput := keygenHashInput keyTag .keys seed

/-- The input of the derivation that gives a secret. The chains of a key have the same input, the
leaves of a FORS tree too, and so have the surrogates. -/
def secretInput (seed : MasterSeed) (material : Material) (position : SecretPosition) : HashInput :=
  keygenHashInput (parameter material) (secretDomain position) seed

/-! ### The table of SHAKE256 answers -/

/-- The table of SHAKE256 answers gives the secrets of the material at the seed: the part of a
chain, of a FORS leaf or of a level in the answer of its derivation is the secret of the material. -/
def TableAgreement [ShakeTable] (seed : MasterSeed) (material : Material) : Prop :=
  (∀ lay tree leaf chain, secretOf chain.val (ShakeTable.fn
      (keygenHashInput (parameter material) (.ots lay tree leaf) seed)) =
        truncateHash (material.2 (.inl (lay, tree, leaf, chain)))) ∧
    (∀ index κ leaf, secretOf leaf.val (ShakeTable.fn
      (keygenHashInput (parameter material) (.fors index κ) seed)) =
        truncateHash (material.2 (.inr (.inl (index, κ, leaf))))) ∧
    ∀ level : Fin maxLayerHeight, secretOf (surrogateSlot level.val) (ShakeTable.fn
      (keygenHashInput (parameter material) .surrogates seed)) =
        truncateHash (material.2 (.inr (.inr level)))

/-- The parts of the answer of a derivation that the material fixes: the secrets that the
derivation gives (a surrogate at its part, `surrogateSlot`). The other parts (past the `v` chains,
the `2^a` leaves or the levels of the top layer, which a call does not read) are zero here. -/
noncomputable def materialSlots (outputs : SecretOutputs) :
    KeygenDomain → Fin shakeSlots → Digest
  | .ots lay tree leaf, j =>
      if h : j.val < numChains then
        truncateHash (outputs (.inl (lay, tree, leaf, ⟨j.val, h⟩)))
      else 0
  | .fors index κ, j =>
      if h : j.val < 2 ^ forsHeight then
        truncateHash (outputs (.inr (.inl (index, κ, ⟨j.val, h⟩))))
      else 0
  | .surrogates, j =>
      if h : ∃ level : Fin maxLayerHeight, surrogateSlot level.val = j.val then
        truncateHash (outputs (.inr (.inr (Classical.choose h))))
      else 0
  | .keys, _ => 0

theorem materialSlots_ots (outputs : SecretOutputs) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) :
    materialSlots outputs (.ots lay tree leaf) ⟨chain.val, chain_lt_shakeSlots chain⟩ =
      truncateHash (outputs (.inl (lay, tree, leaf, chain))) := by
  simp only [materialSlots, chain.isLt, ↓reduceDIte, Fin.eta]

theorem materialSlots_fors (outputs : SecretOutputs) (index : Index) (κ : FTree) (leaf : FLeaf) :
    materialSlots outputs (.fors index κ) ⟨leaf.val, leaf_lt_shakeSlots leaf⟩ =
      truncateHash (outputs (.inr (.inl (index, κ, leaf)))) := by
  simp only [materialSlots, leaf.isLt, ↓reduceDIte, Fin.eta]

theorem materialSlots_surrogates (outputs : SecretOutputs) (level : Fin maxLayerHeight) :
    materialSlots outputs .surrogates ⟨surrogateSlot level.val, surrogateSlot_lt_shakeSlots level⟩ =
      truncateHash (outputs (.inr (.inr level))) := by
  have h : ∃ level' : Fin maxLayerHeight, surrogateSlot level'.val = surrogateSlot level.val :=
    ⟨level, rfl⟩
  simp only [materialSlots, dite_eq_left h]
  rw [surrogateSlot_injective (Classical.choose_spec h)]

/-- A table of SHAKE256 answers that gives the secrets of the material, at every seed and every
public parameter: the answer of a derivation input is made of the secrets that it gives. -/
@[reducible] noncomputable def materialTable (material : Material) : ShakeTable where
  fn input :=
    if h : ∃ parameter domain seed, keygenHashInput parameter domain seed = input then
      joinSlots (materialSlots material.2 (Classical.choose (Classical.choose_spec h)))
    else 0

theorem materialTable_fn (material : Material) (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    (materialTable material).fn (keygenHashInput parameter domain seed) =
      joinSlots (materialSlots material.2 domain) := by
  have h : ∃ parameter' domain' seed',
      keygenHashInput parameter' domain' seed' = keygenHashInput parameter domain seed :=
    ⟨parameter, domain, seed, rfl⟩
  show (if h : ∃ parameter' domain' seed',
      keygenHashInput parameter' domain' seed' = keygenHashInput parameter domain seed then
      joinSlots (materialSlots material.2 (Classical.choose (Classical.choose_spec h))) else 0) = _
  rw [dite_eq_left h]
  obtain ⟨seed', hseed⟩ := Classical.choose_spec (Classical.choose_spec h)
  rw [(keygenInput_injective hseed).2.1]

/-- The table of a material agrees with it at every seed. -/
theorem materialTable_agreement (material : Material) (seed : MasterSeed) :
    @TableAgreement _ (materialTable material) seed material := by
  refine ⟨fun lay tree leaf chain => ?_, fun index κ leaf => ?_, fun level => ?_⟩
  · show secretOf chain.val ((materialTable material).fn _) = _
    rw [materialTable_fn, secretOf_joinSlots (chain_lt_shakeSlots chain), materialSlots_ots]
  · show secretOf leaf.val ((materialTable material).fn _) = _
    rw [materialTable_fn, secretOf_joinSlots (leaf_lt_shakeSlots leaf), materialSlots_fors]
  · show secretOf (surrogateSlot level.val) ((materialTable material).fn _) = _
    rw [materialTable_fn, secretOf_joinSlots (surrogateSlot_lt_shakeSlots level),
      materialSlots_surrogates]

/-- The table of SHAKE256 answers gives the material's public parameter and `SK.prf` at the key
derivation of the seed. -/
def KeysAgreement [ShakeTable] (seed : MasterSeed) (material : Material) (prf : HashOutput) : Prop :=
  keyParameter (ShakeTable.fn (keysInput seed)) = parameter material ∧
    keyPrf (ShakeTable.fn (keysInput seed)) = prf

/-- The start of a WOTS+C chain reads the sampled table. -/
theorem eval_ots_prepared [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (material : Material) (h : TableAgreement seed material) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) :
    evalWithAnswerFn f (Seeded.otsStart (parameter material) lay tree leaf chain seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inl (lay, tree, leaf, chain))) := by
  rw [← h.1 lay tree leaf chain]
  exact Completeness.otsSecret_eq f _ lay tree leaf seed chain

/-- The secret of a FORS leaf reads the sampled table. -/
theorem eval_fors_prepared [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (material : Material) (h : TableAgreement seed material) (index : Index) (κ : FTree)
    (leaf : FLeaf) :
    evalWithAnswerFn f (Seeded.forsSecret (parameter material) index κ leaf seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inr (.inl (index, κ, leaf)))) := by
  rw [← h.2.1 index κ leaf]
  exact Completeness.forsSecretValue_eq f _ index κ seed leaf

/-- A surrogate reads the sampled table. -/
theorem surrogate_prepared [ShakeTable] (seed : MasterSeed)
    (material : Material) (h : TableAgreement seed material) (level : Fin maxLayerHeight) :
    Completeness.surrogateValue (parameter material) seed level.val =
      truncateHash (material.2 (.inr (.inr level))) :=
  h.2.2 level

end leanSphincs.Security.SeedModel
