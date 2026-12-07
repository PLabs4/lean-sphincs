module

public import leanSphincs.Proof.Seed.Guess
public import leanSphincs.Proof.Seed.Slots
public import leanSphincs.Proof.Scheme.Recovery

@[expose] public section

/-!
Seed-independent prepared key material and its exact oracle programming interface.

A *secret* is the start of one WOTS+C chain, the secret of one FORS leaf or a surrogate. The chain
starts and the FORS secrets are derived with SHAKE256, `s = secretsPerHash` per call: the starts of
the chains `s g .. s g + s - 1` of a one-time key, and the secrets of the leaves `s g .. s g + s - 1`
of a FORS tree, are the `s` parts of one call (`secretOf`, `Seed/Slots.lean`). A surrogate is one
Keccak-256 derivation (its first `n` bytes, `n = hashBytes`).

The material holds the 256-bit answer of the parameter derivation `tag || S || 0` (the public
parameter is its first `n` bytes) and one 256-bit value per secret; the secret is its first
`n` bytes (`truncateHash`), as for a scheme with one derivation per secret. Two things are prepared from
it.

* The Keccak-256 cache is programmed at the seed (`programCache`): the parameter derivation, the
  surrogates (`derivedOutput`) and `SK.prf`, the answer of `tag || S || 1`, a separate
  value that the seed-free game never reads.
* The answers of SHAKE256 are a table (`ShakeTable`, `Scheme/Table.lean`), which agrees with the
  material when the parts of its answers at the derivations of the seed are the secrets of the
  material (`TableAgreement`). The parts of one answer are independent: the answer is the same thing
  as its `s` parts (`slotEquiv`), so a uniform answer gives `s` uniform secrets, and revealing one of
  them says nothing of the others. `materialTable` is a table that agrees with a given material at
  every seed.

This module defines and verifies the programming operation. It does not assume that an existing
honest-game cache is independent of the master seed or already has the prepared distribution.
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

/-- The Keccak-256 derivations at the public parameter, one hash each: the surrogates. -/
abbrev Derivation := Fin maxLayerHeight
abbrev DerivedOutputs := Derivation → HashOutput

noncomputable instance derivedOutputsFintype : Fintype DerivedOutputs := Pi.instFintype

attribute [local instance] Classical.propDecidable

/-- Full 256-bit values are retained, including the bits that the scheme does not read: the parameter
derivation's (`material.1`) and every secret's (`material.2`). -/
abbrev Material := HashOutput × SecretOutputs

def parameter (material : Material) : PublicParameter := truncateHash material.1

noncomputable opaque secretOutputsSampleableType : SampleableType SecretOutputs :=
  SampleableType.ofFintype SecretOutputs

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- The answer of the parameter derivation. -/
noncomputable def sampleKeyOutputs : ProbComp HashOutput := $ᵗ HashOutput

/-- This sampling procedure has no master seed as an input: the answer of the parameter derivation,
then the secrets. -/
noncomputable def sampleMaterial : ProbComp Material := do
  let keyOutput ← sampleKeyOutputs
  let outputs ← $ᵗ SecretOutputs
  return (keyOutput, outputs)

/-! ### Derivations and the secrets they give -/

/-- The hash domain of a Keccak-256 derivation. -/
def derivationDomain (level : Derivation) : KeygenDomain := .surrogate level

theorem derivationDomain_injective : Function.Injective derivationDomain := by
  intro left right h
  simpa only [derivationDomain, KeygenDomain.surrogate.injEq] using h

/-- The hash domain of the derivation that gives a secret: the SHAKE256 call of its group of chains
or of FORS leaves, the Keccak-256 call of a surrogate. -/
def secretDomain : SecretPosition → KeygenDomain
  | .inl (lay, tree, leaf, chain) => .ots lay tree leaf (chainGroup chain)
  | .inr (.inl (index, κ, leaf)) => .fors index κ (leafGroup leaf)
  | .inr (.inr level) => .surrogate level

theorem truncateHash_toNat (output : HashOutput) :
    (truncateHash output).toNat = output.toNat % 2 ^ digestBits := by
  rw [truncateHash, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem upperHash_toNat (output : HashOutput) :
    (upperHash output).toNat = output.toNat / 2 ^ digestBits % 2 ^ digestBits := by
  rw [upperHash, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-! ### The answers of the Keccak-256 derivations -/

/-- The answer of each Keccak-256 derivation: the full value of its surrogate. -/
def derivedOutput (outputs : SecretOutputs) : Derivation → HashOutput :=
  fun level => outputs (.inr (.inr level))

/-! ### Programming the cache -/

/-- `tag || S || 0`, the derivation of the public parameter. -/
def parameterInput (seed : MasterSeed) : HashInput := seedHashInput seed 0

/-- `tag || S || 1`, the derivation of `SK.prf`. -/
def prfInput (seed : MasterSeed) : HashInput := seedHashInput seed 1

/-- The input of a Keccak-256 derivation at the public parameter of the material. -/
def derivationInput (seed : MasterSeed) (material : Material) (derivation : Derivation) : HashInput :=
  keygenHashInput (parameter material) (derivationDomain derivation) seed

/-- The input of the derivation that gives a secret. The chains of a group have the same input. -/
def secretInput (seed : MasterSeed) (material : Material) (position : SecretPosition) : HashInput :=
  keygenHashInput (parameter material) (secretDomain position) seed

theorem derivationInput_injective (seed : MasterSeed) (material : Material) :
    Function.Injective (derivationInput seed material) := by
  intro left right h
  exact derivationDomain_injective (keygenInput_injective h).2.1

theorem derivationInput_ne_seedHashInput (seed seed' : MasterSeed) (material : Material)
    (derivation : Derivation) (domain : UInt8) :
    derivationInput seed material derivation ≠ seedHashInput seed' domain := by
  intro h
  have := congrArg List.length h
  rw [derivationInput, keygenHashInput_length', seedHashInput_length] at this
  omega

theorem secretInput_ne_seedHashInput (seed seed' : MasterSeed) (material : Material)
    (position : SecretPosition) (domain : UInt8) :
    secretInput seed material position ≠ seedHashInput seed' domain := by
  intro h
  have := congrArg List.length h
  rw [secretInput, keygenHashInput_length', seedHashInput_length] at this
  omega

theorem parameterInput_ne_prfInput (seed : MasterSeed) : parameterInput seed ≠ prfInput seed := by
  intro h
  have := (seedHashInput_injective h).2
  exact absurd this (by decide)

/-- Program the parameter, `SK.prf` and every surrogate over a base cache. This
definition overwrites its specified entries; a later lemma explicitly requires those entries fresh to
preserve the base. -/
noncomputable def programCache (base : QueryCache HashSpec) (seed : MasterSeed)
    (material : Material) (prf : HashOutput) : QueryCache HashSpec := QueryCache.ofFn fun input =>
  if input = parameterInput seed then some material.1
  else if input = prfInput seed then some prf
  else if h : ∃ derivation, input = derivationInput seed material derivation then
    some (derivedOutput material.2 (Classical.choose h))
  else base input

theorem programCache_parameter (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) : programCache base seed material prf (parameterInput seed) = some material.1 := by
  simp [programCache]

theorem programCache_prf (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) : programCache base seed material prf (prfInput seed) = some prf := by
  rw [programCache, QueryCache.ofFn_apply, ite_eq_right (parameterInput_ne_prfInput seed).symm,
    ite_eq_left rfl]

theorem programCache_derivation (base : QueryCache HashSpec) (seed : MasterSeed)
    (material : Material) (prf : HashOutput) (derivation : Derivation) :
    programCache base seed material prf (derivationInput seed material derivation) =
      some (derivedOutput material.2 derivation) := by
  rw [programCache, QueryCache.ofFn_apply, ite_eq_right (show derivationInput seed material derivation ≠ parameterInput seed from
      derivationInput_ne_seedHashInput seed seed material derivation 0),
    ite_eq_right (show derivationInput seed material derivation ≠ prfInput seed from
      derivationInput_ne_seedHashInput seed seed material derivation 1)]
  have h : ∃ other, derivationInput seed material derivation = derivationInput seed material other :=
    ⟨derivation, rfl⟩
  rw [dite_eq_left h]
  exact congrArg (fun p => some (derivedOutput material.2 p))
    (derivationInput_injective seed material (Classical.choose_spec h).symm)

/-- Precisely the addressed parameter, `SK.prf` and surrogate entries are programmed;
other seed-bearing inputs are left alone, including derivations under any other public parameter. -/
theorem programCache_other (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) (input : HashInput) (hparameter : input ≠ parameterInput seed)
    (hprf : input ≠ prfInput seed)
    (hsecret : ∀ position, input ≠ secretInput seed material position) :
    programCache base seed material prf input = base input := by
  simp only [programCache, QueryCache.ofFn_apply, hparameter, hprf, ↓reduceIte]
  refine dite_eq_right ?_
  rintro ⟨derivation, hd⟩
  exact hsecret (.inr (.inr derivation)) hd

/-- An input that is none of the programmed ones reads the base cache. -/
theorem programCache_miss (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) (input : HashInput) (hparameter : input ≠ parameterInput seed)
    (hprf : input ≠ prfInput seed)
    (hderivation : ∀ derivation, input ≠ derivationInput seed material derivation) :
    programCache base seed material prf input = base input := by
  simp only [programCache, QueryCache.ofFn_apply, hparameter, hprf, ↓reduceIte]
  refine dite_eq_right ?_
  rintro ⟨derivation, hd⟩
  exact hderivation derivation hd

def AgreeOutsideSeed (seed : MasterSeed) (left right : QueryCache HashSpec) : Prop :=
  ∀ input, ¬SeedGuess.SeedHit input seed → left input = right input

/-- Programming cannot affect an input that fails the exact hidden-seed predicate. -/
theorem programCache_agreeOutside (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) : AgreeOutsideSeed seed (programCache base seed material prf) base := by
  intro input hnot
  apply programCache_other
  · intro heq
    exact hnot (Or.inr ⟨0, heq.symm⟩)
  · intro heq
    exact hnot (Or.inr ⟨1, heq.symm⟩)
  · intro position heq
    exact hnot (Or.inl ⟨parameter material, secretDomain position, heq.symm⟩)

/-- The programmed entries depend on the parameter derivation and the surrogates of
the material alone. -/
theorem programCache_congr (base : QueryCache HashSpec) (seed : MasterSeed) (material material' : Material)
    (prf : HashOutput) (h1 : material.1 = material'.1)
    (h2 : ∀ level, material.2 (.inr (.inr level)) = material'.2 (.inr (.inr level))) :
    programCache base seed material prf = programCache base seed material' prf := by
  have hinput : derivationInput seed material = derivationInput seed material' := by
    funext derivation
    simp only [derivationInput, parameter, h1]
  refine QueryCache.ext fun input => ?_
  simp only [programCache, QueryCache.ofFn_apply, hinput, h1, derivedOutput, h2]

/-- The concrete verifier never touches a programmed derivation entry. -/
theorem programCache_verifier (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) (p : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    programCache base seed material prf (tweakableHashInput p domain payload) =
      base (tweakableHashInput p domain payload) := by
  apply programCache_agreeOutside
  rintro (⟨p', domain', heq⟩ | ⟨domain', heq⟩)
  · exact keygenInput_ne_hashInput p' p domain' domain seed payload heq
  · have := congrArg List.length heq
    rw [seedHashInput_length, tweakableHashInput_length'] at this
    have := hashBytes_eq
    omega

/-! ### The table of SHAKE256 answers -/

/-- The table of SHAKE256 answers gives the secrets of the material at the seed: the part of a
chain or of a FORS leaf in the answer of the derivation of its group is the secret of the material. -/
def TableAgreement [ShakeTable] (seed : MasterSeed) (material : Material) : Prop :=
  (∀ lay tree leaf chain, secretOf chain.val (ShakeTable.fn
      (keygenHashInput (parameter material) (.ots lay tree leaf (chainGroup chain)) seed)) =
        truncateHash (material.2 (.inl (lay, tree, leaf, chain)))) ∧
    ∀ index κ leaf, secretOf leaf.val (ShakeTable.fn
      (keygenHashInput (parameter material) (.fors index κ (leafGroup leaf)) seed)) =
        truncateHash (material.2 (.inr (.inl (index, κ, leaf))))

/-- The parts of the answer of a derivation that the material fixes: the secrets of its group. The
last group of a one-time key or of a FORS tree may be short; its other parts are zero here. -/
noncomputable def materialSlots (outputs : SecretOutputs) :
    KeygenDomain → Fin secretsPerHash → Digest
  | .ots lay tree leaf group, j =>
      if h : secretsPerHash * group.val + j.val < numChains then
        truncateHash (outputs (.inl (lay, tree, leaf, ⟨secretsPerHash * group.val + j.val, h⟩)))
      else 0
  | .fors index κ group, j =>
      if h : secretsPerHash * group.val + j.val < 2 ^ forsHeight then
        truncateHash (outputs (.inr (.inl (index, κ, ⟨secretsPerHash * group.val + j.val, h⟩))))
      else 0
  | .surrogate _, _ => 0

theorem materialSlots_ots (outputs : SecretOutputs) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) :
    materialSlots outputs (.ots lay tree leaf (chainGroup chain))
        ⟨chain.val % secretsPerHash, Nat.mod_lt _ secretsPerHash_pos⟩ =
      truncateHash (outputs (.inl (lay, tree, leaf, chain))) := by
  have h : secretsPerHash * (chain.val / secretsPerHash) + chain.val % secretsPerHash = chain.val :=
    Nat.div_add_mod _ _
  simp only [materialSlots, chainGroup, h, chain.isLt, ↓reduceDIte, Fin.eta]

theorem materialSlots_fors (outputs : SecretOutputs) (index : Index) (κ : FTree) (leaf : FLeaf) :
    materialSlots outputs (.fors index κ (leafGroup leaf))
        ⟨leaf.val % secretsPerHash, Nat.mod_lt _ secretsPerHash_pos⟩ =
      truncateHash (outputs (.inr (.inl (index, κ, leaf)))) := by
  have h : secretsPerHash * (leaf.val / secretsPerHash) + leaf.val % secretsPerHash = leaf.val :=
    Nat.div_add_mod _ _
  simp only [materialSlots, leafGroup, h, leaf.isLt, ↓reduceDIte, Fin.eta]

/-- A table of SHAKE256 answers that gives the secrets of the material, at every seed and every
public parameter: the answer of a derivation input is made of the secrets of its group. -/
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
  refine ⟨fun lay tree leaf chain => ?_, fun index κ leaf => ?_⟩
  · show secretOf chain.val ((materialTable material).fn _) = _
    rw [materialTable_fn, secretOf_joinSlots, materialSlots_ots]
  · show secretOf leaf.val ((materialTable material).fn _) = _
    rw [materialTable_fn, secretOf_joinSlots, materialSlots_fors]

/-- An answer function and the table of SHAKE256 answers extend the prepared material: the
parameter and the surrogates in the answer function, the chain starts and the FORS
secrets in the table. -/
def PreparedAgreement [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (material : Material) : Prop :=
  f (parameterInput seed) = material.1 ∧
    (∀ derivation, f (derivationInput seed material derivation) = derivedOutput material.2 derivation) ∧
    TableAgreement seed material

/-- The start of a WOTS+C chain reads the sampled table. -/
theorem eval_ots_prepared [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (material : Material) (h : PreparedAgreement f seed material) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) :
    evalWithAnswerFn f (Seeded.otsStart (parameter material) lay tree leaf chain seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inl (lay, tree, leaf, chain))) := by
  rw [← h.2.2.1 lay tree leaf chain]
  exact Completeness.otsSecret_eq f _ lay tree leaf seed chain

/-- The secret of a FORS leaf reads the sampled table. -/
theorem eval_fors_prepared [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (material : Material) (h : PreparedAgreement f seed material) (index : Index) (κ : FTree)
    (leaf : FLeaf) :
    evalWithAnswerFn f (Seeded.forsSecret (parameter material) index κ leaf seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inr (.inl (index, κ, leaf)))) := by
  rw [← h.2.2.2 index κ leaf]
  exact Completeness.forsSecretValue_eq f _ index κ seed leaf

/-- A surrogate reads the sampled table. -/
theorem eval_surrogate_prepared [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (material : Material) (h : PreparedAgreement f seed material) (level : Fin maxLayerHeight) :
    evalWithAnswerFn f (deriveKey (parameter material) (.surrogate level) seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inr (.inr level))) := by
  rw [Completeness.eval_deriveKey]
  exact congrArg truncateHash (h.2.1 level)

end leanSphincs.Security.SeedModel
