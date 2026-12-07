module

public import leanSphincs.Proof.Reduction.Absorb

@[expose] public section

/-!
# Exchanging the secrets of the seed with the table of SHAKE256 answers

In a one-oracle game at a table `gs` of SHAKE256 answers, the honest parties read their secrets off
`gs` at the derivations of the seed, and the absorbed adversary holds the whole table. Over a uniform
table and uniform material, this file exchanges the two: the parts of the answers of the seed's
derivations that are secrets (`slotOf`, at a seed and a public parameter) are swapped with the
secrets of the material (`swapOut`, `swapIn`). The exchange is an involution of the pairs (table,
secrets), so it keeps their uniform law (`evalDist_swap`). After it, the material is independent of
the table that the adversary reads, and the table agrees with the material at the seed
(`swapOut_agreement`); the two tables differ only at the derivations of the seed (`swapOut_other`).

Only the parts of an answer that are secrets are exchanged: the other parts of the last answer of a
FORS tree (`2^a mod s` secrets) stay in the table, and the bits of a 256-bit material value above
its secret stay in the material (`setLow`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Absorb

variable [Params]

open Short SeedModel

attribute [local instance] Classical.propDecidable

/-! ### The low bits of a 256-bit value -/

theorem digestBits_le_hashOutputBits : digestBits ≤ hashOutputBits := digestBits_le_output

/-- `v` with its first `n` bytes replaced by `d`. -/
def setLow (v : HashOutput) (d : Digest) : HashOutput :=
  BitVec.ofNat hashOutputBits (v.toNat / 2 ^ digestBits * 2 ^ digestBits + d.toNat)

theorem setLow_toNat (v : HashOutput) (d : Digest) :
    (setLow v d).toNat = v.toNat / 2 ^ digestBits * 2 ^ digestBits + d.toNat := by
  rw [setLow, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hD := digestBits_le_hashOutputBits
  have hv := v.isLt
  have hd := d.isLt
  have hsplit : 2 ^ hashOutputBits = 2 ^ (hashOutputBits - digestBits) * 2 ^ digestBits := by
    rw [← pow_add, Nat.sub_add_cancel hD]
  have hq : v.toNat / 2 ^ digestBits < 2 ^ (hashOutputBits - digestBits) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hsplit]
    exact hv
  have : (v.toNat / 2 ^ digestBits + 1) * 2 ^ digestBits ≤ 2 ^ hashOutputBits := by
    rw [hsplit]
    exact Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul, one_mul] at this
  omega

theorem truncateHash_setLow (v : HashOutput) (d : Digest) : truncateHash (setLow v d) = d := by
  apply BitVec.eq_of_toNat_eq
  rw [truncateHash_toNat, setLow_toNat, Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt d.isLt

theorem setLow_setLow_truncateHash (v : HashOutput) (d : Digest) :
    setLow (setLow v d) (truncateHash v) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [setLow_toNat, setLow_toNat, truncateHash_toNat]
  have hd := d.isLt
  have h1 : (v.toNat / 2 ^ digestBits * 2 ^ digestBits + d.toNat) / 2 ^ digestBits =
      v.toNat / 2 ^ digestBits := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hd, Nat.zero_add]
  rw [h1, Nat.mul_comm, Nat.div_add_mod]

/-! ### The secret parts of the answers of the seed's derivations -/

theorem keygen_short (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    IsShort (keygenHashInput parameter domain seed) := by
  have := bound_ge; have := hashBytes_eq
  simp only [IsShort, keygenHashInput_length]
  omega

/-- The input of the derivation of a secret, as a short input. -/
def shortOf (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    TwoOracles.ShortIn IsShort :=
  ⟨keygenHashInput parameter domain seed, keygen_short parameter domain seed⟩

/-- The part `i mod s` of an answer. -/
def slotIndex (i : Nat) : Fin secretsPerHash := ⟨i % secretsPerHash, Nat.mod_lt _ secretsPerHash_pos⟩

/-- Where a secret is in the table: the input of the derivation of its group, at a seed and a public
parameter, and its part of the answer. The surrogates are not in the table. -/
def slotOf (seed : MasterSeed) (parameter : PublicParameter) :
    SecretPosition → Option (TwoOracles.ShortIn IsShort × Fin secretsPerHash)
  | .inl (lay, tree, leaf, chain) =>
      some (shortOf parameter (.ots lay tree leaf (chainGroup chain)) seed, slotIndex chain.val)
  | .inr (.inl (index, κ, leaf)) =>
      some (shortOf parameter (.fors index κ (leafGroup leaf)) seed, slotIndex leaf.val)
  | .inr (.inr _) => none

theorem eq_of_group_slot {a b : Nat} (hg : a / secretsPerHash = b / secretsPerHash)
    (hs : a % secretsPerHash = b % secretsPerHash) : a = b := by
  rw [← Nat.div_add_mod a secretsPerHash, ← Nat.div_add_mod b secretsPerHash, hg, hs]

theorem slotOf_injective (seed : MasterSeed) (parameter : PublicParameter) {p p' : SecretPosition}
    {slot : TwoOracles.ShortIn IsShort × Fin secretsPerHash} (h : slotOf seed parameter p = some slot)
    (h' : slotOf seed parameter p' = some slot) : p = p' := by
  rcases p with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level <;>
    rcases p' with ⟨lay', tree', leaf', chain'⟩ | ⟨index', κ', leaf'⟩ | level' <;>
    simp only [slotOf, reduceCtorEq, Option.some.injEq] at h h' <;> subst h <;>
    simp only [Prod.mk.injEq, shortOf, Subtype.mk.injEq, slotIndex, Fin.mk.injEq] at h'
  · obtain ⟨hin, hslot⟩ := h'
    obtain ⟨-, hdom, -⟩ := keygenInput_injective hin
    simp only [KeygenDomain.ots.injEq, chainGroup, Fin.mk.injEq] at hdom
    obtain ⟨rfl, rfl, rfl, hg⟩ := hdom
    rw [Fin.ext (eq_of_group_slot hg hslot)]
  · obtain ⟨hin, -⟩ := h'
    exact absurd (keygenInput_injective hin).2.1 (by simp)
  · obtain ⟨hin, -⟩ := h'
    exact absurd (keygenInput_injective hin).2.1 (by simp)
  · obtain ⟨hin, hslot⟩ := h'
    obtain ⟨-, hdom, -⟩ := keygenInput_injective hin
    simp only [KeygenDomain.fors.injEq, leafGroup, Fin.mk.injEq] at hdom
    obtain ⟨rfl, rfl, hg⟩ := hdom
    rw [Fin.ext (eq_of_group_slot hg hslot)]

/-! ### The exchange -/

variable (seed : MasterSeed) (parameter : PublicParameter)

/-- The table with the secrets of the material in place of the secret parts of the answers of the
seed's derivations. -/
noncomputable def swapOut (gs : STab) (outs : SecretOutputs) : STab := fun input =>
  joinSlots fun j =>
    if h : ∃ p, slotOf seed parameter p = some (input, j) then truncateHash (outs (Classical.choose h))
    else slotEquiv (gs input) j

/-- The material with the secret parts of the answers of the seed's derivations in place of its
secrets (their first `n` bytes; the rest of each 256-bit value is kept). -/
noncomputable def swapIn (gs : STab) (outs : SecretOutputs) : SecretOutputs := fun p =>
  match slotOf seed parameter p with
  | some (input, j) => setLow (outs p) (slotEquiv (gs input) j)
  | none => outs p

theorem slotEquiv_swapOut (gs : STab) (outs : SecretOutputs) (input : TwoOracles.ShortIn IsShort)
    (j : Fin secretsPerHash) :
    slotEquiv (swapOut seed parameter gs outs input) j =
      if h : ∃ p, slotOf seed parameter p = some (input, j) then truncateHash (outs (Classical.choose h))
      else slotEquiv (gs input) j := by
  rw [swapOut, slotEquiv_joinSlots]

theorem swapOut_slot (gs : STab) (outs : SecretOutputs) {p : SecretPosition}
    {input : TwoOracles.ShortIn IsShort} {j : Fin secretsPerHash} (hp : slotOf seed parameter p = some (input, j)) :
    slotEquiv (swapOut seed parameter gs outs input) j = truncateHash (outs p) := by
  have h : ∃ p, slotOf seed parameter p = some (input, j) := ⟨p, hp⟩
  rw [slotEquiv_swapOut, dite_eq_left h, slotOf_injective seed parameter (Classical.choose_spec h) hp]

theorem swapOut_swapOut (gs : STab) (outs : SecretOutputs) :
    swapOut seed parameter (swapOut seed parameter gs outs) (swapIn seed parameter gs outs) = gs := by
  funext input
  rw [← joinSlots_slotEquiv (gs input), swapOut]
  congr 1
  funext j
  by_cases h : ∃ p, slotOf seed parameter p = some (input, j)
  · rw [dite_eq_left h]
    have hp := Classical.choose_spec h
    simp only [swapIn, hp, truncateHash_setLow]
  · rw [dite_eq_right h, slotEquiv_swapOut, dite_eq_right h]

theorem swapIn_swapIn (gs : STab) (outs : SecretOutputs) :
    swapIn seed parameter (swapOut seed parameter gs outs) (swapIn seed parameter gs outs) = outs := by
  funext p
  cases hp : slotOf seed parameter p with
  | none => simp only [swapIn, hp]
  | some slot =>
      obtain ⟨input, j⟩ := slot
      simp only [swapIn, hp, swapOut_slot seed parameter gs outs hp]
      exact setLow_setLow_truncateHash _ _

/-- The exchange of the secret parts of the table and the secrets of the material. -/
noncomputable def swapPairs (pair : STab × SecretOutputs) : STab × SecretOutputs :=
  (swapOut seed parameter pair.1 pair.2, swapIn seed parameter pair.1 pair.2)

theorem swapPairs_involutive : Function.Involutive (swapPairs seed parameter) := by
  intro pair
  simp only [swapPairs, swapOut_swapOut, swapIn_swapIn]

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- **The exchange keeps the uniform law.** Averaging over a uniform table and uniform secrets,
reading the material off the table at the seed is reading the table off the material. -/
theorem evalDist_swap {β : Type} (K : STab → SecretOutputs → ProbComp β) :
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      K gs (swapIn seed parameter gs outs)) =ᵈ
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      K (swapOut seed parameter gs outs) outs) := by
  let : SampleableType (STab × SecretOutputs) := SampleableType.ofFintype _
  have hpair := SeedCoupling.evalDist_independent_uniform_pair (α := STab) (β := SecretOutputs)
  have hpairs : ∀ (L : STab × SecretOutputs → ProbComp β),
      (do
        let gs ← ($ᵗ STab : ProbComp STab)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        L (gs, outs)) =ᵈ (($ᵗ (STab × SecretOutputs) : ProbComp _) >>= L) := by
    intro L
    calc _ = ((do
          let gs ← ($ᵗ STab : ProbComp STab)
          let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
          pure (gs, outs)) >>= L) := by simp only [bind_assoc, pure_bind]
      _ =ᵈ _ := hpair.bind_left L
  have hswap : (swapPairs seed parameter <$>
      ($ᵗ (STab × SecretOutputs) : ProbComp (STab × SecretOutputs))) =ᵈ
      ($ᵗ (STab × SecretOutputs) : ProbComp (STab × SecretOutputs)) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (swapPairs_involutive seed parameter).bijective
  let K' : STab × SecretOutputs → ProbComp β := fun pair => K (swapOut seed parameter pair.1 pair.2) pair.2
  have hleft : ∀ gs outs, K gs (swapIn seed parameter gs outs) = K' (swapPairs seed parameter (gs, outs)) := by
    intro gs outs
    simp only [K', swapPairs, swapOut_swapOut]
  simp only [hleft]
  refine (hpairs (fun pair => K' (swapPairs seed parameter pair))).trans
    (EvalDistEq.trans ?_ (hpairs (fun pair => K' pair)).symm)
  calc _ = ((swapPairs seed parameter <$> ($ᵗ (STab × SecretOutputs) : ProbComp _)) >>= K') := by
        rw [bind_map_left]
    _ =ᵈ _ := hswap.bind_left K'

/-! ### The exchanged table -/

/-- The exchanged table agrees with the material at the seed. -/
theorem swapOut_agreement (gs : STab) (material : Material) :
    @TableAgreement _ (tableOf (swapOut seed (SeedModel.parameter material) gs material.2)) seed material := by
  refine ⟨fun lay tree leaf chain => ?_, fun index κ leaf => ?_⟩
  · show secretOf chain.val ((tableOf _).fn _) = _
    rw [tableOf_fn _ (keygen_short _ _ _), secretOf_eq]
    exact swapOut_slot seed _ gs material.2 (p := .inl (lay, tree, leaf, chain)) rfl
  · show secretOf leaf.val ((tableOf _).fn _) = _
    rw [tableOf_fn _ (keygen_short _ _ _), secretOf_eq]
    exact swapOut_slot seed _ gs material.2 (p := .inr (.inl (index, κ, leaf))) rfl

/-- Off the derivations of the seed, the exchanged table is the table. -/
theorem swapOut_other (gs : STab) (outs : SecretOutputs) (input : TwoOracles.ShortIn IsShort)
    (hinput : ¬SeedGuess.SeedHit input.1 seed) : swapOut seed parameter gs outs input = gs input := by
  rw [← joinSlots_slotEquiv (gs input), swapOut]
  congr 1
  funext j
  rw [dite_eq_right]
  rintro ⟨p, hp⟩
  apply hinput
  rcases p with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level <;>
    simp only [slotOf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
  · exact ⟨parameter, _, congrArg Subtype.val hp.1⟩
  · exact ⟨parameter, _, congrArg Subtype.val hp.1⟩

/-- The material with the table's parts: the parameter and the surrogates are kept. -/
theorem programCache_swapIn (gs : STab) (material : Material) :
    programCache ∅ seed (material.1, swapIn seed parameter gs material.2) =
      programCache ∅ seed material :=
  programCache_congr ∅ seed _ material rfl fun level => by simp only [swapIn, slotOf]

/-- Off the derivations of the seed at the parameter, the exchanged table is the table. -/
theorem swapOut_off (gs : STab) (outs : SecretOutputs) (input : TwoOracles.ShortIn IsShort)
    (hinput : ∀ domain, input.1 ≠ keygenHashInput parameter domain seed) :
    swapOut seed parameter gs outs input = gs input := by
  rw [← joinSlots_slotEquiv (gs input), swapOut]
  congr 1
  funext j
  rw [dite_eq_right]
  rintro ⟨p, hp⟩
  rcases p with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level <;>
    simp only [slotOf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
  · exact hinput _ (congrArg Subtype.val hp.1).symm
  · exact hinput _ (congrArg Subtype.val hp.1).symm

/-- The table of SHAKE256 answers of the exchange reads the given secrets at the seed. -/
theorem secretOf_swapOut_ots (gs : STab) (outs : SecretOutputs) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) :
    secretOf chain.val ((tableOf (swapOut seed parameter gs outs)).fn
      (keygenHashInput parameter (.ots lay tree leaf (chainGroup chain)) seed)) =
        truncateHash (outs (.inl (lay, tree, leaf, chain))) := by
  rw [tableOf_fn _ (keygen_short _ _ _), secretOf_eq]
  exact swapOut_slot seed parameter gs outs (p := .inl (lay, tree, leaf, chain)) rfl

theorem secretOf_swapOut_fors (gs : STab) (outs : SecretOutputs) (index : Index) (κ : FTree)
    (leaf : FLeaf) :
    secretOf leaf.val ((tableOf (swapOut seed parameter gs outs)).fn
      (keygenHashInput parameter (.fors index κ (leafGroup leaf)) seed)) =
        truncateHash (outs (.inr (.inl (index, κ, leaf)))) := by
  rw [tableOf_fn _ (keygen_short _ _ _), secretOf_eq]
  exact swapOut_slot seed parameter gs outs (p := .inr (.inl (index, κ, leaf))) rfl

/-! ### The key derivation -/

/-- The key derivation of the seed, as a short input. -/
def keysShort : TwoOracles.ShortIn IsShort := shortOf keyTag .keys seed

/-- The table with the answer `keys` at the key derivation of the seed. -/
noncomputable def setKeys (gs : STab) (keys : ShakeOutput) : STab :=
  Function.update gs (keysShort seed) keys

/-- The key derivation is no derivation of a secret. -/
theorem slotOf_ne_keys {p : SecretPosition} {slot : TwoOracles.ShortIn IsShort × Fin secretsPerHash}
    (h : slotOf seed parameter p = some slot) : slot.1 ≠ keysShort seed := by
  intro heq
  rcases p with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level <;>
    simp only [slotOf, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp only [shortOf, keysShort, Subtype.mk.injEq] at heq <;>
    exact absurd (keygenInput_injective heq).2.1 (by simp)

/-- The exchange of the secrets leaves the answer of the key derivation. -/
theorem swapOut_keys (gs : STab) (outs : SecretOutputs) :
    swapOut seed parameter gs outs (keysShort seed) = gs (keysShort seed) := by
  rw [← joinSlots_slotEquiv (gs (keysShort seed)), swapOut]
  congr 1
  funext j
  rw [dite_eq_right]
  rintro ⟨p, hp⟩
  exact slotOf_ne_keys seed parameter hp rfl

theorem setKeys_keys (gs : STab) (keys : ShakeOutput) : setKeys seed gs keys (keysShort seed) = keys :=
  Function.update_self _ _ _

theorem setKeys_other (gs : STab) (keys : ShakeOutput) {input : TwoOracles.ShortIn IsShort}
    (h : input ≠ keysShort seed) : setKeys seed gs keys input = gs input :=
  Function.update_of_ne h _ _

/-- The secrets read off a table do not see its key answer. -/
theorem swapIn_setKeys (gs : STab) (keys : ShakeOutput) (outs : SecretOutputs) :
    swapIn seed parameter (setKeys seed gs keys) outs = swapIn seed parameter gs outs := by
  funext p
  cases hp : slotOf seed parameter p with
  | none => simp only [swapIn, hp]
  | some slot =>
      obtain ⟨input, j⟩ := slot
      simp only [swapIn, hp, setKeys_other seed gs keys (slotOf_ne_keys seed parameter hp)]

/-- The table with the secrets of the material and the given key answer at the seed agrees with the
material at the seed. -/
theorem setKeys_agreement (gs : STab) (material : Material) (keys : ShakeOutput) :
    @TableAgreement _ (tableOf (setKeys seed (swapOut seed (SeedModel.parameter material) gs material.2) keys))
      seed material := by
  refine ⟨fun lay tree leaf chain => ?_, fun index κ leaf => ?_⟩
  · show secretOf chain.val ((tableOf _).fn _) = _
    have hne : (⟨keygenHashInput (SeedModel.parameter material) (.ots lay tree leaf (chainGroup chain)) seed,
        keygen_short _ _ _⟩ : TwoOracles.ShortIn IsShort) ≠ keysShort seed :=
      slotOf_ne_keys seed _ (p := .inl (lay, tree, leaf, chain)) rfl
    rw [tableOf_fn _ (keygen_short _ _ _), secretOf_eq, setKeys, Function.update_apply]
    simp only [hne, ↓reduceIte]
    exact swapOut_slot seed _ gs material.2 (p := .inl (lay, tree, leaf, chain)) rfl
  · show secretOf leaf.val ((tableOf _).fn _) = _
    have hne : (⟨keygenHashInput (SeedModel.parameter material) (.fors index κ (leafGroup leaf)) seed,
        keygen_short _ _ _⟩ : TwoOracles.ShortIn IsShort) ≠ keysShort seed :=
      slotOf_ne_keys seed _ (p := .inr (.inl (index, κ, leaf))) rfl
    rw [tableOf_fn _ (keygen_short _ _ _), secretOf_eq, setKeys, Function.update_apply]
    simp only [hne, ↓reduceIte]
    exact swapOut_slot seed _ gs material.2 (p := .inr (.inl (index, κ, leaf))) rfl

/-- The key answer of the table is the given one. -/
theorem fn_keysInput_setKeys (gs : STab) (keys : ShakeOutput) :
    (tableOf (setKeys seed gs keys)).fn (keysInput seed) = keys := by
  rw [keysInput, tableOf_fn _ (keygen_short _ _ _)]
  exact setKeys_keys seed gs keys

/-- The key answer is not read at the other derivations of the seed. -/
theorem tableOf_setKeys_keygen (gs : STab) (keys : ShakeOutput) {parameter' : PublicParameter}
    {domain : KeygenDomain} (hd : domain ≠ .keys) :
    (tableOf (setKeys seed gs keys)).fn (keygenHashInput parameter' domain seed) =
      (tableOf gs).fn (keygenHashInput parameter' domain seed) := by
  rw [tableOf_fn _ (keygen_short _ _ _), tableOf_fn _ (keygen_short _ _ _)]
  refine setKeys_other seed gs keys fun h => hd ?_
  simp only [keysShort, shortOf, Subtype.mk.injEq] at h
  exact (keygenInput_injective h).2.1

/-- Off the derivations of the seed, the table with the secrets and the key answer at the seed is the
table. -/
theorem setKeys_swapOut_other (gs : STab) (outs : SecretOutputs) (keys : ShakeOutput)
    (input : TwoOracles.ShortIn IsShort) (hinput : ¬SeedGuess.SeedHit input.1 seed) :
    setKeys seed (swapOut seed parameter gs outs) keys input = gs input := by
  rw [setKeys_other seed _ _ (fun h => hinput ⟨keyTag, .keys, (congrArg Subtype.val h).symm⟩),
    swapOut_other seed parameter gs outs input hinput]

/-- Exchanging the secret parts of a uniform table with uniform secrets leaves it uniform. -/
theorem evalDist_swapOut :
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      pure (swapOut seed parameter gs outs)) =ᵈ ($ᵗ STab : ProbComp STab) := by
  have h := evalDist_swap seed parameter (fun gs _ => (pure gs : ProbComp STab))
  refine h.symm.trans ?_
  calc _ =ᵈ (($ᵗ STab : ProbComp STab) >>= fun gs => (pure gs : ProbComp STab)) :=
        EvalDistEq.bind_right _ fun gs =>
          OracleComp.EvalDistEq.bind_const _ (pure gs : ProbComp STab)
    _ = _ := by rw [bind_pure]

end leanSphincs.Security.Absorb
