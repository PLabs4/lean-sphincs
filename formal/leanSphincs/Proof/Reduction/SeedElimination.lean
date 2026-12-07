module

public import leanSphincs.Proof.Reduction.WinValue
public import leanSphincs.Proof.Reduction.AbsorbAgree
public import leanSphincs.Proof.Reduction.Swap
public import leanSphincs.Proof.Seed.Keys

@[expose] public section

/-! **Seed elimination for the deterministic-randomizer game.** The SUF-CMA advantage against
`Seeded.sign` is at most the seed-free, budget-capped win probability of the internalized
memoizing adversary, plus `2 q / 2^256` for naming the hidden key: the seed (in a derivation input)
or `SK.prf` (in a randomizer input `SK.prf || P || M'`).

`SK.prf`, 32 bytes of the key derivation (SHAKE256 at `T || ADRS || S`: `keyPrf`), is a seed derivation,
programmed with the rest of the key material, so it
is an independent uniform 256-bit value next to the seed. The eager table is split at the
randomizer inputs of that `SK.prf` into an independent uniform randomizer table; the two runs agree
until such an input is queried. Each query names the seed or `SK.prf` with probability at most
`2^-256` apiece, so the term stays `2 q / 2^256`. Memoizing and then averaging
the randomizer table (one base `R0` per message, each read at most once) gives the fresh-randomizer cost game. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Det

variable [Params] [ShakeTable]

open Completeness SeedCoupling Internalize Eager Short SeedModel Graph Assembly Stop HiddenCost
  GraphView Reduce DetValue

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-! ### Randomizer-derivation inputs -/

/-- This input derives a randomizer from the given `SK.prf`. -/
def RandHit (input : HashInput) (prf : HashOutput) : Prop :=
  ∃ parameter message, randomizerHashInput prf parameter message = input

omit [ShakeTable] in
theorem randHit_unique {input : HashInput} {prf prf' : HashOutput}
    (h : RandHit input prf) (h' : RandHit input prf') : prf = prf' := by
  obtain ⟨parameter, message, heq⟩ := h
  obtain ⟨parameter', message', heq'⟩ := h'
  exact (randomizerHashInput_injective (heq.trans heq'.symm)).1

omit [ShakeTable] in
theorem randHit_probability_le (input : HashInput) :
    Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[(RandHit input) x] ≤ 1 / (2 : ℝ≥0∞) ^ 256 := by
  rw [SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter (RandHit input)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro prf hprf prf' hprf'
    exact randHit_unique (Finset.mem_filter.mp hprf).2 (Finset.mem_filter.mp hprf').2
  rw [show Fintype.card HashOutput = 2 ^ 256 by simp [hashOutputBits], Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

/-- The hidden key: the seed and `SK.prf`, independent and uniform. -/
noncomputable def sampleKeys : ProbComp (MasterSeed × HashOutput) := do
  let seed ← sampleMasterSeed
  let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
  return (seed, prf)

/-- The inputs whose answers the seed-free run must not see: a derivation from the seed, or a
randomizer derivation from `SK.prf`. -/
def Marked (keys : MasterSeed × HashOutput) (input : HashInput) : Prop :=
  SeedGuess.SeedHit input keys.1 ∨ RandHit input keys.2

omit [ShakeTable] in
/-- An event of the seed alone has its probability under the seed. -/
theorem probEvent_sampleKeys_le {P : MasterSeed → HashOutput → Prop} (bound : ℝ≥0∞)
    (h : ∀ seed, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[(P seed) x] ≤ bound) :
    Pr{let keys ← sampleKeys}[P keys.1 keys.2] ≤ bound := by
  unfold sampleKeys
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc _ ≤ ∑' seed, Pr{let x ← sampleMasterSeed}[x = seed] * bound := by
        refine tsum_le_tsum fun seed => mul_le_mul' le_rfl ?_
        simp only [bind_pure_comp, prEvent_map]
        exact h seed
    _ ≤ bound := DetValue.tsum_prob_mul_le _ _

omit [ShakeTable] in
theorem marked_probability_le (input : HashInput) :
    Pr{let keys ← sampleKeys}[Marked keys input] ≤ 2 / (2 : ℝ≥0∞) ^ 256 := by
  calc
    _ ≤ Pr{let keys ← sampleKeys}[SeedGuess.SeedHit input keys.1] +
        Pr{let keys ← sampleKeys}[RandHit input keys.2] :=
      prEvent_or_le _ _ _
    _ ≤ 1 / (2 : ℝ≥0∞) ^ 256 + 1 / (2 : ℝ≥0∞) ^ 256 := by
      refine add_le_add ?_ (probEvent_sampleKeys_le (P := fun _ prf => RandHit input prf) _
        fun _ => randHit_probability_le input)
      unfold sampleKeys
      rw [OracleComp.prEvent_bind_eq_tsum]
      calc _ ≤ ∑' seed, Pr{let x ← sampleMasterSeed}[x = seed] *
            (if SeedGuess.SeedHit input seed then 1 else 0) := by
            refine tsum_le_tsum fun seed => mul_le_mul' le_rfl ?_
            simp only [bind_pure_comp, prEvent_map]
            split_ifs with hs
            · exact prEvent_le_one _
            · simp [hs]
        _ = Pr{let x ← sampleMasterSeed}[(SeedGuess.SeedHit input) x] := by
            rw [OracleComp.prEvent_eq_tsum_ite]
            refine tsum_congr fun seed => ?_
            split_ifs <;> simp
        _ ≤ 1 / (2 : ℝ≥0∞) ^ 256 := SeedGuess.seedHit_probability_le input
    _ = _ := by rw [← ENNReal.add_div]; norm_num

/-- Ordinary entries of a trace. -/
def ordinaryCount : List (Entry HashInput) → Nat
  | [] => 0
  | .inl _ :: rest => ordinaryCount rest + 1
  | .inr _ :: rest => ordinaryCount rest

omit [ShakeTable] in
theorem ordinaryCount_le_traceCost (entries : List (Entry HashInput)) :
    ordinaryCount entries ≤ traceCost entries := by
  induction entries with
  | nil => simp [ordinaryCount, traceCost]
  | cons entry rest ih =>
      cases entry with
      | inl input => simp only [ordinaryCount, traceCost, List.map_cons, List.sum_cons, entryCost] at ih ⊢; omega
      | inr amount => simp only [ordinaryCount, traceCost, List.map_cons, List.sum_cons, entryCost] at ih ⊢; omega

omit [ShakeTable] in
theorem trace_marked_probability (entries : List (Entry HashInput)) :
    Pr{let keys ← sampleKeys}[Hits (Marked keys) entries] ≤
      ordinaryCount entries * (2 / (2 : ℝ≥0∞) ^ 256) := by
  induction entries with
  | nil => simp [Hits, ordinaryCount]
  | cons entry rest ih =>
      cases entry with
      | inl input =>
          have hevent : (fun keys => Hits (Marked keys) (.inl input :: rest)) =
              fun keys => Marked keys input ∨ Hits (Marked keys) rest := by
            funext keys
            apply propext
            constructor
            · rintro ⟨x, hx, hm⟩
              rcases List.mem_cons.1 hx with heq | hx
              · cases heq
                exact Or.inl hm
              · exact Or.inr ⟨x, hx, hm⟩
            · rintro (hm | ⟨x, hx, hm⟩)
              · exact ⟨input, List.mem_cons_self, hm⟩
              · exact ⟨x, List.mem_cons_of_mem _ hx, hm⟩
          rw [hevent]
          refine (prEvent_or_le _ _ _).trans ?_
          refine (add_le_add (marked_probability_le input) ih).trans (le_of_eq ?_)
          simp only [ordinaryCount, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          rw [add_comm]
      | inr amount =>
          have hevent : (fun keys => Hits (Marked keys) (.inr amount :: rest)) =
              fun keys => Hits (Marked keys) rest := by
            funext keys
            apply propext
            constructor
            · rintro ⟨x, hx, hm⟩
              rcases List.mem_cons.1 hx with heq | hx
              · cases heq
              · exact ⟨x, hx, hm⟩
            · rintro ⟨x, hx, hm⟩
              exact ⟨x, List.mem_cons_of_mem _ hx, hm⟩
          rw [hevent]
          simpa only [ordinaryCount] using ih

omit [ShakeTable] in
/-- Naming the hidden seed or `SK.prf` in a key-independent run whose traces cost at most `q`. -/
theorem marked_hit_le {Ω : Type} (program : ProbComp Ω) (entries : Ω → List (Entry HashInput)) (q : ℕ)
    (hcost : ∀ result ∈ support program, traceCost (entries result) ≤ q) :
    Pr{let pair ←
      sampleKeys >>= fun keys => (fun result => (keys, result)) <$> program}[Hits (Marked pair.1) (entries pair.2)] ≤
      2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  calc
    _ = Pr{let pair ←
          program >>= fun result => (fun keys => (keys, result)) <$> sampleKeys}[Hits (Marked pair.1) (entries pair.2)] := by
      refine EvalDistEq.prEvent_eq ?_ _
      simp only [← bind_pure_comp]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ ≤ ∑' result, Pr{let x ← program}[x = result] * (q * (2 / (2 : ℝ≥0∞) ^ 256)) := by
      rw [OracleComp.prEvent_bind_eq_tsum]
      refine tsum_le_tsum fun result => ?_
      by_cases hr : result ∈ support program
      · refine mul_le_mul' le_rfl ?_
        rw [prEvent_map]
        refine (trace_marked_probability (entries result)).trans ?_
        refine mul_le_mul' ?_ le_rfl
        exact_mod_cast (ordinaryCount_le_traceCost _).trans (hcost result hr)
      · rw [(prEvent_eq_zero_of_not_mem_support _) hr]
        simp
    _ ≤ q * (2 / (2 : ℝ≥0∞) ^ 256) := tsum_prob_mul_le _ _
    _ = 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]

/-! ### Splitting the eager table at the randomizer-derivation inputs of `SK.prf` -/

/-- The short input deriving the randomizer base of `message`. -/
def randIn (prf : HashOutput) (parameter : PublicParameter) (message : Message) : ShortIn :=
  ⟨randomizerHashInput prf parameter message, randomizerHashInput_short prf parameter message⟩

omit [ShakeTable] in
theorem randIn_injective {prf : HashOutput} {parameter : PublicParameter} {message message' : Message}
    (h : randIn prf parameter message = randIn prf parameter message') :
    message = message' :=
  (randomizerHashInput_injective (congrArg Subtype.val h)).2.2

/-- The table with its randomizer-derivation entries for `(SK.prf, parameter)` taken from `rnd`. -/
noncomputable def plant (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) : Eager.Table := fun input =>
  if h : ∃ message : Message, input = randIn prf parameter message then
    rnd (Classical.choose h)
  else table input

omit [ShakeTable] in
theorem plant_randIn (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) (message : Message) :
    plant prf parameter table rnd (randIn prf parameter message) = rnd message := by
  have h : ∃ message' : Message,
      randIn prf parameter message = randIn prf parameter message' := ⟨message, rfl⟩
  rw [plant, dite_eq_left h]
  rw [randIn_injective (Classical.choose_spec h).symm]

omit [ShakeTable] in
theorem plant_other (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) (input : ShortIn) (hinput : ∀ message, input ≠ randIn prf parameter message) :
    plant prf parameter table rnd input = table input := by
  rw [plant, dite_eq_right]
  rintro ⟨message, hmessage⟩
  exact hinput message hmessage

/-- Swap the randomizer entries of a table with an independent randomizer table. -/
noncomputable def swapPair (prf : HashOutput) (parameter : PublicParameter)
    (pair : Eager.Table × RTable) : Eager.Table × RTable :=
  (plant prf parameter pair.1 pair.2, fun message => pair.1 (randIn prf parameter message))

omit [ShakeTable] in
theorem swapPair_involutive (prf : HashOutput) (parameter : PublicParameter) :
    Function.Involutive (swapPair prf parameter) := by
  rintro ⟨table, rnd⟩
  simp only [swapPair, plant_randIn, Prod.mk.injEq, and_true]
  funext input
  by_cases h : ∃ message : Message, input = randIn prf parameter message
  · obtain ⟨message, rfl⟩ := h
    rw [plant_randIn]
  · have hother : ∀ message, input ≠ randIn prf parameter message :=
      fun message heq => h ⟨message, heq⟩
    rw [plant_other _ _ _ _ _ hother, plant_other _ _ _ _ _ hother]

noncomputable local instance pairSampleable : SampleableType (Eager.Table × RTable) :=
  SampleableType.ofFintype _

omit [ShakeTable] in
/-- A uniform table is a uniform table with its randomizer entries replaced by an independent
uniform randomizer table. -/
theorem evalDist_table_split {β : Type} (prf : HashOutput) (parameter : PublicParameter)
    (F : Eager.Table → ProbComp β) :
    (($ᵗ Eager.Table : ProbComp Eager.Table) >>= F) =ᵈ (do
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        let rnd ← ($ᵗ RTable : ProbComp RTable)
        F (plant prf parameter table rnd)) := by
  have hfst : (Prod.fst <$> ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))) =ᵈ
      ($ᵗ Eager.Table : ProbComp Eager.Table) := EvalDistEq.of_forall_prEvent_eq fun p => by
    rw [prEvent_map, SampleableType.prEvent_uniformSample_inst_irrel _
      (instSampleableTypeProd Eager.Table RTable)]
    exact SampleableType.prEvent_uniformSample_fst p
  have hswap : (swapPair prf parameter <$>
      ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))) =ᵈ
      ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable)) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective
      (swapPair_involutive prf parameter).bijective
  have hpair := evalDist_independent_uniform_pair (α := Eager.Table) (β := RTable)
  refine (hfst.bind_left F).symm.trans ?_
  rw [bind_map_left]
  refine (hswap.bind_left (fun pair => F pair.1)).symm.trans ?_
  rw [bind_map_left]
  simp only [swapPair]
  refine (hpair.bind_left (fun pair => F (plant prf parameter pair.1 pair.2))).symm.trans ?_
  simp only [bind_assoc, pure_bind, EvalDistEq.refl]

/-! ### Splitting the randomizer table into base randomizers and step halves -/

/-- The step halves of a randomizer table. -/
def highsOf (rnd : RTable) : LTable := fun message => upperHash (rnd message)

omit [ShakeTable] in
/-- The step halves read back from a table are the kept parts of the given ones. -/
theorem highsOf_joinTable (lows highs : LTable) :
    highsOf (joinTable lows highs) = fun message => clipHigh (highs message) := by
  funext message
  exact upperHash_joinHalves _ _

omit [ShakeTable] in
theorem joinTable_clipHigh (lows highs : LTable) :
    joinTable lows (fun message => clipHigh (highs message)) = joinTable lows highs := by
  funext message
  exact joinHalves_clipHigh _ _

noncomputable local instance halvesSampleable : SampleableType (LTable × LTable) :=
  SampleableType.ofFintype _

omit [ShakeTable] in
/-- Every randomizer table is the join of the same number of pairs of tables: its base randomizers
are read back, and so are its step halves up to the bits that a hash output drops. -/
theorem card_fiber_joinTable (rnd : RTable) :
    (Finset.univ.filter fun pair : LTable × LTable => joinTable pair.1 pair.2 = rnd).card =
      (Finset.univ.filter fun highs : LTable => ∀ message, clipHigh (highs message) = 0).card := by
  have h : (Finset.univ.filter fun pair : LTable × LTable => joinTable pair.1 pair.2 = rnd) =
      (Finset.univ.filter fun highs : LTable => ∀ message, clipHigh (highs message) = 0).map
        ⟨fun highs => ((fun message => truncateHash (rnd message)),
            (fun message => highs message + upperHash (rnd message))),
          fun left right heq => funext fun message => by
            have h := congrArg (· - upperHash (rnd message))
              (congrFun (congrArg Prod.snd heq) message)
            simpa only [BitVec.add_sub_cancel] using h⟩ := by
    ext pair
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hpair
      have hjoin : ∀ message, joinHalves (pair.1 message) (pair.2 message) = rnd message :=
        fun message => congrFun hpair message
      refine ⟨fun message => pair.2 message - upperHash (rnd message), fun message => ?_, ?_⟩
      · rw [← clipHigh_add_eq_iff _ (upperHash (rnd message)), BitVec.sub_add_cancel,
          clipHigh_upperHash, ← hjoin message, upperHash_joinHalves]
      · refine Prod.ext (funext fun message => ?_) (funext fun message => ?_)
        · show truncateHash (rnd message) = pair.1 message
          rw [← hjoin message, truncateHash_joinHalves]
        · show pair.2 message - upperHash (rnd message) + upperHash (rnd message) = pair.2 message
          exact BitVec.sub_add_cancel _ _
    · rintro ⟨highs, hzero, rfl⟩
      funext message
      show joinHalves (truncateHash (rnd message)) (highs message + upperHash (rnd message)) =
        rnd message
      rw [← joinHalves_clipHigh, (clipHigh_add_eq_iff _ _).2 (hzero message), joinHalves_clipHigh,
        joinHalves_truncate]
  rw [h, Finset.card_map]

omit [ShakeTable] in
/-- A uniform randomizer table is a uniform table of step halves and an independent uniform table
of base randomizers. -/
theorem evalDist_rtable_split {β : Type} (F : RTable → ProbComp β) :
    (($ᵗ RTable : ProbComp RTable) >>= F) =ᵈ
      (do
        let highs ← ($ᵗ LTable : ProbComp LTable)
        let lows ← ($ᵗ LTable : ProbComp LTable)
        F (joinTable lows highs)) := by
  have hjoin : ((fun pair : LTable × LTable => joinTable pair.1 pair.2) <$>
      ($ᵗ (LTable × LTable) : ProbComp (LTable × LTable))) =ᵈ ($ᵗ RTable : ProbComp RTable) := by
    exact evalDist_map_uniform_of_fiber (fun pair : LTable × LTable => joinTable pair.1 pair.2)
      (Finset.univ.filter fun highs : LTable => ∀ message, clipHigh (highs message) = 0).card
      (fun rnd => by convert card_fiber_joinTable rnd)
  have hpair := evalDist_independent_uniform_pair (α := LTable) (β := LTable)
  refine (hjoin.bind_left F).symm.trans ?_
  rw [bind_map_left]
  refine (hpair.bind_left (fun pair => F (joinTable pair.1 pair.2))).symm.trans ?_
  simp only [bind_assoc, pure_bind]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-! ### One sample -/

omit [ShakeTable] in
theorem flatMap_bytes16_length (values : List Digest) :
    (values.flatMap (bytesLE hashBytes)).length = hashBytes * values.length := by
  induction values with
  | nil => simp
  | cons value values ih =>
      simp only [List.flatMap_cons, List.length_append, bytesLE_length, ih, List.length_cons]
      ring

omit [ShakeTable] in
/-- A randomizer derivation is no canonical graph input: those are `n + 32 + n c` bytes for a count
`c` of values, it is `n + 81` (and `n` does not divide 49). -/
theorem randomizer_ne_canonical (prf : HashOutput) (parameter parameter' : PublicParameter)
    (message : Message) (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret : ForsSecrets) (position : Position) (labels : CanonicalGraphLabels) :
    randomizerHashInput prf parameter message ≠
      canonicalGraphInput parameter' otsSecret ftsSecret position labels := by
  intro h
  have := congrArg List.length h
  rw [randomizerHashInput_length, canonicalGraphInput, tweakableHashInput_length',
    flatMap_bytes16_length] at this
  rw [hashBytes_eq] at this
  omega

noncomputable local instance detLabelsSampleable' : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

omit [ShakeTable] in
theorem preparedCache_randomizer (material : Material) (seed : MasterSeed)
    (answers : CanonicalGraphLabels) (prf' : HashOutput) (parameter : PublicParameter) (message : Message) :
    preparedCache material seed answers (randomizerHashInput prf' parameter message) = none := by
  rw [preparedCache_other material seed answers _ (fun position h =>
    randomizer_ne_canonical _ _ _ _ _ _ _ _ h)]
  rw [programCache_other ∅ seed material _ (fun position h => ?_)]
  · rfl
  · have := congrArg List.length h
    simp [randomizerHashInput_length, secretInput, keygenHashInput_length'] at this

omit [ShakeTable] in
theorem sampleFn_randomizer (material : Material) (seed : MasterSeed) (prf : HashOutput)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) (message : Message) :
    sampleFn material seed answers (plant prf (SeedModel.parameter material) table rnd)
      (randomizerHashInput prf (SeedModel.parameter material) message) = rnd message := by
  unfold sampleFn extend
  rw [preparedCache_randomizer, Option.getD_none, dite_eq_left (randomizerHashInput_short _ _ _)]
  exact plant_randIn prf _ table rnd message

omit [ShakeTable] in
theorem sampleFn_plant_agree (material : Material) (keys : MasterSeed × HashOutput)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) (input : HashInput)
    (hnot : ¬Marked keys input) :
    sampleFn material keys.1 answers (plant keys.2 (SeedModel.parameter material) table rnd) input =
      graphFn material answers table input := by
  rw [sampleFn_agree _ _ _ _ _ (fun h => hnot (Or.inl h))]
  unfold graphFn extend
  by_cases hshort : IsShort input
  · rw [dite_eq_left hshort, dite_eq_left hshort, plant_other keys.2 (SeedModel.parameter material) table rnd
      ⟨input, hshort⟩ fun message heq => hnot (Or.inr
        ⟨SeedModel.parameter material, message, (congrArg Subtype.val heq).symm⟩)]
  · rw [dite_eq_right hshort, dite_eq_right hshort]

/-- Every sample of the internalized deterministic game equals its graph-view cost game. -/
theorem sample_costGameDet (adversary : Adversary) (material : Material) (seed : MasterSeed)
    (prf : HashOutput) (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable)
    (htable : TableAgreement seed material) (hkeys : KeysAgreement seed material prf) :
    (simulateQ (fixedRom (extend (preparedCache material seed answers)
          (plant prf (SeedModel.parameter material) table rnd)))
        (countHashQueries (gameAfterSeedDet adversary seed))) =ᵈ
      ((simulateQ (GraphView.fixedCostSource
          (sampleFn material seed answers (plant prf (SeedModel.parameter material) table rnd))
          (sampleCoordinates material seed answers (plant prf (SeedModel.parameter material) table rnd)))
        (costGameDet (SeedModel.parameter material)
          (GraphView.publicData (labelsOf material answers) (highsOf rnd)) rnd
          adversary)).run) := by
  set table' := plant prf (SeedModel.parameter material) table rnd
  rw [show (extend (preparedCache material seed answers) table') =
      sampleFn material seed answers table' from rfl]
  refine (evalDist_fixedRom_eq_fixedHashWorld _ _).trans ?_
  rw [fixedHashWorld_countHashQueries,
    costGameDet_correct (sampleFn material seed answers table') (SeedModel.parameter material)
      seed
      (GraphView.publicData (labelsOf material answers) (highsOf rnd))
      (sampleCoordinates material seed answers table')
      (GraphView.publicData_correct _ _ _ _ (sample_consistent material seed answers table' htable)
        (sample_boundary material seed answers table' htable) _)
      (GraphView.coordinates_correct _ _ _ _ (sample_consistent material seed answers table' htable))
      hkeys.1 prf hkeys.2
      rnd (fun message => sampleFn_randomizer material seed prf answers table rnd message)]

end leanSphincs.Security.Det

namespace leanSphincs.Security.Det

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel Graph Assembly Stop HiddenCost
  GraphView Reduce DetValue Absorb Agree

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-- The seed-free capped deterministic run of one sample. -/
noncomputable def detRun (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    ProbComp (Option Bool × List (Entry HashInput)) :=
  costRun (graphFn material answers table) (graphCoordinates material answers)
    (cap (costGameDet (SeedModel.parameter material) (publicData (labelsOf material answers) (highsOf rnd))
      rnd adversary) q)

/-- The fixed-function counted game of one sample, at the table of SHAKE256 answers `gs` read by the
honest parties and by the absorbed adversary. -/
noncomputable def sampleGame (adversary : Game.Adversary) (gs : STab) (material : Material)
    (seed : MasterSeed) (answers : CanonicalGraphLabels) (table : Eager.Table) :
    ProbComp (Bool × Nat) :=
  simulateQ (fixedRom (extend (preparedCache material seed answers) table))
    (countHashQueries (@gameAfterSeedDet _ (tableOf gs) (internalize (absorb gs adversary)) seed))

/-- The table of a sample after the exchange: the table `gs` with the secrets of the material at the
seed, and at the key derivation of the seed the answer of the material's public parameter, `SK.prf`
and `rest`. -/
noncomputable def sampleTable (gs : STab) (material : Material) (seed : MasterSeed) (prf : HashOutput)
    (rest : KeyRest) : STab :=
  setKeys seed (swapOut seed (SeedModel.parameter material) gs material.2)
    (keysAnswer (SeedModel.parameter material) prf rest)

/-- **One sample.** The capped win of the game at the exchanged table, whose answers at the seed are
the secrets of the material, is at most the seed-free capped win of the adversary absorbed at the
table `gs`, independent of the material, plus naming the seed or `SK.prf`: the two adversaries agree
until a query names the seed (`costGameDet_agree`). -/
theorem per_sampleDet (adversary : Game.Adversary) (gs : STab) (q : Nat) (material : Material)
    (keys : MasterSeed × HashOutput) (rest : KeyRest)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    Pr{let result ← sampleGame adversary (sampleTable gs material keys.1 keys.2 rest) material keys.1 answers
          (plant keys.2 (SeedModel.parameter material) table rnd)}[result.1 = true ∧ result.2 ≤ q] ≤
      Pr{let x ← detRun (internalize (absorb gs adversary)) q material answers table rnd}[Win x] +
        Pr{let result ← detRun (internalize (absorb gs adversary)) q material answers table rnd}[
          Hits (Marked keys) result.2] := by
  let : ShakeTable := tableOf (sampleTable gs material keys.1 keys.2 rest)
  have htable : TableAgreement keys.1 material := setKeys_agreement keys.1 gs material _
  have hkeys : KeysAgreement keys.1 material keys.2 := by
    refine ⟨?_, ?_⟩
    · show keyParameter ((tableOf (sampleTable gs material keys.1 keys.2 rest)).fn (keysInput keys.1)) = _
      rw [sampleTable, fn_keysInput_setKeys, keyParameter_keysAnswer]
    · show keyPrf ((tableOf (sampleTable gs material keys.1 keys.2 rest)).fn (keysInput keys.1)) = _
      rw [sampleTable, fn_keysInput_setKeys, keyPrf_keysAnswer]
  set table' := plant keys.2 (SeedModel.parameter material) table rnd
  have hrun := (sample_costGameDet (internalize (absorb (sampleTable gs material keys.1 keys.2 rest) adversary))
    material keys.1 keys.2 answers table rnd htable hkeys).trans (evalDist_fixedCostSource _ _ _)
  rw [sampleGame, hrun.prEvent_eq, prEvent_map]
  refine le_trans (le_of_eq ?_) (le_trans (probEvent_costRun_le_cap
    (sampleFn material keys.1 answers table')
    (sampleCoordinates material keys.1 answers table')
    (costGameDet (SeedModel.parameter material) (publicData (labelsOf material answers) (highsOf rnd)) rnd
      (internalize (absorb (sampleTable gs material keys.1 keys.2 rest) adversary)))
    q (fun value => value = true)) ?_)
  · rfl
  · rw [sampleCoordinates_eq _ _ _ _ htable]
    exact probEvent_costRun_le₂ (sampleFn material keys.1 answers table') (graphFn material answers table)
      (graphCoordinates material answers) (Marked keys)
      (sampleFn_plant_agree material keys answers table rnd)
      (costGameDet_agree (fun input => SeedGuess.SeedHit input keys.1) (Marked keys) (fun _ h => Or.inl h)
        _ _ rnd _ gs
        (fun input h => setKeys_swapOut_other keys.1 _ gs material.2 _ input h) adversary q) Win

/-! ### The whole game -/

theorem noRepeat_internalize_memoAdv (adversary : Adversary) :
    (Memo.memoAdv (internalize adversary)).NoRepeat := by
  rw [← Memo.internalize_memoAdv]
  exact ForsPotential.noRepeat_internalize_adversary _ (Memo.memoAdv_noRepeat adversary)

/-- Moving two samples ahead of three others. -/
theorem evalDist_reorder {X Y Z U V γ : Type} (mx : ProbComp X) (my : ProbComp Y) (mz : ProbComp Z)
    (mu : ProbComp U) (mv : ProbComp V) (R : X → Y → Z → U → V → ProbComp γ) :
    (do
      let x ← mx
      let y ← my
      let z ← mz
      let u ← mu
      let v ← mv
      R x y z u v) =ᵈ
    (do
      let y ← my
      let v ← mv
      let x ← mx
      let z ← mz
      let u ← mu
      R x y z u v) := by
  refine (OracleComp.EvalDistEq.bind_bind_swap mx my _).trans (EvalDistEq.bind_right _ fun y => ?_)
  refine EvalDistEq.trans (my := do
      let x ← mx
      let z ← mz
      let v ← mv
      let u ← mu
      R x y z u v)
    (EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun z =>
      OracleComp.EvalDistEq.bind_bind_swap mu mv _) ?_
  refine EvalDistEq.trans (my := do
      let x ← mx
      let v ← mv
      let z ← mz
      let u ← mu
      R x y z u v)
    (EvalDistEq.bind_right _ fun x => OracleComp.EvalDistEq.bind_bind_swap mz mv _) ?_
  exact OracleComp.EvalDistEq.bind_bind_swap mx mv _

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

attribute [local instance] detLabelsSampleable'
attribute [local irreducible] experiment Game.experiment sampleMasterSeed

/-- The counted game after the seed at the table of SHAKE256 answers `gs`, from an empty cache. -/
noncomputable def seedRunAt (adversary : Game.Adversary) (gs : STab) (seed : MasterSeed) :
    ProbComp (Bool × Nat) :=
  (simulateQ countedOracle
    (@gameAfterSeedDet _ (tableOf gs) (internalize (absorb gs adversary)) seed)).run.run' ∅

/-- The rest of a sample after the material, the key answer and the seed: the labels, the table, and
the game at the table `gs` with the key answer at the seed. -/
noncomputable def swapBody (adversary : Game.Adversary) (gs : STab) (m1 : HashOutput)
    (outs : SecretOutputs) (prf : HashOutput) (rest : KeyRest) (seed : MasterSeed) :
    ProbComp (Bool × Nat) := do
  let answers ← $ᵗ CanonicalGraphLabels
  let table ← $ᵗ Eager.Table
  sampleGame adversary (setKeys seed gs (keysAnswer (truncateHash m1) prf rest)) (m1, outs) seed answers table

/-- **The key answer.** At a seed, the counted game averaged over the table of SHAKE256 answers is
the average with the table's answer at the key derivation made of independent uniform parts, then
the material of those parts at the seed. -/
theorem evalDist_seedRunAt_keys (adversary : Game.Adversary) (seed : MasterSeed) :
    ((($ᵗ STab : ProbComp STab)) >>= fun gs => seedRunAt adversary gs seed) =ᵈ
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      swapBody adversary gs m1 (swapIn seed (truncateHash m1) gs outs) prf rest seed) := by
  refine (evalDist_update_uniform (keysShort seed) _).trans ?_
  refine EvalDistEq.bind_right _ fun gs => ?_
  refine ((evalDist_keysAnswer.symm).bind_left _).trans ?_
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun m1 => EvalDistEq.bind_right _ fun prf =>
    EvalDistEq.bind_right _ fun rest => ?_
  change seedRunAt adversary (setKeys seed gs (keysAnswer (truncateHash m1) prf rest)) seed =ᵈ _
  unfold seedRunAt
  refine (@evalDist_gameAfterSeed_fixedW _ (tableOf (setKeys seed gs (keysAnswer (truncateHash m1) prf rest)))
    (absorb (setKeys seed gs (keysAnswer (truncateHash m1) prf rest)) adversary) seed m1
    (fun outs => swapIn seed (truncateHash m1) gs outs)
    (fun outs => programCache_swapIn seed (truncateHash m1) gs (m1, outs))).trans ?_
  simp only [swapBody, sampleGame, EvalDistEq.refl]

/-- **The exchange.** The experiment averaged over the table of SHAKE256 answers is the average of
the games of the samples at the exchanged tables, the material independent of the table. -/
theorem evalDist_experiment_swap (adversary : Game.Adversary) :
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      @experiment _ (tableOf gs) (internalize (absorb gs adversary))) =ᵈ
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let material ← sampleMaterial
      let keys ← sampleKeys
      let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      sampleGame adversary (sampleTable gs material keys.1 keys.2 rest) material keys.1 answers table) := by
  refine EvalDistEq.trans (my := (do
        let gs ← ($ᵗ STab : ProbComp STab)
        let seed ← sampleMasterSeed
        seedRunAt adversary gs seed)) (EvalDistEq.bind_right _ fun gs => @evalDist_experiment_seeds _ (tableOf gs) (absorb gs adversary)) ?_
  refine EvalDistEq.trans (my := (do
        let seed ← sampleMasterSeed
        let gs ← ($ᵗ STab : ProbComp STab)
        seedRunAt adversary gs seed)) (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let seed ← sampleMasterSeed
        let gs ← ($ᵗ STab : ProbComp STab)
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        swapBody adversary gs m1 (swapIn seed (truncateHash m1) gs outs) prf rest seed)) (EvalDistEq.bind_right _ fun seed => evalDist_seedRunAt_keys adversary seed) ?_
  refine EvalDistEq.trans (my := (do
        let seed ← sampleMasterSeed
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        let gs ← ($ᵗ STab : ProbComp STab)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        swapBody adversary gs m1 (swapIn seed (truncateHash m1) gs outs) prf rest seed)) (by
    refine EvalDistEq.bind_right _ fun seed => ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun m1 => ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun prf => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let seed ← sampleMasterSeed
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        let gs ← ($ᵗ STab : ProbComp STab)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (by
    refine EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun m1 =>
      EvalDistEq.bind_right _ fun prf => EvalDistEq.bind_right _ fun rest => ?_
    exact evalDist_swap seed (truncateHash m1)
      (fun gs outs => swapBody adversary gs m1 outs prf rest seed)) ?_
  refine EvalDistEq.trans (my := (do
        let seed ← sampleMasterSeed
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let gs ← ($ᵗ STab : ProbComp STab)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun m1 =>
    EvalDistEq.bind_right _ fun prf => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let seed ← sampleMasterSeed
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let gs ← ($ᵗ STab : ProbComp STab)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun m1 =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let seed ← sampleMasterSeed
        let gs ← ($ᵗ STab : ProbComp STab)
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (EvalDistEq.bind_right _ fun seed => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let gs ← ($ᵗ STab : ProbComp STab)
        let seed ← sampleMasterSeed
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let gs ← ($ᵗ STab : ProbComp STab)
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let seed ← sampleMasterSeed
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (EvalDistEq.bind_right _ fun gs => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let gs ← ($ᵗ STab : ProbComp STab)
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let seed ← sampleMasterSeed
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (EvalDistEq.bind_right _ fun gs => EvalDistEq.bind_right _ fun m1 =>
    EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun prf =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let gs ← ($ᵗ STab : ProbComp STab)
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let seed ← sampleMasterSeed
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (EvalDistEq.bind_right _ fun gs => EvalDistEq.bind_right _ fun m1 =>
    EvalDistEq.bind_right _ fun seed => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (my := (do
        let gs ← ($ᵗ STab : ProbComp STab)
        let m1 ← ($ᵗ HashOutput : ProbComp HashOutput)
        let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
        let seed ← sampleMasterSeed
        let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
        let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
        swapBody adversary (swapOut seed (truncateHash m1) gs outs) m1 outs prf rest seed)) (EvalDistEq.bind_right _ fun gs => EvalDistEq.bind_right _ fun m1 =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.bind_right _ fun gs => ?_
  simp only [sampleMaterial, sampleKeyOutputs, sampleKeys, bind_assoc, pure_bind, swapBody,
    sampleTable, SeedModel.parameter, EvalDistEq.refl]

/-- The seed-free win of a sample is at most the bound of the seed-free experiment. -/
theorem win_term_le (adversary : Adversary) (q : Nat) (B : ℝ≥0∞)
    (hB : ∀ steps, Pr{let x ← seedFreeExperiment (internalize (Memo.memoAdv adversary)) q steps}[Win x] ≤ B) :
    Pr{let x ← (do
      let material ← sampleMaterial
      let _keys ← sampleKeys
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      let rnd ← $ᵗ RTable
      detRun (internalize adversary) q material answers table rnd)}[Win x] ≤ B := by
  have hsteps : ∀ steps : LTable, Pr{let z ← (do
      let material ← sampleMaterial
      let _keys ← sampleKeys
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      let lows ← ($ᵗ LTable : ProbComp LTable)
      detRun (internalize adversary) q material answers table (joinTable lows steps))}[Win z] ≤ B := by
    intro steps
    have hjoin : ∀ lows, joinTable lows steps = joinTable lows (fun m => clipHigh (steps m)) :=
      fun lows => (joinTable_clipHigh lows steps).symm
    simp only [hjoin]
    refine le_trans ?_ (hB (fun m => clipHigh (steps m)))
    unfold seedFreeExperiment
    refine probEvent_bind_mono _ _ _ _ fun material => ?_
    refine probEvent_bind_le_of _ _ _ _ fun _ => ?_
    refine probEvent_bind_mono _ _ _ _ fun answers => ?_
    refine probEvent_bind_mono _ _ _ _ fun table => ?_
    unfold detRun seedFreeRun
    simp only [highsOf_joinTable, clipHigh_clipHigh]
    rw [Memo.internalize_memoAdv]
    exact win_avg_le (graphFn material answers table) (graphCoordinates material answers)
      (SeedModel.parameter material)
      (publicData (labelsOf material answers) (fun m => clipHigh (steps m)))
      (fun m => clipHigh_clipHigh _) (internalize adversary)
      (noRepeat_internalize_memoAdv adversary) q
  have hsplit : Pr{let z ← (do
      let material ← sampleMaterial
      let _keys ← sampleKeys
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      let rnd ← $ᵗ RTable
      detRun (internalize adversary) q material answers table rnd)}[Win z] =
    Pr{let z ← (do
      let steps ← ($ᵗ LTable : ProbComp LTable)
      let material ← sampleMaterial
      let _keys ← sampleKeys
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      let lows ← ($ᵗ LTable : ProbComp LTable)
      detRun (internalize adversary) q material answers table (joinTable lows steps))}[Win z] := by
    refine EvalDistEq.prEvent_eq ?_ _
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap sampleMaterial ($ᵗ LTable : ProbComp LTable) _)
    refine EvalDistEq.bind_right _ fun material => ?_
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap sampleKeys ($ᵗ LTable : ProbComp LTable) _)
    refine EvalDistEq.bind_right _ fun _ => ?_
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ CanonicalGraphLabels) ($ᵗ LTable : ProbComp LTable) _)
    refine EvalDistEq.bind_right _ fun answers => ?_
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Eager.Table) ($ᵗ LTable : ProbComp LTable) _)
    refine EvalDistEq.bind_right _ fun table => ?_
    exact evalDist_rtable_split _
  rw [hsplit]
  exact probEvent_bind_le_of _ _ _ _ fun steps => hsteps steps

/-- A seed-free run names the hidden seed or `SK.prf` with probability at most `2 q / 2^256`. -/
theorem hits_term_le (adversary : Adversary) (q : Nat) :
    Pr{let pair ← (do
      let material ← sampleMaterial
      let keys ← sampleKeys
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      let rnd ← $ᵗ RTable
      (fun result => (keys, result)) <$> detRun (internalize adversary) q material answers table rnd :
        ProbComp ((MasterSeed × HashOutput) × (Option Bool × List (Entry HashInput))))}[
          Hits (Marked pair.1) pair.2.2] ≤
      2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  refine probEvent_bind_le_of _ _ _ _ fun material => ?_
  rw [(OracleComp.EvalDistEq.bind_bind_swap sampleKeys
    ($ᵗ CanonicalGraphLabels) _).prEvent_eq]
  refine probEvent_bind_le_of _ _ _ _ fun answers => ?_
  rw [(OracleComp.EvalDistEq.bind_bind_swap sampleKeys
    ($ᵗ Eager.Table) _).prEvent_eq]
  refine probEvent_bind_le_of _ _ _ _ fun table => ?_
  rw [(OracleComp.EvalDistEq.bind_bind_swap sampleKeys
    ($ᵗ RTable) _).prEvent_eq]
  refine probEvent_bind_le_of _ _ _ _ fun rnd => ?_
  exact marked_hit_le (detRun (internalize adversary) q material answers table rnd)
    (fun result => result.2) q (fun result hresult => costRun_cap_cost_le _ _ _ q result hresult)

/-- **Seed elimination, two random oracles.** If, for every table of SHAKE256 answers `gs` and every
table of walk steps, the seed-free capped win of the internalized memoizing adversary absorbed at
`gs` is at most `B`, the SUF-CMA advantage of the game of the statement is at most `B` plus
`2 q / 2^256` for naming the hidden seed or `SK.prf`.

The SHAKE256 queries are absorbed (`Absorb.evalDist_experiment_absorb`); the secrets that the
honest parties read off the table are exchanged with independent material (`evalDist_experiment_swap`),
after which the adversary reads a table independent of the material and agrees with the game until a
query names the seed (`per_sampleDet`). -/
theorem forgeAdvantage_le_seedFree (adversary : Game.Adversary) (q : Nat)
    (hbound : Game.HasHashQueryBound adversary q) (B : ℝ≥0∞)
    (hB : ∀ (gs : STab) steps,
      Pr{let x ← seedFreeExperiment (internalize (Memo.memoAdv (absorb gs adversary))) q steps}[Win x] ≤
        B) :
    Game.forgeAdvantage adversary ≤ B + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  unfold Game.forgeAdvantage
  calc
    _ = Pr{let result ← Game.experiment adversary}[result.1 = true ∧ result.2 ≤ q] :=
      prEvent_congr_of_support _ _ _ fun result hresult => ⟨fun h => ⟨h, hbound result hresult⟩, And.left⟩
    _ = Pr{let result ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          @experiment _ (tableOf gs) (absorb gs adversary))}[result.1 = true ∧ result.2 ≤ q] :=
      EvalDistEq.prEvent_eq (evalDist_experiment_absorb adversary) _
    _ ≤ Pr{let result ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          @experiment _ (tableOf gs) (internalize (absorb gs adversary)))}[
            result.1 = true ∧ result.2 ≤ q] :=
      probEvent_bind_mono _ _ _ _ fun gs =>
        @budgetedWin_le_internalize _ (tableOf gs) (absorb gs adversary) q
    _ = Pr{let result ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          let material ← sampleMaterial
          let keys ← sampleKeys
          let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          sampleGame adversary (sampleTable gs material keys.1 keys.2 rest) material keys.1 answers table)}[
            result.1 = true ∧ result.2 ≤ q] :=
      EvalDistEq.prEvent_eq (evalDist_experiment_swap adversary) _
    _ = Pr{let result ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          let material ← sampleMaterial
          let keys ← sampleKeys
          let rest ← ($ᵗ KeyRest : ProbComp KeyRest)
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          sampleGame adversary (sampleTable gs material keys.1 keys.2 rest) material keys.1 answers
            (plant keys.2 (SeedModel.parameter material) table rnd))}[result.1 = true ∧ result.2 ≤ q] := by
      refine EvalDistEq.prEvent_eq ?_ _
      refine EvalDistEq.bind_right _ fun gs => EvalDistEq.bind_right _ fun material =>
        EvalDistEq.bind_right _ fun keys => EvalDistEq.bind_right _ fun rest =>
          EvalDistEq.bind_right _ fun answers => ?_
      exact evalDist_table_split keys.2 (SeedModel.parameter material) _
    _ ≤ Pr{let x ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          let material ← sampleMaterial
          let _keys ← sampleKeys
          let _rest ← ($ᵗ KeyRest : ProbComp KeyRest)
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          detRun (internalize (absorb gs adversary)) q material answers table rnd)}[Win x] +
        Pr{let pair ← (do
          let gs ← ($ᵗ STab : ProbComp STab)
          let material ← sampleMaterial
          let keys ← sampleKeys
          let _rest ← ($ᵗ KeyRest : ProbComp KeyRest)
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          (fun result => (keys, result)) <$>
            detRun (internalize (absorb gs adversary)) q material answers table rnd :
            ProbComp ((MasterSeed × HashOutput) × (Option Bool × List (Entry HashInput))))}[
              Hits (Marked pair.1) pair.2.2] := by
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun gs => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun material => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun keys => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun rest => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun answers => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun table => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun rnd => ?_
      rw [prEvent_map]
      exact per_sampleDet adversary gs q material keys rest answers table rnd
    _ ≤ B + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
      refine add_le_add ?_ ?_
      · refine probEvent_bind_le_of _ _ _ _ fun gs => ?_
        refine le_of_eq_of_le ?_ (win_term_le (absorb gs adversary) q B (hB gs))
        refine EvalDistEq.prEvent_eq ?_ _
        refine EvalDistEq.bind_right _ fun material => EvalDistEq.bind_right _ fun keys => ?_
        exact OracleComp.EvalDistEq.bind_const _ _
      · refine probEvent_bind_le_of _ _ _ _ fun gs => ?_
        refine le_of_eq_of_le ?_ (hits_term_le (absorb gs adversary) q)
        refine EvalDistEq.prEvent_eq ?_ _
        refine EvalDistEq.bind_right _ fun material => EvalDistEq.bind_right _ fun keys => ?_
        exact OracleComp.EvalDistEq.bind_const _ _

end leanSphincs.Security.Det
