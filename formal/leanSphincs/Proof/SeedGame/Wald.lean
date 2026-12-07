module

public import leanSphincs.Proof.SeedGame.Eliminate
public import leanSphincs.Proof.SeedGame.Collision
public import leanSphincs.Proof.Classification.Win

@[expose] public section

/-!
# Proof of seed: a seed must be touched, and each touched seed is fresh

In the seed-free run (`seedRun`), the adversary's answers are `graphFn`: the honest graph is
programmed, and every input that names a seed is read from the uniform table. A win is key
generation from the candidate seed `x` giving the public key, and key generation from `x` queries
`T || ADRS || x`: the run touches the derivations of `x` (`SeedSet P x`, `win_touches`).

For each seed `y`, whether the run touches `SeedSet P y` does not depend on the table there
(`probEvent_hits_congr`), while whether `Gen(y)` is the public key does, and only through
`P`'s derivation `T || ADRS || y` and the secrets `P || ADRS || y`. Resampling these entries
(`Resample.evalDist_overwrite`) makes them independent uniform values: `y` is a seed of the public key
with probability `2^-D` (its parameter) times the probability that uniform secrets give the public
root
(`touched_good_eq`). A run touches at most `q` seeds, so a win has probability at most `q · 2^-D`
times that root probability (`probEvent_win_le`).

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame.Wald

variable [Params]

open Security Det Stop HiddenCost GraphView Reduce SeedModel Graph Assembly Eager Concrete
  Completeness _root_.leanSphincs.SeedGame.Tree Resample Collision Short HiddenBridge Absorb Agree

attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

/-! ### Runs under a fixed answer function -/

section Runs

variable (f : HashInput → HashOutput) (table : HiddenGraph.Table)

theorem costRun_bind_support {α β : Type} (oa : OracleComp CostSpec α)
    (k : α → OracleComp CostSpec β) (result : β × List (Entry HashInput))
    (hresult : result ∈ support (costRun f table (oa >>= k))) :
    ∃ first ∈ support (costRun f table oa), ∃ second ∈ support (costRun f table (k first.1)),
      result = (second.1, first.2 ++ second.2) := by
  induction oa using OracleComp.inductionOn generalizing result with
  | pure value =>
      refine ⟨(value, []), by rw [costRun_pure]; simp, result, ?_, by simp⟩
      simpa only [pure_bind] using hresult
  | query_bind input next ih =>
      rw [bind_assoc, costRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨answer, hanswer, hresult⟩ := hresult
      rw [support_map] at hresult
      obtain ⟨inner, hinner, rfl⟩ := hresult
      obtain ⟨first, hfirst, second, hsecond, rfl⟩ := ih answer inner hinner
      refine ⟨(first.1, recorded input ++ first.2), ?_, second, hsecond, ?_⟩
      · rw [costRun_query_bind, mem_support_bind_iff]
        exact ⟨answer, hanswer, by rw [support_map]; exact ⟨first, hfirst, rfl⟩⟩
      · simp only [List.append_assoc]

/-- A lifted hash computation evaluates with the fixed function and records its queried inputs. -/
theorem costRun_liftHash_support {α : Type} (oa : OracleComp HashSpec α)
    (result : α × List (Entry HashInput))
    (hresult : result ∈ support (costRun f table (liftM oa : OracleComp CostSpec α))) :
    result = (evalWithAnswerFn f oa, (queriedInputs f oa).map Sum.inl) := by
  induction oa using OracleComp.inductionOn generalizing result with
  | pure value =>
      rw [liftM_pure, costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      rw [hresult]
      simp
  | query_bind input next ih =>
      rw [liftM_bind] at hresult
      change result ∈ support (costRun f table
        (liftM (CostSpec.query (.inl (.inr (.inl input)))) >>= fun answer =>
          (liftM (next answer) : OracleComp CostSpec α))) at hresult
      rw [costRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨answer, hanswer, hresult⟩ := hresult
      have hanswer' : answer = f input := by
        simp [fixedCostP] at hanswer
        exact hanswer
      subst answer
      rw [support_map] at hresult
      obtain ⟨inner, hinner, rfl⟩ := hresult
      rw [ih _ inner hinner]
      simp only [recorded, queriedInputs_query_bind, List.map_cons, List.singleton_append]
      rfl

/-- A capped run that returns a value is a run of the program. -/
theorem costRun_cap_support {α : Type} (computation : OracleComp CostSpec α) (budget : Nat)
    (value : α) (entries : List (Entry HashInput))
    (hresult : (some value, entries) ∈ support (costRun f table (cap computation budget))) :
    (value, entries) ∈ support (costRun f table computation) := by
  induction computation using OracleComp.inductionOn generalizing budget entries with
  | pure value' =>
      rw [cap_pure', costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      simp only [Prod.mk.injEq, Option.some.injEq] at hresult
      obtain ⟨rfl, rfl⟩ := hresult
      rw [costRun_pure]
      simp
  | query_bind input next ih =>
      rw [cap_query_bind'] at hresult
      split at hresult
      · rw [costRun_query_bind, mem_support_bind_iff] at hresult
        obtain ⟨answer, hanswer, hresult⟩ := hresult
        rw [support_map] at hresult
        obtain ⟨tail, htail, heq⟩ := hresult
        obtain ⟨tail1, tail2⟩ := tail
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rw [costRun_query_bind, mem_support_bind_iff]
        exact ⟨answer, hanswer, by rw [support_map]; exact ⟨(value, tail2), ih answer _ tail2 htail, rfl⟩⟩
      · rw [costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
        simp at hresult

/-- Two answer functions that agree off the marked inputs hit them with the same probability. -/
theorem probEvent_hits_congr (f' : HashInput → HashOutput) (marked : HashInput → Prop)
    (hagree : ∀ input, ¬marked input → f input = f' input) {α : Type}
    (computation : OracleComp CostSpec α) :
    Pr{let result ← costRun f table computation}[Hits marked result.2] =
      Pr{let result ← costRun f' table computation}[Hits marked result.2] := by
  induction computation using OracleComp.inductionOn with
  | pure value => rw [costRun_pure, costRun_pure]
  | query_bind input next ih =>
      by_cases hmarked : ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ marked bytes
      · obtain ⟨bytes, rfl, hbytes⟩ := hmarked
        have hone : ∀ g : HashInput → HashOutput, Pr{let result ← (costRun g table
            (liftM (CostSpec.query (.inl (.inr (.inl bytes)))) >>= next))}[Hits marked result.2] = 1 := by
          intro g
          refine OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun result hresult => ?_
          rw [costRun_query_bind, mem_support_bind_iff] at hresult
          obtain ⟨answer, _, hmap⟩ := hresult
          rw [support_map] at hmap
          obtain ⟨tail, _, rfl⟩ := hmap
          exact ⟨bytes, by simp [recorded], hbytes⟩
        rw [hone f, hone f']
      · have hsame : fixedCostP f table input = fixedCostP f' table input := by
          rcases input with (draw | (bytes | coordinate)) | amount
          · rfl
          · simp only [fixedCostP]
            rw [hagree bytes (fun h => hmarked ⟨bytes, rfl, h⟩)]
          · rfl
          · rfl
        have hnot : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬marked bytes :=
          fun bytes heq h => hmarked ⟨bytes, heq, h⟩
        rw [costRun_query_bind, costRun_query_bind, hsame]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        refine tsum_congr fun answer => ?_
        congr 1
        have hhit : ∀ entries, Hits marked (recorded input ++ entries) ↔ Hits marked entries :=
          fun entries => hits_append_recorded marked input entries hnot
        simp only [hhit]
        exact ih answer

end Runs

/-! ### A win touches the candidate -/

/-- The inputs that name the seed `y` for the parameter `P`: the key derivation `T || ADRS || y` and
`P || ADRS || y`. -/
def SeedSet (parameter : PublicParameter) (seed : MasterSeed) (input : HashInput) : Prop :=
  input = keygenHashInput keyTag .keys seed ∨ ∃ domain, input = keygenHashInput parameter domain seed

/-- The seed gives the public key under `g` and the table of SHAKE256 answers `gs`. -/
def Good (g : QueryImpl HashSpec Id) (gs : STab) (pk : PublicKey) (seed : MasterSeed) : Prop :=
  (evalWithAnswerFn g (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
    (@shakeTableQuery _ (tableOf gs)) seed)).1 = pk

theorem queriedInputs_keygen [ShakeTable] (g : QueryImpl HashSpec Id) (seed : MasterSeed) :
    keygenHashInput keyTag .keys seed ∈ queriedInputs g (Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × Seeded.SecretKey)) := by
  have h : (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey)) =
      (deriveKeys seed : OracleComp HashSpec ShakeOutput) >>= fun keys => do
        let root ← Seeded.treeRoot (keyParameter keys) topLayer rootTree seed
        return (⟨root, keyParameter keys⟩, ⟨seed, keyParameter keys, root, keyPrf keys⟩) := rfl
  rw [h, queriedInputs_bind]
  have hp : queriedInputs g (deriveKeys seed : OracleComp HashSpec ShakeOutput) =
      [keygenHashInput keyTag .keys seed] := by
    change queriedInputs g (liftM (HashSpec.query (keygenHashInput keyTag .keys seed)) >>=
      fun _ => pure (ShakeTable.fn (keygenHashInput keyTag .keys seed))) = _
    rw [queriedInputs_query_bind, queriedInputs_pure]
  rw [hp]
  simp

/-- A winning run of the seed-free seed game touches the derivations of a seed whose key is the
public key. -/
theorem win_touches (adversary : Adversary) (gs : STab) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable)
    (result : Option Bool × List (Entry HashInput))
    (hresult : result ∈ support (seedRun adversary gs q material answers table rnd))
    (hwin : Win result) :
    ∃ seed, Hits (SeedSet (SeedModel.parameter material) seed) result.2 ∧
      Good (graphFn material answers table) gs
        ⟨(publicData (labelsOf material answers) (highsOf rnd)).root, SeedModel.parameter material⟩
        seed := by
  let : ShakeTable := tableOf gs
  obtain ⟨value, hvalue, rfl⟩ := hwin
  obtain ⟨out, entries⟩ := result
  simp only at hvalue
  subst hvalue
  unfold seedRun seedGameAt at hresult
  have hrun := costRun_cap_support _ _ _ _ _ _ hresult
  unfold seedCostGame at hrun
  obtain ⟨_, _, second, hsecond, heq⟩ := costRun_bind_support _ _ _ _ _ hrun
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hsecond1, rfl⟩ := heq
  unfold seedCostRest at hsecond
  obtain ⟨inter, _, third, hthird, heq3⟩ := costRun_bind_support _ _ _ _ _ hsecond
  obtain ⟨⟨candidate, log⟩, interEntries⟩ := inter
  dsimp only at hthird
  obtain ⟨keysR, hkeysR, fourth, hfourth, heq4⟩ := costRun_bind_support _ _ _ _ _ hthird
  obtain rfl := costRun_liftHash_support _ _ _ _ hkeysR
  rw [costRun_pure, support_pure, Set.mem_singleton_iff] at hfourth
  subst hfourth
  refine ⟨candidate, ?_, ?_⟩
  · refine ⟨keygenHashInput keyTag .keys candidate, ?_, Or.inl rfl⟩
    rw [heq3, heq4]
    simp only [List.mem_append, List.mem_map]
    exact Or.inr (Or.inr (Or.inl ⟨_, queriedInputs_keygen _ candidate, rfl⟩))
  · have h1 : third.1 = true := by
      rw [heq3] at hsecond1
      exact hsecond1.symm
    rw [heq4] at h1
    simpa [Good] using h1

/-! ### Resampling a seed's derivations -/

/-- A union bound over a countable family of events. -/
theorem probEvent_exists_le_tsum {α ι : Type} (mx : ProbComp α) (event : ι → α → Prop) :
    Pr{let x ← mx}[∃ i, event i x] ≤ ∑' i, Pr{let x ← mx}[(event i) x] := by
  have hite : ∀ i, Pr{let x ← mx}[(event i) x] = ∑' x, if event i x then Pr{let y ← mx}[y = x] else 0 :=
    fun i => OracleComp.prEvent_eq_tsum_ite mx (event i)
  rw [OracleComp.prEvent_eq_tsum_ite mx (fun x => ∃ i, event i x)]
  simp only [hite]
  rw [tsum_comm]
  refine tsum_le_tsum fun x => ?_
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact le_trans (le_of_eq (by simp [hi])) (le_tsum _ i)
  · exact zero_le

section Fixed

variable (material : Material) (answers : CanonicalGraphLabels)

theorem graphFn_congr (table table' : Eager.Table) (input : HashInput)
    (h : ∀ hs : IsShort input, table ⟨input, hs⟩ = table' ⟨input, hs⟩) :
    graphFn material answers table input = graphFn material answers table' input := by
  by_cases hs : IsShort input <;> simp [graphFn, extend, hs, h]

theorem graphFn_seed (table : Eager.Table) (input : HashInput) (hs : IsShort input)
    (hnot : ∀ parameter domain payload, input ≠ tweakableHashInput parameter domain payload) :
    graphFn material answers table input = table ⟨input, hs⟩ := by
  unfold graphFn extend graphCache
  rw [HiddenGraph.programGraphCache_preserves_other (hmiss := fun position _ heq =>
    hnot _ _ _ heq)]
  simp [hs]

end Fixed

/-- The surrogate derivation `P || ADRS || y` at a level, as a short input. -/
def spt (parameter : PublicParameter) (seed : MasterSeed) (level : Fin maxLayerHeight) : ShortIn :=
  ⟨keygenHashInput parameter (.surrogate level) seed, by
    have := bound_ge; have := hashBytes_eq; simp only [IsShort, keygenHashInput_length']; omega⟩

theorem spt_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (spt parameter seed) := by
  intro l l' h
  have := (keygenInput_injective (congrArg Subtype.val h)).2.1
  simpa only [KeygenDomain.surrogate.injEq] using this

noncomputable instance : SampleableType (Fin maxLayerHeight → HashOutput) := SampleableType.ofFintype _

/-- The table with the surrogate derivations of `y` under `P` set to `u2`. -/
noncomputable def resample (parameter : PublicParameter) (seed : MasterSeed) (table : Eager.Table)
    (u2 : Fin maxLayerHeight → HashOutput) : Eager.Table :=
  overwrite (spt parameter seed) table u2

theorem resample_spt (parameter : PublicParameter) (seed : MasterSeed) (table : Eager.Table)
    (u2 : Fin maxLayerHeight → HashOutput)
    (level : Fin maxLayerHeight) :
    resample parameter seed table u2 (spt parameter seed level) = u2 level := by
  unfold resample
  exact overwrite_apply (spt_injective parameter seed) _ u2 level

theorem resample_other (parameter : PublicParameter) (seed : MasterSeed) (table : Eager.Table)
    (u2 : Fin maxLayerHeight → HashOutput)
    (input : ShortIn) (hk : ∀ level, input ≠ spt parameter seed level) :
    resample parameter seed table u2 input = table input := by
  unfold resample
  rw [overwrite_apply_of_not _ _ (fun d h => hk d h.symm)]

/-- The secrets `v` with the surrogates `u2`. -/
noncomputable def withSurrogates (v : Outputs) (u2 : Fin maxLayerHeight → HashOutput) : Outputs :=
  overwrite (fun level => (.inr (.inr level) : SecretPosition)) v u2

theorem surrogatePosition_injective :
    Function.Injective (fun level : Fin maxLayerHeight => (.inr (.inr level) : SecretPosition)) := by
  intro l l' h
  simpa using h

section Seed

variable (material : Material) (answers : CanonicalGraphLabels) (parameter : PublicParameter)
  (seed : MasterSeed) (table : Eager.Table)
  (u2 : Fin maxLayerHeight → HashOutput)

theorem graphFn_resample_tweak (parameter' : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    graphFn material answers (resample parameter seed table u2)
        (tweakableHashInput parameter' domain payload) =
      graphFn material answers table (tweakableHashInput parameter' domain payload) := by
  refine graphFn_congr material answers _ _ _ (fun hs => resample_other _ _ _ _ _ ?_)
  intro d h
  exact keygenInput_ne_hashInput _ _ _ _ _ _ (congrArg Subtype.val h).symm

theorem graphFn_resample_off (input : HashInput) (hnot : ¬SeedSet parameter seed input) :
    graphFn material answers (resample parameter seed table u2) input =
      graphFn material answers table input := by
  refine graphFn_congr material answers _ _ _ (fun hs => resample_other _ _ _ _ _ ?_)
  intro d h
  exact hnot (Or.inr ⟨_, congrArg Subtype.val h⟩)

/-- `y` is a seed of `⟨root, P⟩` under the resampled table and the exchanged table of SHAKE256
answers with the key answer `keys` exactly when `keys` starts with `P` and the secrets `v` with the
surrogates `u2` give the root. -/
theorem good_resample (root : Digest) (gs : STab) (v : Outputs) (keys : ShakeOutput) :
    Good (graphFn material answers (resample parameter seed table u2))
        (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) keys) ⟨root, parameter⟩ seed ↔
      keyParameter keys = parameter ∧
        rootVal (graphFn material answers table) parameter (withSurrogates v u2) = root := by
  let : ShakeTable := tableOf (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) keys)
  set g := graphFn material answers (resample parameter seed table u2)
  have hd : ShakeTable.fn (keygenHashInput keyTag .keys seed) = keys :=
    Absorb.fn_keysInput_setKeys seed _ keys
  have hk : ∀ level, g (keygenHashInput parameter (.surrogate level) seed) = u2 level := by
    intro level
    show graphFn material answers (resample parameter seed table u2)
      (keygenHashInput parameter (.surrogate level) seed) = u2 level
    rw [graphFn_seed material answers _ (keygenHashInput parameter (.surrogate level) seed)
      (spt parameter seed level).2 (fun p d payload h => keygenInput_ne_hashInput _ _ _ _ _ _ h)]
    exact resample_spt parameter seed table u2 level
  have htweak : TweakAgree g (graphFn material answers table) parameter :=
    fun domain payload => graphFn_resample_tweak material answers parameter seed table u2 _ _ _
  have htrunc : ∀ position, truncateHash (secretsOf g ShakeTable.fn parameter seed position) =
      truncateHash (withSurrogates v u2 position) := by
    rintro (⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level)
    · rw [secretsOf, truncateHash_widen, withSurrogates, overwrite_apply_of_not _ _ (by simp)]
      exact (congrArg (secretOf chain.val) (Absorb.tableOf_setKeys_keygen seed _ keys (by simp))).trans
        (Absorb.secretOf_swapOut_ots seed parameter gs v lay tree leaf chain)
    · rw [secretsOf, truncateHash_widen, withSurrogates, overwrite_apply_of_not _ _ (by simp)]
      exact (congrArg (secretOf leaf.val) (Absorb.tableOf_setKeys_keygen seed _ keys (by simp))).trans
        (Absorb.secretOf_swapOut_fors seed parameter gs v index κ leaf)
    · rw [secretsOf, withSurrogates, overwrite_apply surrogatePosition_injective, hk]
  unfold Good
  rw [eval_keygenFromSeed, hd]
  constructor
  · intro h
    obtain ⟨hroot, hparam⟩ := PublicKey.mk.inj h
    refine ⟨hparam, ?_⟩
    rw [hparam] at hroot
    rw [← hroot, ← rootVal_congr htweak, rootVal_congr_truncate _ _ htrunc]
  · rintro ⟨hparam, hroot⟩
    rw [hparam]
    simp only [PublicKey.mk.injEq, and_true]
    rw [rootVal_congr_truncate _ _ htrunc, rootVal_congr htweak, ← hroot]

end Seed

/-- Averaging over a uniform table is averaging over the table overwritten on the image of an
injective map. -/
theorem tsum_overwrite {J : Type} [Fintype J] [DecidableEq J] [SampleableType (J → HashOutput)]
    {ι : J → ShortIn} (hι : Function.Injective ι) (Φ : Eager.Table → ℝ≥0∞) :
    ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] * Φ table =
      ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
        ∑' u, Pr{let x ← ($ᵗ (J → HashOutput) : ProbComp (J → HashOutput))}[x = u] *
          Φ (overwrite ι table u) := by
  have h := evalDist_overwrite (D := ShortIn) (R := HashOutput) hι
  calc _ = ∑' table, Pr{let x ← (do
          let g ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let u ← ($ᵗ (J → HashOutput) : ProbComp (J → HashOutput))
          pure (overwrite ι g u))}[x = table] * Φ table := tsum_congr fun table => by rw [h.prEvent_eq]
    _ = _ := by
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun table => ?_
      congr 1
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun u => ?_
      rw [OracleComp.tsum_prEvent_pure_mul]

/-- Averaging over a uniform table of SHAKE256 answers is averaging over the table with its secret
parts at a seed exchanged with uniform secrets. -/
theorem tsum_swapOut (seed : MasterSeed) (parameter : PublicParameter) (Φ : STab → ℝ≥0∞) :
    ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * Φ gs =
      ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        ∑' v, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] * Φ (Absorb.swapOut seed parameter gs v) := by
  have h := Absorb.evalDist_swapOut seed parameter
  calc _ = ∑' gs, Pr{let x ← (do
          let g ← ($ᵗ STab : ProbComp STab)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (Absorb.swapOut seed parameter g v))}[x = gs] * Φ gs :=
            tsum_congr fun gs => by rw [h.prEvent_eq]
    _ = _ := by
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun gs => ?_
      congr 1
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun v => ?_
      rw [OracleComp.tsum_prEvent_pure_mul]

/-- Setting the key answer of a uniform table of SHAKE256 answers to a uniform answer leaves it
uniform. -/
theorem evalDist_setKeys (seed : MasterSeed) :
    (do
      let gs ← ($ᵗ STab : ProbComp STab)
      let k ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)
      pure (Absorb.setKeys seed gs k)) =ᵈ ($ᵗ STab : ProbComp STab) := by
  have h := SeedCoupling.evalDist_update_uniform (Absorb.keysShort seed)
    (fun g : STab => (pure g : ProbComp STab))
  rw [bind_pure] at h
  exact h.symm

/-- Averaging over a uniform table of SHAKE256 answers is averaging over the table with an
independent uniform answer at the key derivation of a seed. -/
theorem tsum_setKeys (seed : MasterSeed) (Φ : STab → ℝ≥0∞) :
    ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * Φ gs =
      ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        ∑' k, Pr{let x ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)}[x = k] * Φ (Absorb.setKeys seed gs k) := by
  have h := evalDist_setKeys seed
  calc _ = ∑' gs, Pr{let x ← (do
          let g ← ($ᵗ STab : ProbComp STab)
          let k ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)
          pure (Absorb.setKeys seed g k))}[x = gs] * Φ gs :=
            tsum_congr fun gs => by rw [h.prEvent_eq]
    _ = _ := by
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun gs => ?_
      congr 1
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun k => ?_
      rw [OracleComp.tsum_prEvent_pure_mul]

/-- The public parameter of a uniform key answer is a given one with probability `2^-D`. -/
theorem probEvent_keyParameter_eq (parameter : PublicParameter) :
    Pr{let k ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)}[keyParameter k = parameter] = eps := by
  have hk : ∀ m1 prf rest, decide (keyParameter (keysAnswer (truncateHash m1) prf rest) = parameter) =
      decide (truncateHash m1 = parameter) := fun m1 prf rest => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact Iff.of_eq (congrArg (· = parameter) (keyParameter_keysAnswer _ _ _))
  have h2 : ((fun k => decide (keyParameter k = parameter)) <$>
        ($ᵗ ShakeOutput : ProbComp ShakeOutput)) =ᵈ
      ((fun m => decide (truncateHash m = parameter)) <$> ($ᵗ HashOutput : ProbComp HashOutput)) := by
    refine (evalDist_keysAnswer.symm.map _).trans ?_
    simp only [map_bind, map_pure, hk]
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun m1 => ?_
    refine (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans ?_
    exact OracleComp.EvalDistEq.bind_const _ _
  have h1 := h2.prEvent_eq (· = true)
  rw [prEvent_map, prEvent_map] at h1
  simp only [decide_eq_true_eq] at h1
  rw [h1]
  exact probEvent_truncate_eq parameter

/-- The probability that uniform secrets give the root `root` under `g`. -/
noncomputable def rootProb (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) : ℝ≥0∞ :=
  Pr{let v ←
    ($ᵗ Outputs : ProbComp Outputs)}[rootVal g parameter (secretsOfOutputs v) = root]

theorem tsum_indicator {β : Type} (mx : ProbComp β) (event : β → Prop) [DecidablePred event] :
    ∑' u, Pr{let x ← mx}[x = u] * (if event u then 1 else 0) = Pr{let x ← mx}[event x] := by
  rw [OracleComp.prEvent_eq_tsum_ite]
  refine tsum_congr fun u => ?_
  by_cases h : event u <;> simp [h]

/-- Uniform secrets with uniform surrogates are uniform secrets. -/
theorem rootProb_withSurrogates (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) :
    ∑' u2, Pr{let x ← ($ᵗ (Fin maxLayerHeight → HashOutput) : ProbComp _)}[x = u2] *
      ∑' v, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] *
        (if rootVal g parameter (withSurrogates v u2) = root then 1 else 0) =
      rootProb g parameter root := by
  have h := evalDist_overwrite (D := SecretPosition) (R := HashOutput) (J := Fin maxLayerHeight)
    surrogatePosition_injective
  have hunif : ∀ w : Outputs, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = w] =
      Pr{let x ← ($ᵗ (SecretPosition → HashOutput) : ProbComp (SecretPosition → HashOutput))}[x = w] := by
    intro w
    simp only [SampleableType.prEvent_uniformSample_eq_singleton_natCard]
  let I : Outputs → ℝ≥0∞ := fun x => if rootVal g parameter x = root then 1 else 0
  calc _ = ∑' u2 : Fin maxLayerHeight → HashOutput, ∑' v : Outputs,
          Pr{let x ← ($ᵗ (Fin maxLayerHeight → HashOutput) : ProbComp _)}[x = u2] *
            (Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] * I (withSurrogates v u2)) :=
        tsum_congr fun u2 => ENNReal.tsum_mul_left.symm
    _ = ∑' v : Outputs, ∑' u2 : Fin maxLayerHeight → HashOutput,
          Pr{let x ← ($ᵗ (Fin maxLayerHeight → HashOutput) : ProbComp _)}[x = u2] *
            (Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] * I (withSurrogates v u2)) := tsum_comm
    _ = ∑' v, Pr{let x ← ($ᵗ (SecretPosition → HashOutput) : ProbComp (SecretPosition → HashOutput))}[x = v] *
        ∑' u2, Pr{let x ← ($ᵗ (Fin maxLayerHeight → HashOutput) : ProbComp _)}[x = u2] *
          ∑' x, Pr{let y ← (pure (withSurrogates v u2) : ProbComp Outputs)}[y = x] * I x := by
        refine tsum_congr fun v => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun u2 => ?_
        rw [OracleComp.tsum_prEvent_pure_mul, hunif v]
        ring
    _ = ∑' x, Pr{let y ← (do
          let w ← ($ᵗ (SecretPosition → HashOutput) : ProbComp (SecretPosition → HashOutput))
          let u ← ($ᵗ (Fin maxLayerHeight → HashOutput) : ProbComp _)
          pure (overwrite (fun level => (.inr (.inr level) : SecretPosition)) w u))}[y = x] * I x := by
        rw [OracleComp.tsum_prEvent_bind_mul]
        refine tsum_congr fun v => ?_
        congr 1
        rw [OracleComp.tsum_prEvent_bind_mul]
        rfl
    _ = ∑' x, Pr{let y ← ($ᵗ Outputs : ProbComp Outputs)}[y = x] * I x :=
        tsum_congr fun x => by rw [h.prEvent_eq, hunif x]
    _ = _ := by
        rw [rootProb, OracleComp.prEvent_eq_tsum_ite]
        refine tsum_congr fun x => ?_
        simp only [I, secretsOfOutputs]
        by_cases hx : rootVal g parameter x = root <;> simp only [hx, ↓reduceIte, mul_one, mul_zero]

/-- **One seed.** Weighting a quantity that does not see a seed's derivations by whether the
seed gives the public key is weighting it by `2^-D` times the root probability, over uniform
secrets. -/
theorem touched_good_eq (material : Material) (answers : CanonicalGraphLabels)
    (parameter : PublicParameter) (root : Digest) (seed : MasterSeed)
    (H : Eager.Table → STab → ℝ≥0∞)
    (hH : ∀ table gs u2 v k,
      H (resample parameter seed table u2)
        (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) k) = H table gs) :
    ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
      ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        (H table gs * (if Good (graphFn material answers table) gs ⟨root, parameter⟩ seed then 1 else 0)) =
      ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
        ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
          (H table gs * (eps * rootProb (graphFn material answers table) parameter root)) := by
  rw [tsum_overwrite (spt_injective parameter seed)]
  refine tsum_congr fun table => ?_
  congr 1
  have hres : ∀ u2, overwrite (spt parameter seed) table u2 = resample parameter seed table u2 :=
    fun _ => rfl
  simp only [hres]
  set R := rootProb (graphFn material answers table) parameter root
  set A := ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * H table gs with hA
  obtain ⟨S, hS⟩ : ∃ S : (Fin maxLayerHeight → HashOutput) → ℝ≥0∞, S = fun u2 =>
      ∑' v, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] *
        (if rootVal (graphFn material answers table) parameter (withSurrogates v u2) = root
          then 1 else 0) := ⟨_, rfl⟩
  have hstep : ∀ u2 : Fin maxLayerHeight → HashOutput,
      ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        (H (resample parameter seed table u2) gs *
          (if Good (graphFn material answers (resample parameter seed table u2)) gs
            ⟨root, parameter⟩ seed then 1 else 0)) = eps * S u2 * A := by
    intro u2
    rw [tsum_setKeys seed, tsum_swapOut seed parameter]
    have hk : ∀ gs v, ∑' k, Pr{let x ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)}[x = k] *
        (H (resample parameter seed table u2)
            (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) k) *
          (if Good (graphFn material answers (resample parameter seed table u2))
            (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) k)
            ⟨root, parameter⟩ seed then 1 else 0)) =
        eps * H table gs *
          (if rootVal (graphFn material answers table) parameter (withSurrogates v u2) = root
            then 1 else 0) := by
      intro gs v
      calc _ = ∑' k, H table gs *
            (if rootVal (graphFn material answers table) parameter (withSurrogates v u2) = root
              then 1 else 0) *
            (Pr{let x ← ($ᵗ ShakeOutput : ProbComp ShakeOutput)}[x = k] *
              (if keyParameter k = parameter then 1 else 0)) :=
            tsum_congr fun k => by
              rw [hH, good_resample]
              by_cases ha : keyParameter k = parameter <;>
                by_cases hb : rootVal (graphFn material answers table) parameter
                  (withSurrogates v u2) = root <;>
                simp [ha, hb, mul_comm]
        _ = _ := by
            rw [ENNReal.tsum_mul_left, tsum_indicator, probEvent_keyParameter_eq]
            ring
    simp only [hk]
    have hv : ∀ gs, ∑' v, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] *
        (eps * H table gs *
          (if rootVal (graphFn material answers table) parameter (withSurrogates v u2) = root
            then 1 else 0)) = eps * S u2 * H table gs := by
      intro gs
      calc _ = ∑' v, eps * H table gs * (Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = v] *
            (if rootVal (graphFn material answers table) parameter (withSurrogates v u2) = root
              then 1 else 0)) := tsum_congr fun v => by ring
        _ = _ := by
            rw [ENNReal.tsum_mul_left, hS]
            ring
    simp only [hv]
    calc _ = ∑' gs : STab, eps * S u2 * (Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * H table gs) :=
          tsum_congr fun gs => by ring
      _ = eps * S u2 * A := ENNReal.tsum_mul_left
  simp only [hstep]
  have hR : ∑' u2 : Fin maxLayerHeight → HashOutput,
      Pr{let x ← ($ᵗ (Fin maxLayerHeight → HashOutput) : ProbComp _)}[x = u2] * S u2 = R := by
    rw [hS]
    exact rootProb_withSurrogates (graphFn material answers table) parameter root
  calc _ = ∑' u2 : Fin maxLayerHeight → HashOutput, eps * A *
        (Pr{let x ← ($ᵗ (Fin maxLayerHeight → HashOutput) : ProbComp _)}[x = u2] * S u2) :=
        tsum_congr fun u2 => by ring
    _ = eps * R * A := by rw [ENNReal.tsum_mul_left, hR]; ring
    _ = ∑' gs : STab, eps * R * (Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * H table gs) := by
        rw [hA, ENNReal.tsum_mul_left]
    _ = _ := tsum_congr fun gs => by ring

/-- A capped run touches at most `q` seeds. -/
theorem tsum_hits_le (parameter : PublicParameter) (q : Nat) (entries : List (Entry HashInput))
    (hcost : traceCost entries ≤ q) :
    ∑' seed : MasterSeed, (if Hits (SeedSet parameter seed) entries then 1 else 0 : ℝ≥0∞) ≤ q := by
  let ordinary : List HashInput := entries.filterMap fun entry => match entry with
    | .inl input => some input
    | .inr _ => none
  have hsub : (Finset.univ.filter fun seed : MasterSeed => Hits (SeedSet parameter seed) entries) ⊆
      (ordinary.filterMap SeedGuess.parseSeed).toFinset := by
    intro seed hseed
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hseed
    obtain ⟨input, hmem, hset⟩ := hseed
    have hhit : SeedGuess.SeedHit input seed := by
      rcases hset with h | ⟨domain, h⟩
      · exact ⟨keyTag, .keys, h.symm⟩
      · exact ⟨parameter, domain, h.symm⟩
    simp only [List.mem_toFinset, List.mem_filterMap]
    refine ⟨input, ?_, (SeedGuess.parseSeed_eq_some_iff input seed).mpr hhit⟩
    simp only [ordinary, List.mem_filterMap]
    exact ⟨.inl input, hmem, rfl⟩
  have hcard := (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans
    ((List.length_filterMap_le _ _).trans ((ordinary_length_le_cost entries).trans hcost)))
  rw [tsum_fintype, Finset.sum_boole]
  exact_mod_cast hcard

/-- The seed-free run of a table touches at most `q` seeds on average. -/
theorem tsum_probEvent_hits_le (adversary : Adversary) (gs : STab) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    ∑' seed, Pr{let result ← seedRun adversary gs q material answers table rnd}[Hits (SeedSet (SeedModel.parameter material) seed) result.2] ≤ q := by
  have hite : ∀ seed, Pr{let result ← seedRun adversary gs q material answers table rnd}[
      Hits (SeedSet (SeedModel.parameter material) seed) result.2] =
        ∑' result, if Hits (SeedSet (SeedModel.parameter material) seed) result.2 then
          Pr{let x ← seedRun adversary gs q material answers table rnd}[x = result] else 0 :=
    fun seed => OracleComp.prEvent_eq_tsum_ite _ _
  simp only [hite]
  rw [tsum_comm]
  calc _ ≤ ∑' result, Pr{let x ← seedRun adversary gs q material answers table rnd}[x = result] *
        (q : ℝ≥0∞) := by
        refine tsum_le_tsum fun result => ?_
        by_cases hres : result ∈ support (seedRun adversary gs q material answers table rnd)
        · have hcost := costRun_cap_cost_le _ _ _ q result hres
          calc _ = ∑' seed, Pr{let x ← seedRun adversary gs q material answers table rnd}[x = result] *
                (if Hits (SeedSet (SeedModel.parameter material) seed) result.2 then 1 else 0) :=
                tsum_congr fun seed => by split <;> simp
            _ = _ * ∑' seed, (if Hits (SeedSet (SeedModel.parameter material) seed) result.2
                then 1 else 0) := ENNReal.tsum_mul_left
            _ ≤ _ := mul_le_mul' le_rfl (tsum_hits_le _ q result.2 hcost)
        · rw [prEvent_eq_zero_of_not_mem_support _ hres]
          simp
    _ ≤ q := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)

/-- Touching a seed's derivations does not depend on the table there, nor on the table of SHAKE256
answers there: the adversary absorbed at the two tables, and the final key generation, agree until
such a query. -/
theorem hits_resample (adversary : Adversary) (gs : STab) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) (seed : MasterSeed)
    (u2 : Fin maxLayerHeight → HashOutput) (v : Outputs) (k : ShakeOutput) :
    Pr{let result ← (seedRun adversary
        (Absorb.setKeys seed (Absorb.swapOut seed (SeedModel.parameter material) gs v) k) q material answers
        (resample (SeedModel.parameter material) seed table u2) rnd)}[Hits (SeedSet (SeedModel.parameter material) seed) result.2] =
    Pr{let result ← seedRun adversary gs q material answers table rnd}[Hits (SeedSet (SeedModel.parameter material) seed) result.2] := by
  unfold seedRun
  exact probEvent_hits_eq₂ _ _ _ _
    (fun input hnot => graphFn_resample_off material answers _ seed table u2 input hnot)
    (seedGameAt_agree (SeedSet (SeedModel.parameter material) seed) adversary _ gs
      (fun input hnot => by
        rw [Absorb.setKeys_other seed _ _ (fun h => hnot (Or.inl (congrArg Subtype.val h)))]
        exact Absorb.swapOut_off seed _ gs v input fun domain h => hnot (Or.inr ⟨domain, h⟩))
      _ _ rnd q)

/-- **The seed-free win.** For fixed material, labels and randomizers, a win has probability at
most `q · 2^-D` times the probability that uniform secrets give the public root. -/
theorem probEvent_win_le (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (rnd : RTable) :
    Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
        ($ᵗ STab : ProbComp STab) >>= fun gs => seedRun adversary gs q material answers table rnd}[Win x] ≤
      q * eps * Pr{let x ←
        (do
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (table, v))}[rootVal (graphFn material answers x.1) (SeedModel.parameter material)
            (secretsOfOutputs x.2) = (publicData (labelsOf material answers) (highsOf rnd)).root] := by
  set parameter := SeedModel.parameter material
  set root := (publicData (labelsOf material answers) (highsOf rnd)).root
  let hits : MasterSeed → Eager.Table → STab → ℝ≥0∞ := fun seed table gs =>
    Pr{let result ← seedRun adversary gs q material answers table rnd}[Hits (SeedSet parameter seed) result.2]
  have hper : ∀ table gs, Pr{let x ← seedRun adversary gs q material answers table rnd}[Win x] ≤
      ∑' seed, hits seed table gs *
        (if Good (graphFn material answers table) gs ⟨root, parameter⟩ seed then 1 else 0) := by
    intro table gs
    calc _ ≤ Pr{let result ← seedRun adversary gs q material answers table rnd}[∃ seed, Hits (SeedSet parameter seed) result.2 ∧
          Good (graphFn material answers table) gs ⟨root, parameter⟩ seed] :=
          prEvent_mono_of_support _ _ _ fun result hres hwin =>
            win_touches adversary gs q material answers table rnd result hres hwin
      _ ≤ _ := probEvent_exists_le_tsum _ _
      _ = _ := tsum_congr fun seed => by
          by_cases hgood : Good (graphFn material answers table) gs ⟨root, parameter⟩ seed
          · simp only [hgood, and_true, ite_true, mul_one]
            rfl
          · simp [hgood]
  have hinv : ∀ seed table gs u2 v k,
      hits seed (resample parameter seed table u2)
          (Absorb.setKeys seed (Absorb.swapOut seed parameter gs v) k) =
        hits seed table gs :=
    fun seed table gs u2 v k => hits_resample adversary gs q material answers table rnd seed u2 v k
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc _ ≤ ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
        ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
        ∑' seed, hits seed table gs *
          (if Good (graphFn material answers table) gs ⟨root, parameter⟩ seed then 1 else 0) := by
        refine tsum_le_tsum fun table => mul_le_mul' le_rfl ?_
        rw [OracleComp.prEvent_bind_eq_tsum]
        exact tsum_le_tsum fun gs => mul_le_mul' le_rfl (hper table gs)
    _ = ∑' seed : MasterSeed, ∑' table : Eager.Table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          ∑' gs : STab, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * (hits seed table gs *
            (if Good (graphFn material answers table) gs ⟨root, parameter⟩ seed then 1 else 0)) := by
        simp only [← ENNReal.tsum_mul_left]
        calc _ = ∑' table : Eager.Table, ∑' seed : MasterSeed, ∑' gs : STab,
              Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
                (Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] * (hits seed table gs *
                  (if Good (graphFn material answers table) gs ⟨root, parameter⟩ seed then 1 else 0))) :=
              tsum_congr fun table => tsum_comm
          _ = _ := tsum_comm
    _ = ∑' seed : MasterSeed, ∑' table : Eager.Table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          ∑' gs : STab, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
            (hits seed table gs * (eps * rootProb (graphFn material answers table) parameter root)) :=
        tsum_congr fun seed => touched_good_eq material answers parameter root seed (hits seed)
          (hinv seed)
    _ = ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
            (eps * rootProb (graphFn material answers table) parameter root *
              ∑' seed, hits seed table gs) := by
        simp only [← ENNReal.tsum_mul_left]
        calc _ = ∑' table : Eager.Table, ∑' seed : MasterSeed, ∑' gs : STab,
              Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
                (Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
                  (hits seed table gs * (eps * rootProb (graphFn material answers table) parameter root))) :=
              tsum_comm
          _ = ∑' table : Eager.Table, ∑' gs : STab, ∑' seed : MasterSeed,
              Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
                (Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
                  (hits seed table gs * (eps * rootProb (graphFn material answers table) parameter root))) :=
              tsum_congr fun table => tsum_comm
          _ = _ := tsum_congr fun table => tsum_congr fun gs => tsum_congr fun seed => by ring
    _ ≤ ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          ∑' gs, Pr{let x ← ($ᵗ STab : ProbComp STab)}[x = gs] *
            (eps * rootProb (graphFn material answers table) parameter root * q) :=
        tsum_le_tsum fun table => mul_le_mul' le_rfl (tsum_le_tsum fun gs =>
          mul_le_mul' le_rfl (mul_le_mul' le_rfl
            (tsum_probEvent_hits_le adversary gs q material answers table rnd)))
    _ ≤ ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          (eps * rootProb (graphFn material answers table) parameter root * q) :=
        tsum_le_tsum fun table => mul_le_mul' le_rfl (DetValue.tsum_prob_mul_le _ _)
    _ = q * eps * ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          rootProb (graphFn material answers table) parameter root := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun table => ?_
        ring
    _ = _ := by
        congr 1
        rw [OracleComp.prEvent_bind_eq_tsum]
        refine tsum_congr fun table => ?_
        congr 1
        rw [rootProb, show (($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (table, v) : ProbComp (Eager.Table × Outputs))) =
            (fun v => (table, v)) <$> ($ᵗ Outputs : ProbComp Outputs) by rw [bind_pure_comp],
          prEvent_map]

end leanSphincs.SeedGame.Wald
