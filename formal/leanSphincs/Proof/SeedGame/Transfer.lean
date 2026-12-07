module

public import leanSphincs.Proof.Reduction.InternalizeGame
public import leanSphincs.Proof.Reduction.SeedFreeGame
public import leanSphincs.Proof.SeedGame.Collision

@[expose] public section

/-!
# Proof of seed: from the graph view back to a uniform table

`Wald.probEvent_win_le` bounds a win by the probability that uniform secrets give the public root,
measured under `graphFn` (the honest graph programmed with uniform labels). This file shows that
probability is the probability that two independent keys share a root under a uniform table
(`probEvent_root_le`), which `Collision.probEvent_root_collision` bounds by `(h_top + 2^w + 1) / 2^D`:

* the public root is the root of the material's secrets under `graphFn` (`honest_root`);
* a computation that reads only tweakable inputs has the same law under the graph view and under the
  lazy random oracle (`Graph.evalDist_graph_continuation`), hence under a uniform table
  (`transfer`).

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame.Transfer

variable [Params]

open Security Det Stop HiddenCost GraphView Reduce SeedModel Graph Assembly Eager Concrete
  Completeness _root_.leanSphincs.SeedGame.Tree Resample Collision Short Internalize SeedCoupling

attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

/-! ### The root of given secrets as a computation -/

noncomputable def leafComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (secrets : Secrets) : OracleComp HashSpec Digest := do
  let ends ← sequenceFin fun chainIdx =>
    (chainWalk parameter lay tree leaf chainIdx 0 (chainLength - 1)
      (truncateHash (secrets (.inl (lay, tree, leaf, chainIdx)))) : OracleComp HashSpec Digest)
  leafHash parameter lay tree leaf ends

noncomputable def nodeComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (secrets : Secrets) : Nat → Nat → OracleComp HashSpec Digest
  | 0, nodeIdx => leafComp parameter lay tree (leafOfNat nodeIdx) secrets
  | level + 1, nodeIdx => do
      let left ← nodeComp parameter lay tree secrets level (2 * nodeIdx)
      let right ← nodeComp parameter lay tree secrets level (2 * nodeIdx + 1)
      tweakableHash parameter (.node lay tree (level + 1) nodeIdx) (nodePayload left right)

noncomputable def spineComp (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) : Nat → OracleComp HashSpec Digest
  | 0 => nodeComp parameter lay tree secrets (keptHeight lay) 0
  | steps + 1 => do
      let below ← spineComp parameter lay tree secrets steps
      let sibling := surVal secrets (keptHeight lay + steps)
      tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) 0) (nodePayload below sibling)

noncomputable def rootComp (parameter : PublicParameter) (secrets : Secrets) :
    OracleComp HashSpec Digest :=
  spineComp parameter topLayer rootTree secrets (layerHeight topLayer - keptHeight topLayer)

theorem eval_chainWalk (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (start steps : Nat)
    (value : Digest) :
    evalWithAnswerFn g (chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest) = chainVal g parameter lay tree leaf chainIdx start steps value := by
  induction steps with
  | zero => rw [chainWalk, chainVal, evalWithAnswerFn_pure]
  | succ steps ih =>
      rw [chainWalk, chainVal, evalWithAnswerFn_bind, ih]
      split
      · rw [eval_tweakableHash, th]
      · rw [evalWithAnswerFn_pure]

theorem eval_leafComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (secrets : Secrets) :
    evalWithAnswerFn g (leafComp parameter lay tree leaf secrets) =
      leafVal g parameter lay tree leaf secrets := by
  rw [leafComp, evalWithAnswerFn_bind, eval_sequenceFin]
  simp only [leafHash, eval_tweakableHash, leafVal, th, eval_chainWalk]

theorem eval_nodeComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) (level nodeIdx : Nat) :
    evalWithAnswerFn g (nodeComp parameter lay tree secrets level nodeIdx) =
      nodeVal g parameter lay tree secrets level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => exact eval_leafComp g parameter lay tree _ secrets
  | succ level ih =>
      rw [nodeComp, nodeVal]
      simp only [evalWithAnswerFn_bind, ih, eval_tweakableHash, th]

theorem eval_spineComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (secrets : Secrets) (steps : Nat) :
    evalWithAnswerFn g (spineComp parameter lay tree secrets steps) =
      spineVal g parameter lay tree secrets steps := by
  induction steps with
  | zero => exact eval_nodeComp g parameter lay tree secrets _ _
  | succ steps ih =>
      rw [spineComp, spineVal]
      simp only [evalWithAnswerFn_bind, ih]
      simp [th]

theorem eval_rootComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (secrets : Secrets) :
    evalWithAnswerFn g (rootComp parameter secrets) = rootVal g parameter secrets :=
  eval_spineComp g parameter topLayer rootTree secrets _

theorem only_leafComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (secrets : Secrets) : Only (leafComp parameter lay tree leaf secrets) :=
  Only.bind (Only.sequenceFin _ fun _ => Only.chainWalk _ _ _ _ _ _ _ _)
    (fun _ => Only.leafHash _ _ _ _ _)

theorem only_nodeComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (secrets : Secrets) (level nodeIdx : Nat) : Only (nodeComp parameter lay tree secrets level nodeIdx) := by
  induction level generalizing nodeIdx with
  | zero => exact only_leafComp _ _ _ _ _
  | succ level ih =>
      rw [nodeComp]
      exact Only.bind (ih _) fun _ => Only.bind (ih _) fun _ =>
        Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)

theorem only_spineComp (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) (steps : Nat) :
    Only (spineComp parameter lay tree secrets steps) := by
  induction steps with
  | zero => exact only_nodeComp _ _ _ _ _ _
  | succ steps ih =>
      rw [spineComp]
      refine Only.bind ih fun _ => ?_
      exact Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)

theorem only_rootComp (parameter : PublicParameter) (secrets : Secrets) :
    Only (rootComp parameter secrets) :=
  only_spineComp _ _ _ _ _

/-! ### Fixed answers -/

theorem fixedRom_liftHash (g : QueryImpl HashSpec Id) {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ (fixedRom g) (liftM oa : OracleComp OracleWorld α) =
      pure (evalWithAnswerFn g oa) := by
  induction oa using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [liftM_bind]
      change simulateQ (fixedRom g) (liftM (OracleWorld.query (.inr input)) >>= fun answer =>
        (liftM (next answer) : OracleComp OracleWorld α)) = _
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [fixedRom, pure_bind, ih]
      rw [evalWithAnswerFn_bind,
        show evalWithAnswerFn g (liftM (HashSpec.query input)) = g input
          from simulateQ_spec_query g input]

theorem fixedRom_liftProb (g : HashInput → HashOutput) {α : Type} (p : ProbComp α) :
    simulateQ (fixedRom g) (liftM p : OracleComp OracleWorld α) = p := by
  induction p using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [liftM_bind]
      change simulateQ (fixedRom g) (liftM (OracleWorld.query (.inl input)) >>= fun answer =>
        (liftM (next answer) : OracleComp OracleWorld α)) = _
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [fixedRom, ih]

/-- One fresh table of secrets and a fixed one, both rooted, and whether the roots agree. -/
noncomputable def collComp (parameter : PublicParameter)
    (secrets : Secrets) : OracleComp OracleWorld Bool := do
  let v ← (liftM ($ᵗ Outputs : ProbComp Outputs) : OracleComp OracleWorld Outputs)
  let a ← (liftM (rootComp parameter (secretsOfOutputs v)) : OracleComp OracleWorld Digest)
  let b ← (liftM (rootComp parameter secrets) : OracleComp OracleWorld Digest)
  pure (decide (a = b))

theorem fixedRom_collComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (secrets : Secrets) :
    simulateQ (fixedRom g) (collComp parameter secrets) =
      (fun v => decide (rootVal g parameter (secretsOfOutputs v) =
        rootVal g parameter secrets)) <$> ($ᵗ Outputs : ProbComp Outputs) := by
  simp only [collComp, simulateQ_bind, simulateQ_pure, fixedRom_liftHash, fixedRom_liftProb,
    pure_bind, eval_rootComp]
  rw [bind_pure_comp]

theorem onlyW_collComp (parameter : PublicParameter)
    (secrets : Secrets) : OnlyW (collComp parameter secrets) :=
  OnlyW.bind (OnlyW.liftProb _) fun _ => OnlyW.bind (OnlyW.liftHash (only_rootComp _ _))
    fun _ => OnlyW.bind (OnlyW.liftHash (only_rootComp _ _)) fun _ => OnlyW.pure' _

theorem fixedRom_collComp_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (secrets : Secrets) :
    simulateQ (fixedRom g) (collComp parameter secrets) =
      simulateQ (fixedRom g') (collComp parameter secrets) := by
  rw [fixedRom_collComp, fixedRom_collComp]
  simp only [rootVal_congr h]

/-! ### The public root, and the transfer -/

/-- The material's secrets: its value of every secret. -/
noncomputable def materialSecrets (material : Material) : Secrets := material.2

theorem tweak_not_seedHit (seed : MasterSeed) (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : ¬SeedGuess.SeedHit (tweakableHashInput parameter domain payload) seed := by
  rintro (⟨parameter', domain', heq⟩ | ⟨domain', heq⟩)
  · exact keygenInput_ne_hashInput _ _ _ _ _ _ heq
  · have := congrArg List.length heq
    rw [seedHashInput_length, tweakableHashInput_length'] at this
    have := hashBytes_eq
    omega

noncomputable local instance transferLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

/-- The public root of the graph view is the root of the material's secrets. -/
theorem honest_root (material : Material) (answers : CanonicalGraphLabels) (table : Eager.Table)
    (seed : MasterSeed) (prf : HashOutput) (steps : Message → Randomness) :
    (publicData (labelsOf material answers) steps).root =
      rootVal (graphFn material answers table) (SeedModel.parameter material)
        (materialSecrets material) := by
  let : ShakeTable := materialTable material
  have hagree := materialTable_agreement material seed
  have hdata := GraphView.publicData_correct _ _ _ _
    (sample_consistent material seed prf answers table hagree)
    (sample_boundary material seed prf answers table hagree) steps
  rw [hdata.root, eval_treeRoot]
  have htrunc : ∀ position, truncateHash (secretsOf (sampleFn material seed prf answers table)
      ShakeTable.fn (SeedModel.parameter material) seed position) =
      truncateHash (materialSecrets material position) := by
    rintro (⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level)
    · rw [secretsOf, truncateHash_widen]
      exact hagree.1 lay tree leaf chain
    · rw [secretsOf, truncateHash_widen]
      exact hagree.2 index κ leaf
    · have h := (sample_agreement material seed prf answers table hagree).2.1 level
      simp only [derivationInput, derivationDomain] at h
      simp only [secretsOf, materialSecrets, h, derivedOutput]
  rw [rootVal_congr_truncate _ _ htrunc]
  refine rootVal_congr (fun domain payload => ?_) _
  exact sampleFn_agree material seed prf answers table _ (tweak_not_seedHit _ _ _ _)

/-- The root collision under the graph view is the root collision under a uniform table. -/
theorem transfer (material : Material) (seed : MasterSeed) (prf : HashOutput) :
    (do
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
      simulateQ (fixedRom (graphFn material answers table))
        (collComp (SeedModel.parameter material)
          (materialSecrets material))) =ᵈ
      (do
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        simulateQ (fixedRom (answersOf table))
          (collComp (SeedModel.parameter material)
            (materialSecrets material))) := by
  set comp := collComp (SeedModel.parameter material)
    (materialSecrets material)
  have hprepared : ((simulateQ romImpl comp).run' (programCache ∅ seed material prf)) =ᵈ
      (do
        let answers ← $ᵗ CanonicalGraphLabels
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        simulateQ (fixedRom (extend (preparedCache material seed prf answers) table)) comp) := by
    refine (evalDist_graph_continuation (SeedModel.parameter material)
      (GraphCorrectness.materialOts material) (GraphCorrectness.materialFts material) _
      (PrunedGraph.active)
      (PrunedGraph.initialLabels
        (GraphCorrectness.materialSurrogates material))
      _ (material_freshStructural (SeedModel.parameter material) seed material prf)).trans ?_
    refine EvalDistEq.bind_right _ (fun answers => ?_)
    exact evalDist_romImpl_eq_table _ (onlyW_collComp _ _) _
  have hplain : ((simulateQ romImpl comp).run' (programCache ∅ seed material prf)) =ᵈ
      (do
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        simulateQ (fixedRom (extend (programCache ∅ seed material prf) table)) comp) :=
    evalDist_romImpl_eq_table _ (onlyW_collComp _ _) _
  calc _ =ᵈ (do
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          simulateQ (fixedRom (extend (preparedCache material seed prf answers) table)) comp :
            ProbComp Bool) := by
        refine EvalDistEq.bind_right _ fun answers => EvalDistEq.bind_right _ fun table => ?_
        rw [fixedRom_collComp_congr (g' := extend (preparedCache material seed prf answers) table)
          (fun domain payload => (sampleFn_agree material seed prf answers table _
            (tweak_not_seedHit _ _ _ _)).symm)]
    _ =ᵈ _ := hprepared.symm.trans hplain
    _ =ᵈ _ := by
        refine EvalDistEq.bind_right _ fun table => ?_
        rw [fixedRom_collComp_congr (g' := answersOf table) (fun domain payload => ?_)]
        simp only [answersOf, extend]
        rw [programCache_verifier]

/-! ### The bound -/

theorem probEvent_collComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (secrets : Secrets) :
    Pr{let x ← simulateQ (fixedRom g) (collComp parameter secrets)}[x = true] =
      Pr{let v ← ($ᵗ Outputs : ProbComp Outputs)}[rootVal g parameter (secretsOfOutputs v) =
        rootVal g parameter secrets] := by
  rw [fixedRom_collComp, prEvent_map]
  exact prEvent_congr _ _ _ fun v => by simp

/-- Averaging the collision with a fixed table of secrets over that table is the collision of
`Collision.sample`. -/
theorem tsum_sample (parameter : PublicParameter) :
    ∑' w, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = w] *
        Pr{let x ← (do
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (table, v))}[rootVal (answersOf x.1) parameter (secretsOfOutputs x.2) =
            rootVal (answersOf x.1) parameter (secretsOfOutputs w)] =
      Pr{let x ← Collision.sample}[rootVal (answersOf x.1) parameter (secretsOfOutputs x.2.1) =
          rootVal (answersOf x.1) parameter (secretsOfOutputs x.2.2)] := by
  have hswap : Collision.sample =ᵈ (do
      let w ← ($ᵗ Outputs : ProbComp Outputs)
      let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
      let v ← ($ᵗ Outputs : ProbComp Outputs)
      pure (table, v, w)) := by
    unfold Collision.sample
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun w => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hswap.prEvent_eq, OracleComp.prEvent_bind_eq_tsum]
  refine tsum_congr fun w => ?_
  congr 1
  have hmap : (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
      ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
        (pure (table, v, w) : ProbComp (Eager.Table × Outputs × Outputs))) =
      (fun x : Eager.Table × Outputs => (x.1, x.2, w)) <$>
        (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
          ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (table, v) : ProbComp (Eager.Table × Outputs))) := by
    simp [map_bind]
  rw [hmap, prEvent_map]

theorem tsum_mul_le {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) : ∑' x, Pr{let y ← mx}[y = x] * c ≤ c := by
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)

theorem tsum_mul_le_of {α : Type} (mx : ProbComp α) (g : α → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ x, g x ≤ c) :
    ∑' x, Pr{let y ← mx}[y = x] * g x ≤ c :=
  (tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)).trans (tsum_mul_le mx c)

/-- For fixed material, the root collision under the graph view is the root collision under a uniform
table. -/
theorem probEvent_root_material (steps : Message → Randomness) (material : Material) :
    Pr{let x ← (do
        let answers ← $ᵗ CanonicalGraphLabels
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        let v ← ($ᵗ Outputs : ProbComp Outputs)
        pure (answers, table, v) : ProbComp (CanonicalGraphLabels × Eager.Table × Outputs))}[
        rootVal (graphFn material x.1 x.2.1) (SeedModel.parameter material)
          (secretsOfOutputs x.2.2) = (publicData (labelsOf material x.1) steps).root] =
      Pr{let x ← (do
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        let v ← ($ᵗ Outputs : ProbComp Outputs)
        pure (table, v) : ProbComp (Eager.Table × Outputs))}[
        rootVal (answersOf x.1) (SeedModel.parameter material) (secretsOfOutputs x.2) =
          rootVal (answersOf x.1) (SeedModel.parameter material)
            (materialSecrets material)] := by
  have h' := (transfer material 0 0).prEvent_eq (· = true)
  simp only [OracleComp.prEvent_bind_eq_tsum, probEvent_collComp] at h'
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
  calc _ = ∑' answers, Pr{let x ← ($ᵗ CanonicalGraphLabels : ProbComp _)}[x = answers] *
        ∑' table, Pr{let x ← ($ᵗ Eager.Table : ProbComp Eager.Table)}[x = table] *
          Pr{let v ← ($ᵗ Outputs : ProbComp Outputs)}[rootVal (graphFn material answers table)
              (SeedModel.parameter material) (secretsOfOutputs v) =
            rootVal (graphFn material answers table) (SeedModel.parameter material)
              (materialSecrets material)] := by
        refine tsum_congr fun answers => ?_
        congr 1
        rw [OracleComp.prEvent_bind_eq_tsum]
        refine tsum_congr fun table => ?_
        congr 1
        rw [show (($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (answers, table, v) : ProbComp (CanonicalGraphLabels × Eager.Table × Outputs))) =
            (fun v => (answers, table, v)) <$> ($ᵗ Outputs : ProbComp Outputs) by
          rw [bind_pure_comp], prEvent_map]
        refine prEvent_congr _ _ _ fun v => ?_
        rw [honest_root material answers table 0 0 steps]
    _ = _ := h'
    _ = _ := by
        refine tsum_congr fun table => ?_
        congr 1
        rw [show (($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (table, v) : ProbComp (Eager.Table × Outputs))) =
            (fun v => (table, v)) <$> ($ᵗ Outputs : ProbComp Outputs) by
          rw [bind_pure_comp], prEvent_map]

set_option maxHeartbeats 1000000 in
/-- **The root bound.** Averaged over the material, the labels and the table, uniform secrets give
the public root with probability at most `(h_top + 2^w + 1) / 2^D`. -/
theorem probEvent_root_le (steps : Message → Randomness) :
    Pr{let x ← (do
        let material ← sampleMaterial
        let answers ← $ᵗ CanonicalGraphLabels
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        let v ← ($ᵗ Outputs : ProbComp Outputs)
        pure (material, answers, table, v))}[rootVal (graphFn x.1 x.2.1 x.2.2.1)
          (SeedModel.parameter x.1) (secretsOfOutputs x.2.2.2) =
          (publicData (labelsOf x.1 x.2.1) steps).root] ≤
      ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps := by
  set bound := ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps
  rw [OracleComp.prEvent_bind_eq_tsum]
  have hmaterial : ∀ material : Material,
      Pr{let x ← (do
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (material, answers, table, v) :
            ProbComp (Material × CanonicalGraphLabels × Eager.Table × Outputs))}[
          rootVal (graphFn x.1 x.2.1 x.2.2.1) (SeedModel.parameter x.1)
            (secretsOfOutputs x.2.2.2) = (publicData (labelsOf x.1 x.2.1) steps).root] =
        Pr{let x ← (do
            let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
            let v ← ($ᵗ Outputs : ProbComp Outputs)
            pure (table, v) : ProbComp (Eager.Table × Outputs))}[
            rootVal (answersOf x.1) (SeedModel.parameter material) (secretsOfOutputs x.2) =
              rootVal (answersOf x.1) (SeedModel.parameter material)
                (materialSecrets material)] := by
    intro material
    rw [← probEvent_root_material steps material]
    have hmap : (($ᵗ CanonicalGraphLabels) >>= fun answers =>
        ($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
          ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (material, answers, table, v) :
              ProbComp (Material × CanonicalGraphLabels × Eager.Table × Outputs))) =
        (fun x : CanonicalGraphLabels × Eager.Table × Outputs => (material, x.1, x.2.1, x.2.2)) <$>
          (do
            let answers ← $ᵗ CanonicalGraphLabels
            let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
            let v ← ($ᵗ Outputs : ProbComp Outputs)
            pure (answers, table, v) : ProbComp (CanonicalGraphLabels × Eager.Table × Outputs)) := by
      simp [map_bind]
    rw [hmap, prEvent_map]
  simp only [hmaterial]
  unfold sampleMaterial
  rw [OracleComp.tsum_prEvent_bind_mul]
  refine tsum_mul_le_of _ _ _ fun keyOutput => ?_
  rw [OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleComp.tsum_prEvent_pure_mul]
  calc _ = ∑' w, Pr{let x ← ($ᵗ Outputs : ProbComp Outputs)}[x = w] *
          Pr{let x ← (do
            let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
            let v ← ($ᵗ Outputs : ProbComp Outputs)
            pure (table, v) : ProbComp (Eager.Table × Outputs))}[
            rootVal (answersOf x.1) (truncateHash keyOutput) (secretsOfOutputs x.2) =
              rootVal (answersOf x.1) (truncateHash keyOutput) (secretsOfOutputs w)] := by
        simp only [SeedModel.parameter, materialSecrets, secretsOfOutputs]
    _ ≤ _ := by
        rw [tsum_sample (truncateHash keyOutput)]
        exact probEvent_root_collision (truncateHash keyOutput)

end leanSphincs.SeedGame.Transfer
