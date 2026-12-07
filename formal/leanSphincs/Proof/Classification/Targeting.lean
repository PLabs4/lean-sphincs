module

public import leanSphincs.Proof.Classification.Win
public import leanSphincs.Proof.ScanSigner.FairShare

@[expose] public section

/-! Hit inclusion: the sample's fixed targets, read as a `Targeting` of the saturation potential.
Row addresses (chain steps and FORS leaves) target their output coordinate; every other address
keeps a target that does not depend on the hidden table. Prepared cache entries never hit, so a
cached target hit of the win implication, or a correct recorded guess, is a `Hit` for every
state that keeps the prepared cache and every table that agrees with its exposed coordinates. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open Concrete Completeness _root_.leanSphincs.Security.Graph GraphCorrectness TargetAssignment HiddenGraph Assembly SeedModel Reduce Eager

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable


/-! ### Row addresses of tweak fields -/

theorem address_position_injective {left right : Address} (h : left.position = right.position) :
    left = right := by
  cases left <;> cases right <;> simp_all [Address.position]

theorem address_fields_injective {left right : Address}
    (h : hashDomainFields left.position.domain = hashDomainFields right.position.domain) : left = right :=
  address_position_injective (Position.domain_injective
    (hashFields_injective (Position.domain_inRange _) (Position.domain_inRange _) h))

/-- The row address hashed at these tweak fields, if any. -/
noncomputable def rowAt (fields : TweakFields) : Option Address :=
  if h : ∃ address : Address, hashDomainFields address.position.domain = fields then some h.choose
  else none

theorem rowAt_some_iff (fields : TweakFields) (address : Address) :
    rowAt fields = some address ↔ hashDomainFields address.position.domain = fields := by
  unfold rowAt
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro ha; exact address_fields_injective (h.choose_spec.trans ha.symm)
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro ha; exact (h ⟨address, ha⟩).elim

theorem rowAt_address (address : Address) :
    rowAt (hashDomainFields address.position.domain) = some address :=
  (rowAt_some_iff _ _).2 rfl

theorem not_row_of_rowAt_none (fields : TweakFields) (position : Position)
    (hp : positionAt fields = some position) (hnone : rowAt fields = none) : ¬IsRowPosition position := by
  intro hrow
  have hfields := (positionAt_some_iff fields position).1 hp
  cases position with
  | chain lay tree leaf chainIdx step =>
      have h := rowAt_address (.chain lay tree leaf chainIdx step)
      rw [show (Address.chain lay tree leaf chainIdx step).position = .chain lay tree leaf chainIdx step from rfl,
        hfields, hnone] at h
      cases h
  | fleaf index κ leaf =>
      have h := rowAt_address (.fleaf index κ leaf)
      rw [show (Address.fleaf index κ leaf).position = .fleaf index κ leaf from rfl,
        hfields, hnone] at h
      cases h
  | _ => exact hrow.elim

theorem output_ne_input (address : Address) : address.outputCoordinate ≠ address.inputCoordinate := by
  cases address <;> simp [Address.outputCoordinate, Address.inputCoordinate]

/-! ### Message-digest inputs carry no target -/

theorem parse_msg_none (parameter : PublicParameter) (active : Address → Prop) (input : HashInput)
    (h : ForsSigner.IsMsgInput input) : HiddenGraph.parse parameter active input = none := by
  obtain ⟨parameter', root, message, randomness, rfl⟩ := h
  exact parse_digest_none _ _ _ _ _ _

/-! ### Non-row targets do not depend on the hidden table -/

section Agree

variable (keyOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)

theorem surrogates_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate coordinate →
      lows coordinate = lows' coordinate) :
    materialSurrogates (splitMaterial keyOutput highs remaining lows) =
      materialSurrogates (splitMaterial keyOutput highs remaining lows') := by
  funext level
  exact congrArg truncateHash (assemble_agree highs remaining lows lows' hagree _
    (cellKnown_surrogate level))

theorem struct_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate coordinate →
      lows coordinate = lows' coordinate)
    (position : Position) (hrow : ¬IsRowPosition position) :
    canonicalGraphInput (truncateHash keyOutput)
        (materialOts (splitMaterial keyOutput highs remaining lows))
        (materialFts (splitMaterial keyOutput highs remaining lows)) position
        (labelsOf (splitMaterial keyOutput highs remaining lows) (splitAnswers highs remaining lows)) =
      canonicalGraphInput (truncateHash keyOutput)
        (materialOts (splitMaterial keyOutput highs remaining lows'))
        (materialFts (splitMaterial keyOutput highs remaining lows')) position
        (labelsOf (splitMaterial keyOutput highs remaining lows') (splitAnswers highs remaining lows')) ∧
    labelsOf (splitMaterial keyOutput highs remaining lows) (splitAnswers highs remaining lows) position =
      labelsOf (splitMaterial keyOutput highs remaining lows') (splitAnswers highs remaining lows')
        position := by
  refine ⟨canonicalGraphInput_struct _ _ _ _ _ _ _ _ hrow fun child hchild => ?_, ?_⟩
  · exact labelsOf_agree keyOutput highs remaining lows lows' hagree child
      (cellKnown_children position hrow child hchild)
  · exact labelsOf_agree keyOutput highs remaining lows lows' hagree position
      (cellKnown_struct position hrow)

end Agree

section Targeting

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs)

theorem mix_agree_mix (table table' : HiddenGraph.Table) :
    ∀ coordinate, KnownCoordinate coordinate →
      mix fixed table coordinate =
        mix fixed table' coordinate :=
  fun coordinate h => (mix_known fixed table coordinate h).trans (mix_known fixed table' coordinate h).symm

/-- Away from row addresses, the sample's targets are the same for every hidden table. -/
theorem compTable_nonrow (table table' : HiddenGraph.Table) (results : OtsKey → Option (Counter × Encoding))
    (fields : TweakFields) (hrow : rowAt fields = none) :
    compTable keyOutput fixed highs remaining table results fields =
      compTable keyOutput fixed highs remaining table' results fields := by
  have hagree := mix_agree_mix fixed table table'
  unfold compTable
  cases hp : positionAt fields with
  | none => rfl
  | some position =>
      dsimp only
      have hnot := not_row_of_rowAt_none fields position hp hrow
      obtain ⟨hinput, hlabel⟩ := struct_agree keyOutput highs remaining _ _ hagree position hnot
      have hsur := surrogates_agree keyOutput highs remaining _ _ hagree
      unfold materialT answersT
      simp only [referenceTable, hp]
      rw [hinput, hlabel, hsur]

/-- The kind of a target at given tweak fields: the output coordinate of a row address, or the
table-independent target of every other address. -/
noncomputable def kindAt (results : OtsKey → Option (Counter × Encoding)) (fields : TweakFields) :
    HiddenDebt.TargetKind Coordinate :=
  (rowAt fields).elim
    ((compTable keyOutput fixed highs remaining fixed results fields).elim .none
      fun entry => .fixed entry.value)
    fun address => .hidden address.outputCoordinate

/-- The target kind of an input, read from its tweak fields. -/
noncomputable def sampleKind (results : OtsKey → Option (Counter × Encoding)) (input : HashInput) :
    HiddenDebt.TargetKind Coordinate :=
  (parseFields (truncateHash keyOutput) input).elim .none
    (kindAt keyOutput fixed highs remaining results)

/-- The targeting of one sample and preparation. -/
noncomputable def sampleTargeting (results : OtsKey → Option (Counter × Encoding)) :
    HiddenDebt.Targeting HashInput HashOutput Coordinate where
  trunc := truncateHash
  kind := sampleKind keyOutput fixed highs remaining results
  digest := ForsSigner.IsMsgInput

theorem sampleTargeting_kind_eq (results : OtsKey → Option (Counter × Encoding)) :
    (sampleTargeting keyOutput fixed highs remaining results).kind =
      sampleKind keyOutput fixed highs remaining results := rfl

theorem sampleTargeting_kind (results : OtsKey → Option (Counter × Encoding)) (input : HashInput)
    (fields : TweakFields) (hf : parseFields (truncateHash keyOutput) input = some fields) :
    (sampleTargeting keyOutput fixed highs remaining results).kind input =
      kindAt keyOutput fixed highs remaining results fields := by
  rw [sampleTargeting_kind_eq]
  unfold sampleKind
  rw [hf]
  exact Option.elim_some _ _ _

theorem kindAt_row (results : OtsKey → Option (Counter × Encoding)) (fields : TweakFields) (address : Address)
    (hr : rowAt fields = some address) :
    kindAt keyOutput fixed highs remaining results fields = .hidden address.outputCoordinate := by
  unfold kindAt
  rw [hr]
  exact Option.elim_some _ _ _

theorem kindAt_nonrow (results : OtsKey → Option (Counter × Encoding)) (fields : TweakFields)
    (hr : rowAt fields = none) :
    kindAt keyOutput fixed highs remaining results fields =
      (compTable keyOutput fixed highs remaining fixed results fields).elim .none
        fun entry => .fixed entry.value := by
  unfold kindAt
  rw [hr]
  exact Option.elim_none _ _

theorem sampleTargeting_msg (results : OtsKey → Option (Counter × Encoding)) (input : HashInput)
    (h : ForsSigner.IsMsgInput input) :
    (sampleTargeting keyOutput fixed highs remaining results).kind input = .none := by
  obtain ⟨parameter', root, message, randomness, rfl⟩ := h
  rw [sampleTargeting_kind_eq]
  unfold sampleKind
  rw [parseFields_digest]
  exact Option.elim_none _ _

theorem sampleTargeting_compatible (results : OtsKey → Option (Counter × Encoding)) :
    HiddenDebt.Compatible (sampleTargeting keyOutput fixed highs remaining results)
      (sampleModel keyOutput highs) where
  row := by
    intro bytes query hparse
    rw [sampleModel_parse] at hparse
    rw [sampleModel_incoming]
    obtain ⟨rfl, -⟩ := (parse_some_iff _ _ bytes query).1 hparse
    have hf : parseFields (truncateHash keyOutput) (HiddenGraph.input (truncateHash keyOutput) query) =
        some (hashDomainFields query.1.position.domain) :=
      parseFields_tweakable _ _ _ (by rw [bytesLE_length]; omega)
    rw [sampleTargeting_kind keyOutput fixed highs remaining results _ _ hf,
      kindAt_row keyOutput fixed highs remaining results _ query.1 (rowAt_address query.1)]
    intro heq
    exact output_ne_input query.1 (HiddenDebt.TargetKind.hidden.inj heq)
  digestKind := fun bytes h => sampleTargeting_msg keyOutput fixed highs remaining results bytes h
  digestParse := fun bytes h => by
    rw [sampleModel_parse]
    exact parse_msg_none _ _ bytes h

theorem boundary_row (surrogates : Fin maxLayerHeight → Digest) (address : Address) :
    PrunedGraph.boundary surrogates address.position = none := by
  cases address <;> rfl

/-- Every target of the sample is the fixed target of its kind, or the table value of its hidden
coordinate. -/
theorem target_kind (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table)
    (results : OtsKey → Option (Counter × Encoding)) (input : HashInput) (value : Digest)
    (hmem : value ∈ targets (truncateHash keyOutput)
      (compTable keyOutput fixed highs remaining table results) input) :
    (sampleTargeting keyOutput fixed highs remaining results).kind input = .fixed value ∨
      ∃ coordinate, (sampleTargeting keyOutput fixed highs remaining results).kind input =
        .hidden coordinate ∧ value = table coordinate := by
  unfold targets at hmem
  cases hf : parseFields (truncateHash keyOutput) input with
  | none =>
      rw [hf] at hmem
      exact absurd hmem (Finset.notMem_empty _)
  | some fields =>
      rw [hf] at hmem
      dsimp only at hmem
      cases he : compTable keyOutput fixed highs remaining table results fields with
      | none =>
          rw [he] at hmem
          exact absurd hmem (Finset.notMem_empty _)
      | some entry =>
          rw [he] at hmem
          dsimp only at hmem
          have hvalue : value = entry.value := by
            split_ifs at hmem
            · exact absurd hmem (Finset.notMem_empty _)
            · exact Finset.mem_singleton.1 hmem
          subst hvalue
          rw [sampleTargeting_kind keyOutput fixed highs remaining results input fields hf]
          cases hr : rowAt fields with
          | none =>
              left
              rw [kindAt_nonrow keyOutput fixed highs remaining results fields hr,
                ← compTable_nonrow keyOutput fixed highs remaining table fixed results fields hr, he]
              exact Option.elim_some _ _ _
          | some address =>
              right
              refine ⟨address.outputCoordinate, kindAt_row keyOutput fixed highs remaining results fields
                address hr, ?_⟩
              have hfields := (rowAt_some_iff fields address).1 hr
              subst hfields
              by_cases hactive : PrunedGraph.active address.position
              · have hentry : compTable keyOutput fixed highs remaining table results
                    (hashDomainFields address.position.domain) =
                    some ⟨some (canonicalGraphInput (truncateHash keyOutput)
                        (materialOts (materialT keyOutput fixed highs remaining table))
                        (materialFts (materialT keyOutput fixed highs remaining table)) address.position
                        (labelsOf (materialT keyOutput fixed highs remaining table)
                          (answersT fixed highs remaining table))),
                      truncateHash (labelsOf (materialT keyOutput fixed highs remaining table)
                        (answersT fixed highs remaining table) address.position)⟩ := by
                  simp only [compTable, (positionAt_some_iff _ address.position).2 rfl]
                  exact referenceTable_active _ _ _ _ _ _ address.position hactive
                rw [hentry, Option.some.injEq] at he
                subst he
                have hc := congrFun (graphCoordinates_T keyOutput fixed highs remaining table htable)
                  address.outputCoordinate
                unfold graphCoordinates at hc
                rw [coordinates_outgoing] at hc
                exact hc
              · exfalso
                have hnone : compTable keyOutput fixed highs remaining table results
                    (hashDomainFields address.position.domain) = none := by
                  simp only [compTable, (positionAt_some_iff _ address.position).2 rfl]
                  unfold referenceTable
                  rw [(positionAt_some_iff _ address.position).2 rfl]
                  dsimp only
                  rw [ite_eq_right hactive, boundary_row]
                  exact Option.map_none _
                rw [hnone] at he
                cases he

end Targeting

/-! ### The prepared cache never hits -/

theorem queriedInputs_sequenceFin_mem {α : Type} (f : QueryImpl HashSpec Id) :
    ∀ {n : Nat} (computation : Fin n → OracleComp HashSpec α) {input : HashInput},
      input ∈ queriedInputs f (Concrete.sequenceFin computation) →
        ∃ index, input ∈ queriedInputs f (computation index)
  | 0, computation, input, h => by
      rw [Concrete.sequenceFin, queriedInputs_pure] at h
      exact absurd h List.not_mem_nil
  | n + 1, computation, input, h => by
      rw [Concrete.sequenceFin, queriedInputs_bind, List.mem_append] at h
      rcases h with h0 | hrest
      · exact ⟨0, h0⟩
      · rw [queriedInputs_bind, queriedInputs_pure, List.append_nil] at hrest
        obtain ⟨index, hindex⟩ := queriedInputs_sequenceFin_mem f (fun index : Fin n => computation index.succ) hrest
        exact ⟨index.succ, hindex⟩

/-- **Preparation-cache cleanliness.** No prepared entry hits the sample's targets, whatever the
hidden table: a canonical input is exempt from its target, and a rejected encoding trial is no hit
(`CacheMatch.Rejected`). -/
theorem prepared_clean (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (table : HiddenGraph.Table) (input : HashInput) (answer : HashOutput)
    (hcache : prepared.2 input = some answer) (haccepted : ¬CacheMatch.Rejected input answer) :
    truncateHash answer ∉ targets (truncateHash keyOutput)
      (compTable keyOutput fixed highs remaining table prepared.1) input := by
  obtain ⟨f, hf⟩ := QueryCache.exists_agreesWithFn prepared.2
  have hsearch := (preparation_support _ _ _ prepared hprepared f hf).2
  rcases Graph.hash_cache_origin _ _ prepared.1 prepared.2 hprepared f hf input answer hcache with
    hstruct | hquery
  · -- a structural canonical input, exempt from its own target
    have hagree : ∀ coordinate, KnownCoordinate coordinate →
        mix fixed table coordinate = fixed coordinate :=
      fun coordinate h => mix_known fixed table coordinate h
    obtain ⟨position, hmem, rfl⟩ : ∃ position ∈ graphOrder (structActive),
        input = canonicalGraphInput (truncateHash keyOutput)
          (materialOts (splitMaterial keyOutput highs remaining fixed))
          (materialFts (splitMaterial keyOutput highs remaining fixed)) position
          (labelsOf (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed)) := by
      by_contra hno
      push Not at hno
      have hnone := programGraphCache_empty_none (truncateHash keyOutput)
        (materialOts (splitMaterial keyOutput highs remaining fixed))
        (materialFts (splitMaterial keyOutput highs remaining fixed))
        (labelsOf (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed))
        _ input hno
      unfold structCache at hstruct
      simp only [splitMaterial_parameter] at hstruct; rw [hnone] at hstruct
      cases hstruct
    obtain ⟨hactive, hrow⟩ := (mem_graphOrder _ _).mp hmem
    obtain ⟨hinput, -⟩ := struct_agree keyOutput highs remaining _ _ hagree position hrow
    have hentry : compTable keyOutput fixed highs remaining table prepared.1
        (hashDomainFields position.domain) =
        some ⟨some (canonicalGraphInput (truncateHash keyOutput)
            (materialOts (materialT keyOutput fixed highs remaining table))
            (materialFts (materialT keyOutput fixed highs remaining table)) position
            (labelsOf (materialT keyOutput fixed highs remaining table)
              (answersT fixed highs remaining table))),
          truncateHash (labelsOf (materialT keyOutput fixed highs remaining table)
            (answersT fixed highs remaining table) position)⟩ := by
      simp only [compTable, (positionAt_some_iff _ position).2 rfl]
      exact referenceTable_active _ _ _ _ _ _ position hactive
    have hempty : targets (truncateHash keyOutput)
        (compTable keyOutput fixed highs remaining table prepared.1)
        (canonicalGraphInput (truncateHash keyOutput)
          (materialOts (splitMaterial keyOutput highs remaining fixed))
          (materialFts (splitMaterial keyOutput highs remaining fixed)) position
          (labelsOf (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed))) =
        ∅ :=
      canonical_input_excluded _ _ _ (hashDomainFields position.domain) _
        ⟨_, Graph.canonicalPayload_ne _ _ _ _, rfl⟩ hentry
        (congrArg some hinput)
    rw [hempty]
    exact Finset.notMem_empty _
  · -- an encoding search query: rejected, or the exempt successful trial
    have hquery' : input ∈ queriedInputs f (Concrete.sequenceFin fun lay : Layer =>
        Concrete.sequenceFin fun tree : TreeIndex => Concrete.sequenceFin fun leaf : LeafIndex =>
          ReferenceChoice.search (truncateHash keyOutput) lay tree leaf
            (keyMessages (sampleData keyOutput fixed highs remaining) (lay, tree, leaf))
            encodingAttemptLimit 0) := by
      unfold searchAll at hquery
      rw [queriedInputs_bind, queriedInputs_pure, List.append_nil] at hquery
      exact hquery
    obtain ⟨lay, h1⟩ := queriedInputs_sequenceFin_mem f _ hquery'
    obtain ⟨tree, h2⟩ := queriedInputs_sequenceFin_mem f _ h1
    obtain ⟨leaf, hleaf⟩ := queriedInputs_sequenceFin_mem f _ h2
    have hanswer : f input = answer := hf hcache
    rw [← hanswer]
    refine ReferenceChoice.search_targets_empty_or_miss f _ lay tree leaf _ _ ?_ input hleaf
      (by rw [hanswer]; exact haccepted)
    have hsel : ReferenceChoice.selection f (truncateHash keyOutput) lay tree leaf
        (keyMessages (sampleData keyOutput fixed highs remaining) (lay, tree, leaf)) =
          prepared.1 (lay, tree, leaf) := hsearch (lay, tree, leaf)
    have hpos : positionAt (hashDomainFields (.encoding lay tree leaf)) = none :=
      encoding_positionAt (lay, tree, leaf)
    have hat : encodingAt (hashDomainFields (.encoding lay tree leaf)) = some (lay, tree, leaf) :=
      encodingAt_encoding (lay, tree, leaf)
    unfold compTable
    rw [hpos]
    dsimp only
    unfold encTable
    rw [hat, Option.map_some]
    unfold ReferenceChoice.exemptInput ReferenceChoice.target ReferenceChoice.word
    rw [hsel]

/-! ### Hit inclusion -/

theorem hit_of_debt {tg : HiddenDebt.Targeting HashInput HashOutput Coordinate}
    {initial : QueryCache HashSpec} {table : HiddenGraph.Table}
    {state : HiddenDebt.DebtState HashInput HashOutput Coordinate} (hagree : HiddenDebt.Agrees state.known table)
    (coordinate : Coordinate) (h : table coordinate ∈ HiddenDebt.debts tg initial state coordinate) :
    HiddenDebt.Hit tg initial table state := by
  cases hk : state.known coordinate with
  | none => exact Or.inr ⟨coordinate, hk, h⟩
  | some value =>
      have hv : table coordinate = value := hagree coordinate value hk
      exact Or.inl (Or.inr ⟨coordinate, value, hk, hv ▸ h⟩)

/-- **Hit inclusion.** For the sample's targeting, a correct recorded guess or a cached hit of the
sample's fixed targets is a saturation `Hit`, for every state keeping the prepared cache and
agreeing with the table. -/
theorem sampleTargeting_hit (keyOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table)
    (s : HiddenDebt.DebtState HashInput HashOutput HiddenGraph.Coordinate)
    (hprep : HiddenDebt.Prepared prepared.2 s) (hagree : HiddenDebt.Agrees s.known table)
    (hbad : HiddenDebt.CorrectGuess table s ∨
      CacheMatch.Bad (targets (truncateHash keyOutput)
        (compTable keyOutput fixed highs remaining table prepared.1)) s.cache) :
    HiddenDebt.Hit (sampleTargeting keyOutput fixed highs remaining prepared.1) prepared.2 table s := by
  rcases hbad with ⟨guess, hguess, hcorrect⟩ | ⟨input, answer, hcache, hmem, haccepted⟩
  · refine hit_of_debt hagree guess.1 (Or.inl ?_)
    change (guess.1, table guess.1) ∈ s.guesses
    rw [hcorrect]
    exact hguess
  · cases hinit : prepared.2 input with
    | some old =>
        exfalso
        have hsame := hprep input old hinit
        rw [hcache, Option.some.injEq] at hsame
        subst hsame
        exact prepared_clean keyOutput fixed highs remaining prepared hprepared table input answer hinit
          haccepted hmem
    | none =>
        rcases target_kind keyOutput fixed highs remaining table htable prepared.1 input _ hmem with
          hfixed | ⟨coordinate, hhidden, hvalue⟩
        · exact Or.inl (Or.inl ⟨input, answer, _, hcache, hinit, hfixed, rfl⟩)
        · exact hit_of_debt hagree coordinate (Or.inr ⟨input, answer, hcache, hinit, hhidden, hvalue⟩)

set_option linter.unusedVariables false in
/-- **A targeting for the saturation bound** that covers the win implication's cached hits: its
kind map is compatible with the sample's row model, message-digest inputs are untargeted digest
queries, and a correct guess or cached target hit is a saturation `Hit`. -/
theorem exists_targeting (hb : 0 < keptHeight topLayer) (keyOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining)) :
    ∃ tg : HiddenDebt.Targeting HashInput HashOutput HiddenGraph.Coordinate,
      tg.trunc = truncateHash ∧
      HiddenDebt.Compatible tg (sampleModel keyOutput highs) ∧
      (∀ x, ForsSigner.IsMsgInput x → tg.kind x = .none ∧ tg.digest x) ∧
      ∀ (table : HiddenGraph.Table),
        tableExtending (knownOf fixed) table = table →
        ∀ (s : HiddenDebt.DebtState HashInput HashOutput HiddenGraph.Coordinate),
          HiddenDebt.Prepared prepared.2 s → HiddenDebt.Agrees s.known table →
          (HiddenDebt.CorrectGuess table s ∨
            CacheMatch.Bad (targets (truncateHash keyOutput)
              (compTable keyOutput fixed highs remaining table prepared.1)) s.cache) →
          HiddenDebt.Hit tg prepared.2 table s :=
  ⟨sampleTargeting keyOutput fixed highs remaining prepared.1, rfl,
    sampleTargeting_compatible keyOutput fixed highs remaining prepared.1,
    fun x hx => ⟨sampleTargeting_msg keyOutput fixed highs remaining prepared.1 x hx, hx⟩,
    fun table htable s hprep hagree hbad =>
      sampleTargeting_hit keyOutput fixed highs remaining prepared hprepared table htable s hprep hagree hbad⟩

/-- Truncating a uniform hash output is uniform, for any targeting comparing by `truncateHash`. -/
theorem uniformTruncation_of_trunc (tg : HiddenDebt.Targeting HashInput HashOutput HiddenGraph.Coordinate)
    (h : tg.trunc = truncateHash) : HiddenDebt.UniformTruncation tg := by
  unfold HiddenDebt.UniformTruncation
  rw [h]
  exact evalDist_truncateHash_uniform

/-! ### Extending knowledge -/

theorem tableExtending_of_extends (known known' : HiddenReveal.Knowledge Coordinate)
    (h : ∀ coordinate value, known coordinate = some value → known' coordinate = some value)
    (fresh : HiddenGraph.Table) :
    tableExtending known (tableExtending known' fresh) = tableExtending known' fresh := by
  funext coordinate
  cases hk : known coordinate with
  | none => simp [tableExtending, hk]
  | some value => simp [tableExtending, hk, h coordinate value hk]

end leanSphincs.Security.HiddenBridge
