module

public import leanSphincs.Proof.LazyRun.Expose

@[expose] public section

/-! The two routes of the final bound start from the seed-free win of an internalized adversary
(the deterministic signer reduces to it): the stopped prepared experiment, with or without the
above-word chain values exposed. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open HiddenReveal HiddenCost Eager Short Concrete
open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

set_option maxRecDepth 100000 in
/-- **The seed-free win in the stopped prepared world.** -/
theorem seedFree_le_prep (adversary : Adversary) (q : Nat) (steps : Message → Randomness) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q steps}[Win x] ≤
      Pr{let x ← (do
        let keyOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let prepared ← preparation keyOutput fixed highs remaining
        HiddenOutside.stoppedExperiment (sampleModel keyOutput highs)
          (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining steps))))
          (knownOf fixed) prepared.2)}[(HiddenReveal.StopOr RichWin) x] := by
  refine (seedFree_le_stopped (internalize adversary) q steps Win).trans (le_of_eq ?_)
  refine probEvent_bind_congr₂ _ _ _ _ _ fun keyOutput => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun fixed => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun highs => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun remaining => ?_
  have hshort : OnlyShort (HiddenCost.erase (HiddenCost.trace
      (sampleProgram (internalize adversary) q steps keyOutput fixed highs remaining))) :=
    OnlyC.erase (OnlyC.trace (OnlyC.cap (OnlyC.costGame (truncateHash keyOutput)
      (GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed)) steps) adversary) q))
  unfold outsideFn
  rw [(evalDist_stoppedExperiment_prep (sampleModel keyOutput highs) _ (truncateHash keyOutput)
      (sampleData keyOutput fixed highs remaining) _ hshort _).prEvent_eq]
  refine probEvent_bind_congr₂ _ _ _ _ _ fun prepared => ?_
  rw [probEvent_stopOr_map]
  unfold HiddenOutside.stoppedExperiment
  refine probEvent_bind_congr₂ _ _ _ _ _ fun table => ?_
  have hprog : sampleProgram (internalize adversary) q steps keyOutput fixed highs remaining =
      (fun result => Option.map outcomeWins result.1) <$> richProgram (internalize adversary) q
        (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining steps) :=
    cap_costGame_eq _ _ _ _
  rw [hprog, trace_map, erase_map, outside_stopped_map, probEvent_stopOr_map]
  have hevent : (HiddenReveal.StopOr ((Win ∘ Prod.fst) ∘ fun result :
      ((Option Outcome × List HiddenGraph.Coordinate) × List (Entry HashInput)) × QueryCache HashSpec =>
        ((Option.map outcomeWins result.1.1.1, result.1.2), result.2))) =
      HiddenReveal.StopOr RichWin := by
    funext result
    rcases result with _ | ⟨⟨⟨outcome, reveals⟩, entries⟩, cache⟩
    · rfl
    · rcases outcome with _ | value <;> simp [HiddenReveal.StopOr, Win, RichWin]
  rw [hevent]

set_option maxRecDepth 100000 in
/-- **The seed-free win in the stopped prepared world, with the above-word values exposed.** -/
theorem seedFree_le_exposeP (adversary : Adversary) (q : Nat) (steps : Message → Randomness) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q steps}[Win x] ≤
      Pr{let x ← (do
        let keyOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let prepared ← preparation keyOutput fixed highs remaining
        let known ← exposeR (aboveList prepared.1)
          (knownOf fixed)
        HiddenOutside.stoppedExperiment (sampleModel keyOutput highs)
          (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining steps))))
          known prepared.2)}[(HiddenReveal.StopOr RichWin) x] := by
  refine (seedFree_le_expose (internalize adversary) q steps Win
    (fun keyOutput fixed highs remaining outsideTable =>
      aboveList
        (resultsOf (truncateHash keyOutput) (keyMessages (sampleData keyOutput fixed highs remaining))
          (outsideFn (splitMaterial keyOutput highs remaining fixed)
            (splitAnswers highs remaining fixed) outsideTable)))).trans (le_of_eq ?_)
  refine probEvent_bind_congr₂ _ _ _ _ _ fun keyOutput => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun fixed => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun highs => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun remaining => ?_
  have hshort : OnlyShort (HiddenCost.erase (HiddenCost.trace
      (sampleProgram (internalize adversary) q steps keyOutput fixed highs remaining))) :=
    OnlyC.erase (OnlyC.trace (OnlyC.cap (OnlyC.costGame (truncateHash keyOutput)
      (GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed)) steps) adversary) q))
  unfold outsideFn
  rw [(evalDist_expose_prep (sampleModel keyOutput highs) _ (truncateHash keyOutput)
      (keyMessages (sampleData keyOutput fixed highs remaining))
      (fun key => shortMessage_keyMessage _ _ _ _) _ hshort _
      (aboveList)).prEvent_eq]
  refine probEvent_bind_congr₂ _ _ _ _ _ fun prepared => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun known => ?_
  rw [probEvent_stopOr_map]
  unfold HiddenOutside.stoppedExperiment
  refine probEvent_bind_congr₂ _ _ _ _ _ fun table => ?_
  have hprog : sampleProgram (internalize adversary) q steps keyOutput fixed highs remaining =
      (fun result => Option.map outcomeWins result.1) <$> richProgram (internalize adversary) q
        (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining steps) :=
    cap_costGame_eq _ _ _ _
  rw [hprog, trace_map, erase_map, outside_stopped_map, probEvent_stopOr_map]
  have hevent : (HiddenReveal.StopOr ((Win ∘ Prod.fst) ∘ fun result :
      ((Option Outcome × List HiddenGraph.Coordinate) × List (Entry HashInput)) × QueryCache HashSpec =>
        ((Option.map outcomeWins result.1.1.1, result.1.2), result.2))) =
      HiddenReveal.StopOr RichWin := by
    funext result
    rcases result with _ | ⟨⟨⟨outcome, reveals⟩, entries⟩, cache⟩
    · rfl
    · rcases outcome with _ | value <;> simp [HiddenReveal.StopOr, Win, RichWin]
  rw [hevent]

end leanSphincs.Security.HiddenBridge
