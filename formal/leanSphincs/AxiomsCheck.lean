import leanSphincs

/-!
A check, not an assumption: this file adds no axiom. It fails to build if a proof is incomplete or relies
on anything beyond Lean's own logic. The `#print axioms` below pin the headline theorems
(`Statements/Security.lean`, `Statements/Costs.lean`, `Statements/Correctness.lean`) to Lean's three
standard axioms, and the last command checks every declaration of every `leanSphincs` module
(`leanSphincs.lean` imports all of them): it fails if one depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, such as the `sorryAx` of `sorry` or the `Lean.ofReduceBool` of
`native_decide`.
-/

/-- info: 'leanSphincs.standardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.standardUsers

/-- info: 'leanSphincs.automatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.automatedUsers

/-- info: 'leanSphincs.costsStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.costsStandardUsers

/-- info: 'leanSphincs.costsAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.costsAutomatedUsers

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.correctness

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless (`leanSphincs).isPrefixOf m do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
