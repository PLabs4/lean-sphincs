module

public import leanSphincs.Proof.Transfer.Defs

@[expose] public section

/-!
# A hash query among coins and hashes

`hq t`: the query `t` of the oracles `hs` in a computation with coins and `hs`.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace leanSphincs.Transfer

open Model

/-- A query of `hs` among coins and `hs`. -/
abbrev hq {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] (t : ι) : OracleComp (unifSpec + hs) (hs.Range t) :=
  hs.query t

end leanSphincs.Transfer
