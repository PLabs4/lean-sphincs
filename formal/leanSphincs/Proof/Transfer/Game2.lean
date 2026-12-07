module

public import leanSphincs.Proof.Transfer.Defs

@[expose] public section

/-!
# A hash query among coins and hashes

`hq t`: the query `t` of the oracles `hs` in a computation with coins and `hs`.

Trimmed from leanVM's `formal/common/Common/Game2.lean`, which also defines the games with direct
calls of the permutation (a hash `H` and a duplex `F`, `rpmGame2`, `realGame2`); they are left out,
as nothing here calls the permutation directly.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace Common

/-- A query of `hs` among coins and `hs`. -/
abbrev hq {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] (t : ι) : OracleComp (unifSpec + hs) (hs.Range t) :=
  hs.query t

end Common
