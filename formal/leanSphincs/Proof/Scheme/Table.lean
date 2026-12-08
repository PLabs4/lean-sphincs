module

public import leanSphincs.Proof.Scheme.Bytes

@[expose] public section

/-!
# The one-oracle world of the proofs

The statement (`Proof/Rom/Game.lean`) has two random oracles, Keccak-256 (`HashSpec`) and SHAKE256
(`ShakeSpec`). The proofs work in a world with the Keccak-256 oracle alone (`OracleWorld`), in which
the answers of SHAKE256 are a fixed table (`ShakeTable`): `Reduction/TwoOracles` shows that the game
of the statement is an average, over uniform tables, of games of this world.

In this world a SHAKE256 call of the signer is one Keccak-256 query on the same input, whose answer
is not read, followed by the answer of the table, cut to the bytes that the call reads
(`shakePrefix`, as with the SHAKE256 oracle: `shakeCallOfOracle`). The query keeps what the proofs
count and record: the call costs one hash call, as in the statement, and its input is in the trace of
the run, so that an input that names the seed is seen (`Reduction/UntilSeed`).
-/

open OracleComp OracleSpec

namespace leanSphincs

variable [Params]

/-- Private uniform sampling and the Keccak-256 oracle. Only hash calls count toward the query
budget. -/
abbrev OracleWorld := unifSpec + HashSpec

/-- A table of SHAKE256 answers. -/
class ShakeTable where
  fn : HashInput → ShakeOutput

/-- A SHAKE256 call in the one-oracle world: one Keccak-256 query on its input, whose answer is not
read, then the answer of the table. -/
def tableQuery [ShakeTable] (input : HashInput) : OracleComp HashSpec ShakeOutput := do
  let _ ← (liftM (HashSpec.query input) : OracleComp HashSpec HashOutput)
  pure (ShakeTable.fn input)

instance shakeTableQuery [ShakeTable] : HasQuery ShakeSpec (OracleComp HashSpec) where
  query := tableQuery

/-- A SHAKE256 call of the scheme in the one-oracle world: the prefix it reads of the answer of the
table (`shakeCallOfOracle` over `shakeTableQuery`). -/
abbrev shakeTableCall [ShakeTable] : HasQuery ShakeCallSpec (OracleComp HashSpec) :=
  shakeCallOfOracle

theorem deriveSecrets_table [ShakeTable] (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    (deriveSecrets read parameter domain seed : OracleComp HashSpec ShakeOutput) =
      shakePrefix read <$> tableQuery (keygenHashInput parameter domain seed) := rfl

end leanSphincs
