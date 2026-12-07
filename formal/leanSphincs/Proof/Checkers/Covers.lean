module

public import leanSphincs.Proof.Checkers.Options

@[expose] public section

/-! **Checkers: the covers of the large route.** The shape of a cover certificate and the two functions of
the heights that every check of `Checkers/Levels.lean` reads; that module has the checks themselves, with
the digest size as a parameter. Like the other checkers, this module imports no proof of the security
bound, so the kernel checks of the certificates start early and run in parallel with the proofs.
`LargeBudget/Covers.lean` states and proves what these definitions mean; the names and the namespace are the
same. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- A cover entry: budgets `[qa, qb]` and the index of its option. -/
abbrev EntryF := ℕ × ℕ × ℕ

/-- A cover certificate: a Poisson table, options, entries. -/
structure CoverW where
  qtop : ℕ
  tab : PoisT
  opts : List Opt
  entries : List EntryF

/-- The inverse landing probability at total height `H` and kept height `b`. -/
def scanMb (H b : ℕ) : ℕ := 2 ^ (H - b)

/-- The cap on the landed pairs at heights `H`, `b` and budget `q`. -/
def lmaxB (H b q : ℕ) : ℕ := 65 * ((q + 64 * scanMb H b - 1) / (64 * scanMb H b)) + 2 ^ 15

end leanSphincs.Security.H0
