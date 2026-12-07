module

public import leanSphincs.Proof.CoverBound.IntTables

@[expose] public section

/-! **Checkers: the options of one Chernoff factor and of the split by big indices, the class law and the near certificates.** The definitions that the certificates (`Certificates/H*.lean`) evaluate with
`decide +kernel`, apart from the proofs: this module imports no proof of the security bound, so the
kernel checks of the certificates start early and run in parallel with the proofs. Each section names the
module that states and proves what its definitions mean; the names and the namespaces are the same. What
reads the digest size (the cover table of the split by big indices, the check of an option of either
kind) is in `Checkers/Levels.lean`. -/

set_option exponentiation.threshold 512

/-! ### From `CoverBound/HTermOption.lean` -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The per-index weight `2^-H` of the cover probability, `H` the total height. -/
def κQ (H : ℕ) : ℚ := 1 / 2 ^ H

/-- One option of the certificate. -/
structure OptF where
  c1 : ℚ
  θ : ℚ
  cthr : ℚ
  s : ℕ
  eC : ℚ
  A2 : ℚ
  gt : List ℚ
  Jg : ℚ
  ht : List ℚ
  Jh : ℚ
  Eg : ℚ
  Ee : ℚ
  B : ℚ

/-- The excess part bound at `n` from the moment tables. -/
def gBound (H k a : ℕ) (o : OptF) (n : ℕ) : ℚ :=
  min (κQ H * (P1tab a).getD n 0 ^ k) (κQ H ^ 2 * (P2tab a).getD n 0 ^ k / (4 * o.c1))

/-- The Chernoff factor bound (minus one) at `n` from the moment tables. -/
def hBound (H k a : ℕ) (o : OptF) (n : ℕ) : ℚ :=
  min (o.eC - 1) (o.θ * κQ H * (P1tab a).getD n 0 ^ k + o.A2 * κQ H ^ 2 * (P2tab a).getD n 0 ^ k)

/-- The check of an option against a Poisson table, for subtree height `b`. -/
def checkOptF (H b k a : ℕ) (t : PoisT) (o : OptF) : Bool :=
  decide (0 < o.c1) && decide (0 < o.θ) && decide (0 ≤ o.cthr) && decide (o.θ * o.c1 < 2 ^ o.s) &&
    decide (expUp (o.θ * o.c1) o.s t.P ≤ o.eC) &&
    decide ((o.eC - 1 - o.θ * o.c1) / o.c1 ^ 2 ≤ o.A2) &&
    decide (t.n1 ≤ 255) && decide (o.gt.length = t.n1 + 1) && decide (o.ht.length = t.n1 + 1) &&
    checkLeaf o.gt o.Jg && checkLeaf o.ht o.Jh &&
    decide (∀ n < t.n1 + 1, gBound H k a o n ≤ o.gt.getD n 0) &&
    decide (∀ n < t.n1 + 1, hBound H k a o n ≤ o.ht.getD n 0) &&
    decide (κQ H ≤ o.gt.getD t.n1 0 + o.Jg) && decide (o.eC - 1 ≤ o.ht.getD t.n1 0 + o.Jh) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.gt.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.gt.getD t.n1 0 / (1 - t.r) + o.Jg / (1 - t.r) ^ 2)) ≤ o.Eg) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.ht.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.ht.getD t.n1 0 / (1 - t.r) + o.Jh / (1 - t.r) ^ 2)) ≤ o.Ee) &&
    decide (2 ^ b * o.Eg + sqUp t.P b (1 + o.Ee) / (expLow (o.θ * o.cthr) t.J t.P * eLowQ * o.θ) ≤ o.B) &&
    decide (0 ≤ o.Eg) && decide (0 ≤ o.Ee)

end leanSphincs.Security.H0

/-! ### From `CoverBound/ClassLaw.lean` -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The numerator over `A^n` of `q0`, all `n` leaves distinct: `A (A - 1) ⋯ (A - n + 1)`. -/
def lawW0 (a n : ℕ) : ℕ := (2 ^ a).descFactorial n

/-- The numerator over `A^n` of `q1`, exactly one repeat: `C(n, 2) A (A - 1) ⋯ (A - n + 2)`. -/
def lawW1 (a n : ℕ) : ℕ := n * (n - 1) / 2 * (2 ^ a).descFactorial (n - 1)

/-- The numerator over `A^n` of `q2`, more than one repeat. -/
def lawW2 (a n : ℕ) : ℕ := (2 ^ a) ^ n - lawW0 a n - lawW1 a n

/-- `C(n, r)` through factorials. -/
def chooseF (n r : ℕ) : ℕ := n.factorial / (r.factorial * (n - r).factorial)

/-- The numerator over `A^(n k)` of the weight of the class `(w, v)`. -/
def lawWt (k a n w v : ℕ) : ℕ :=
  chooseF k w * chooseF w v * lawW0 a n ^ (k - w) * lawW1 a n ^ (w - v) * lawW2 a n ^ v

/-- The numerator over `A^k` of the representative of the class `(w, v)`. -/
def lawY (k n w v : ℕ) : ℕ := n ^ (k - w) * (n - 1) ^ (w - v) * (n - 2) ^ v

/-- The classes `(w, v)`, `v ≤ w < T`. -/
def lawStates (T : ℕ) : List (ℕ × ℕ) :=
  (List.range T).flatMap fun w => (List.range (w + 1)).map fun v => (w, v)

/-- The numerator over `A^(n k)` of the total weight of the classes `w < T`. -/
def lawMass (k a n T : ℕ) : ℕ := ((lawStates T).map fun p => lawWt k a n p.1 p.2).sum

end leanSphincs.Security.H0

/-! ### From `CoverBound/HTermOptionJ.lean` -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- Iterated squaring of a numerator over `2^P`, rounded up. -/
def sqUpN (P : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | s + 1, x => sqUpN P s ((x * x + (2 ^ P - 1)) / 2 ^ P)

/-- The numerator over `2^P` of an upper bound of `e^(un / ud)`: `(1 - u / 2^s)^(-2^s)`, rounded up. -/
def expUpN (un ud s P : ℕ) : ℕ :=
  sqUpN P s ((2 ^ P * (2 ^ s * ud) + (2 ^ s * ud - un - 1)) / (2 ^ s * ud - un))

/-- The numerator over `2^P` of the bound of `e^u`. -/
def expQN (u : ℚ) (s P : ℕ) : ℕ := expUpN u.num.toNat u.den s P

/-- An option of the split by big indices: the cap `c1`, the Chernoff parameters `ths = [θ_0, …, θ_m]`,
the threshold `cthr`, `s` squarings for the exponentials, the big-index count `nb`, the counts `nx`
read through the class law with overflow `T`, and the bound `B`. -/
structure OptJ where
  c1 : ℚ
  ths : List ℚ
  cthr : ℚ
  s : ℕ
  nb : ℕ
  nx : List ℕ
  T : ℕ
  B : ℚ

end leanSphincs.Security.H0

namespace leanSphincs.Security.H0.OptJ

open leanSphincs.Base.H0

/-- The index `m` of the last term. -/
def m (o : OptJ) : ℕ := o.ths.length - 1

/-- `θ_j`. -/
def θ (o : OptJ) (j : ℕ) : ℚ := o.ths.getD j 0

end leanSphincs.Security.H0.OptJ

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- `c2 = κ (nb / A)^k = nb^k / 2^(H + a k)`. -/
def c2Q (H k a nb : ℕ) : ℚ := ((nb ^ k : ℕ) : ℚ) / 2 ^ (H + a * k)

/-- The cap of the `j`-th term off the big set: `c2` for `j < m`, `c1` for `j = m`. -/
def capQ (H k a : ℕ) (o : OptJ) (j : ℕ) : ℚ := if j < o.m then c2Q H k a o.nb else o.c1

/-- The numerator over `2^P` of the bound of `e^{θ min(Y / 2^E, cap)}`. -/
def expAtN (θ cap : ℚ) (E Y s P : ℕ) : ℕ :=
  expUpN (θ.num.toNat * min (Y * cap.den) (cap.num.toNat * 2 ^ E)) (θ.den * 2 ^ E * cap.den) s P

/-- The weights of the classes times `f` at their representatives, plus the overflow: a numerator
over `A^(n k)`. -/
def lawSumN (k a n T : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((lawStates T).map fun p => lawWt k a n p.1 p.2 * f (lawY k n p.1 p.2)).sum +
    ((2 ^ a) ^ (n * k) - lawMass k a n T) * f (lawY k n T 0)

/-- The numerator over `2^128` of the class-law bound of `E[e^{θ min(y, cap)} | n]`. -/
def lawEN (H k a n T s P : ℕ) (θ cap : ℚ) : ℕ :=
  cdiv (2 ^ 128 * lawSumN k a n T (fun Y => expAtN θ cap (H + a * k) Y s P)) ((2 ^ a) ^ (n * k) * 2 ^ P)

/-- The numerator over `2^P` of the bound of `e^{θ_j c1}`. -/
def eAN (o : OptJ) (P j : ℕ) : ℕ := expQN (o.θ j * o.c1) o.s P

/-- The numerator over `2^P` of the bound of `e^{θ_j cap_j}`. -/
def eHN (H k a : ℕ) (o : OptJ) (P j : ℕ) : ℕ := expQN (o.θ j * capQ H k a o j) o.s P

/-- The numerator over `2^128` of `e^{θ_j cap_j} - 1`, rounded up. -/
def eH1N (H k a : ℕ) (o : OptJ) (P j : ℕ) : ℕ := cdiv (2 ^ 128 * (eHN H k a o P j - 2 ^ P)) (2 ^ P)

/-- The cap of the quadratic bound at `n` views: `U(n) = n^k / 2^(H + a k)` (which bounds `y` there) if
`n ≥ 1` and it is below `cap_j`, else `cap_j`. -/
def zQ (H k a : ℕ) (o : OptJ) (j n : ℕ) : ℚ :=
  if 1 ≤ n ∧ c2Q H k a n < capQ H k a o j then c2Q H k a n else capQ H k a o j

/-- The quadratic coefficient `(e^{θ z} - 1 - θ z) / z^2` at `z = zQ`, rounded up. -/
def A2Jn (H k a : ℕ) (o : OptJ) (P j n : ℕ) : ℚ :=
  rup (((expQN (o.θ j * zQ H k a o j n) o.s P : ℚ) / 2 ^ P - 1 - o.θ j * zQ H k a o j n) / zQ H k a o j n ^ 2)
    (2 * 127 + 64)

/-- The numerator over `2^128` of `ā_j(n)`. -/
def aEntryJ (H k a : ℕ) (o : OptJ) (P j n : ℕ) : ℤ :=
  if n ≤ o.nb then 0
  else if n ∈ o.nx then (lawEN H k a n o.T o.s P (o.θ j) o.c1 : ℤ)
  else (cdiv (2 ^ 128 * eAN o P j) (2 ^ P) : ℤ)

/-- The numerator over `2^128` of `h̄_j(n) - 1`. -/
def hEntryJ (H k a : ℕ) (o : OptJ) (P j n : ℕ) : ℤ :=
  if j < o.m ∧ o.nb < n then (eH1N H k a o P j : ℤ)
  else if n ∈ o.nx then ((lawEN H k a n o.T o.s P (o.θ j) (capQ H k a o j) - 2 ^ 128 : ℕ) : ℤ)
  else min (eH1N H k a o P j : ℤ)
    (cdivZ (((o.θ j).num * (A2Jn H k a o P j n).den * ((p1N a n ^ k : ℕ) : ℤ) * p2 H +
      (A2Jn H k a o P j n).num * (o.θ j).den * ((p2N a n ^ k : ℕ) : ℤ)) * 2 ^ 128)
      ((o.θ j).den * (A2Jn H k a o P j n).den * p2 (2 * H + 128 * k)))

/-- A table of numerators over `n ≤ n1`, made convex. -/
def tabJ (n1 : ℕ) (f : ℕ → ℤ) : List ℤ := convexZ ((List.range (n1 + 1)).map f)

/-- `ā_j` (numerators over `2^128`). -/
def akJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : List ℤ := tabJ t.n1 (aEntryJ H k a o t.P j)

def atJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : List ℚ := overP 128 (akJ H k a t o j)

def JaJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  leafJ t.n1 (atJ H k a t o j) ((eAN o t.P j : ℚ) / 2 ^ t.P)

def EaJ (H b k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  rup (meanZ t 128 (akJ H k a t o j) (JaJ H k a t o j)) (64 + 2 * b)

/-- `h̄_j - 1` (numerators over `2^128`). -/
def hkJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : List ℤ := tabJ t.n1 (hEntryJ H k a o t.P j)

def htJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : List ℚ := overP 128 (hkJ H k a t o j)

def JhJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  leafJ t.n1 (htJ H k a t o j) ((eHN H k a o t.P j : ℚ) / 2 ^ t.P - 1)

def EhJ (H b k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  rup (meanZ t 128 (hkJ H k a t o j) (JhJ H k a t o j)) (64 + 2 * b)

/-- The lower bound of `e^{θ_j cthr}` (`expLow`, in integers). -/
def expLowJ (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  (expLowN (o.θ j * o.cthr).num.toNat (o.θ j * o.cthr).den t.P t.J 0 (2 ^ t.P) 0 : ℚ) / 2 ^ t.P

/-- The `j`-th term: `C(L, j) E[ā_j]^j E[h̄_j]^L e^{-θ_j cthr} / (e θ_j)`, `L = 2^b`. -/
def termJ (H b k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  (((2 ^ b).descFactorial j / j.factorial : ℕ) : ℚ) * EaJ H b k a t o j ^ j * sqUp t.P b (1 + EhJ H b k a t o j) /
    (expLowJ t o j * eLowQ * o.θ j)

/-- An option of either kind: the option of one Chernoff factor (`OptF`, `CoverBound/HTermOption.lean`)
or of the split by big indices (`OptJ`). -/
inductive Opt where
  | F (o : OptF)
  | J (o : OptJ)

end leanSphincs.Security.H0

namespace leanSphincs.Security.H0.Opt

open leanSphincs.Base.H0

/-- The threshold of an option. -/
def cthr : Opt → ℚ
  | .F o => o.cthr
  | .J o => o.cthr

/-- The bound of an option. -/
def B : Opt → ℚ
  | .F o => o.B
  | .J o => o.B

end leanSphincs.Security.H0.Opt

/-! ### From `CoverBound/NearOption.lean` -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The near bound at `n` from the moment table: the free tree contributes a factor one. -/
def nBound (H k a n : ℕ) : ℚ := k * κQ H * (P1tab a).getD n 0 ^ (k - 1)

/-- A near certificate: the table, its extension slope, and its Poisson mean. -/
structure OptN where
  nt : List ℚ
  Jn : ℚ
  En : ℚ

/-- The check of a near certificate against a Poisson table. -/
def checkOptN (H k a : ℕ) (t : PoisT) (o : OptN) : Bool :=
  decide (t.n1 ≤ 255) && decide (o.nt.length = t.n1 + 1) && checkLeaf o.nt o.Jn &&
    decide (∀ n < t.n1 + 1, nBound H k a n ≤ o.nt.getD n 0) &&
    decide ((k : ℚ) * κQ H ≤ o.nt.getD t.n1 0 + o.Jn) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.nt.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.nt.getD t.n1 0 / (1 - t.r) + o.Jn / (1 - t.r) ^ 2)) ≤ o.En)

end leanSphincs.Security.H0
