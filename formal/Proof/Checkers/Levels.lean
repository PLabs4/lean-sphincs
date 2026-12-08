module

public import Proof.Checkers.Covers

@[expose] public section

/-! Checkers with the digest size `D` in bits and the bound `v` on the WOTS+C chains as parameters: `D` sets
the unit `2^D` of a budget, the precision `D + 63` bits of the cover tables and the slack term. No proof is
imported. The parameter `b` is `r = subtreeHeight`. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.H0

/-- The exponent of the slack term at digests of `D` bits. -/
def slackOf (D : ℕ) : ℕ := min (D + 72) 254

end leanSphincs.Security.H0

/-! ### The option of the split by big indices -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The numerator over `2^(D + 63)` of the class-law bound of `E[(y - c1)^+ | n]`. -/
def lawGND (D H k a n T : ℕ) (c1 : ℚ) : ℕ :=
  cdiv (2 ^ (D + 63) * lawSumN k a n T (fun Y => Y * c1.den - c1.num.toNat * 2 ^ (H + a * k)))
    ((2 ^ a) ^ (n * k) * (2 ^ (H + a * k) * c1.den))

/-- The numerator over `2^(D + 63)` of `ḡ(n)`. -/
def gEntryJD (D H k a : ℕ) (o : OptJ) (n : ℕ) : ℤ :=
  if n ^ k * o.c1.den ≤ o.c1.num.toNat * 2 ^ (H + a * k) then 0
  else if n ∈ o.nx then (lawGND D H k a n o.T o.c1 : ℤ)
  else min (cdivZ (((p1N a n ^ k : ℕ) : ℤ) * 2 ^ (D + 63)) (p2 (H + 128 * k)))
    (cdivZ (((p2N a n ^ k * o.c1.den : ℕ) : ℤ) * 2 ^ (D + 63)) (p2 (2 * H + 128 * k) * 4 * o.c1.num))

def gkJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : List ℤ := tabJ t.n1 (gEntryJD D H k a o)

def gtJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : List ℚ := overP (D + 63) (gkJD D H k a t o)

def JgJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : ℚ := leafJ t.n1 (gtJD D H k a t o) (κQ H)

def EgJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : ℚ :=
  rup (meanZ t (D + 63) (gkJD D H k a t o) (JgJD D H k a t o)) (D + 63 + 2 * b)

def BJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : ℚ :=
  rup (2 ^ b * EgJD D H b k a t o + ((List.range (o.m + 1)).map (termJ H b k a t o)).sum) (D + 63)

def okJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : Bool :=
  decide (0 < o.c1) && decide (1 ≤ o.ths.length) &&
    decide (∀ j < o.m + 1, 0 < o.θ j ∧ o.θ j * o.c1 < 2 ^ o.s) &&
    decide (0 ≤ o.cthr) && decide (1 ≤ o.nb) &&
    decide (o.nb ^ k * o.c1.den ≤ o.c1.num.toNat * 2 ^ (H + a * k)) &&
    decide (o.T ≤ k) && decide (∀ n ∈ o.nx, 2 ≤ n) && decide (1 ≤ t.n1) && decide (t.n1 ≤ 255) &&
    decide (0 ≤ (gtJD D H k a t o).getD 0 0) &&
    decide (∀ j < o.m + 1, 0 ≤ (atJ H k a t o j).getD 0 0 ∧ 0 ≤ (htJ H k a t o j).getD 0 0) &&
    decide (0 ≤ EgJD D H b k a t o) && decide (∀ j < o.m + 1, 0 ≤ EaJ H b k a t o j ∧ 0 ≤ EhJ H b k a t o j)

/-- The check of an option of the split by big indices: its scalars and tables (`okJD`) and `BJD ≤ o.B`. -/
def checkOptJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : Bool :=
  okJD D H b k a t o && decide (BJD D H b k a t o ≤ o.B)

/-- The check of an option of either kind. -/
def checkOptD (D H b k a : ℕ) (t : PoisT) : Opt → Bool
  | .F o => checkOptF H b k a t o
  | .J o => checkOptJD D H b k a t o

end leanSphincs.Security.H0

/-! ### The covers of the large route -/

namespace leanSphincs.Security.ForsPotential

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-- The weighted baseline at budget `qb`, as a rational. -/
def betaWQD (D qb : ℕ) : ℚ := (2 * ((2 : ℚ) ^ D - qb) + 1) / 2 ^ (2 * D)

end leanSphincs.Security.ForsPotential

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The identity mass of a group, times `2^D`, at heights `H`, `b` and budget `q`. -/
def denBD (D H b q : ℕ) : ℕ := 2 ^ D - (q + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b q)

/-- The scan coin is fair up to `qtop` and the table rate covers the scan signer at every budget `q ≤ qtop`. -/
def checkRateD (D H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ D) &&
    decide ((N : ℚ) / 2 ^ b + ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denBD D H b qtop * 2 ^ b) ≤ t.mu)

/-- The check of one entry, with the keygen credit `K`. -/
def checkEntryFD (D K N : ℕ) (opts : List Opt) (e : EntryF) : Bool :=
  match opts[e.2.2]? with
  | none => false
  | some o =>
      decide (2 * e.2.1 ≤ 2 ^ D) && decide (o.cthr ≤ ForsPotential.betaWQD D e.2.1) &&
        decide ((e.2.1 : ℚ) * o.B + ((e.2.1 : ℚ) + K + N) / 2 ^ slackOf D ≤
          ((e.1 : ℚ) / 2 ^ D) ^ 2 + (K : ℚ) / 2 ^ (D - 1))

/-- Consecutive entries cover `[last, qtop]`. -/
def chainFD (D K N qtop : ℕ) (opts : List Opt) : ℕ → List EntryF → Bool
  | last, [] => decide (qtop < last)
  | last, e :: rest =>
      decide (e.1 ≤ last) && checkEntryFD D K N opts e && chainFD D K N qtop opts (e.2.1 + 1) rest

/-- A cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverWD (D H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRateD D H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOptD D H b k a c.tab) &&
    chainFD D K N c.qtop c.opts qstart c.entries

/-- The identity mass of a group under the heavy coin, times `2^D`. -/
def denHBD (D H b q : ℕ) : ℕ := 2 ^ D - (q / 2 + (scanMb H b - 1) * lmaxB H b q)

/-- `checkRateD` for the heavy coin and `N + 1` signatures. -/
def checkRateHD (D H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop / 2 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ D) &&
    decide (((N : ℚ) + 1) / 2 ^ b +
      ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denHBD D H b qtop * 2 ^ b) ≤ t.mu)

/-- A heavy cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverHD (D H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRateHD D H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOptD D H b k a c.tab) &&
    chainFD D K N c.qtop c.opts qstart c.entries

end leanSphincs.Security.H0

namespace leanSphincs.Security.ForsPotential

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-- A chain of heavy covers, up to every budget `q'` with `q' + keygenCost < 2^(D - 1)`. -/
def checkCoversHeavyD (D H b k a K N : ℕ) : ℕ → List H0.CoverW → Bool
  | qstart, [] => decide (2 ^ (D - 1) ≤ qstart + K)
  | qstart, c :: heavy =>
      H0.checkCoverHD D H b k a K N qstart c && checkCoversHeavyD D H b k a K N (c.qtop + 1) heavy

/-- A chain of covers of the large budgets: light covers first, then heavy covers. -/
def checkCoversHD (D H b k a K N : ℕ) : ℕ → List H0.CoverW → List H0.CoverW → Bool
  | qstart, [], heavy => checkCoversHeavyD D H b k a K N qstart heavy
  | qstart, c :: light, heavy =>
      H0.checkCoverWD D H b k a K N qstart c && checkCoversHD D H b k a K N (c.qtop + 1) light heavy

/-! ### The small route -/

/-- The capped near forecast per query at the right end `qh` of the small budgets, with the cut `J ≤ qh`. -/
def nearCapD (qh J : ℕ) (cN : ℚ) : ℚ := ((qh : ℚ) - J + cN * ((J : ℚ) * ((J : ℚ) - 1) / 2)) / qh

/-- The rational small-route check at the right end `qh` of the small budgets. The contact term is
`2 - ρ + N rate` times `nearCapD qh J c`, `c = cN + (2 M - 1) / (M 2^D) + 2^-D`, `M = 2^(H - b)`. -/
def checkSmallFD (D v H b a N qh : ℕ) (ρ cthr B cN : ℚ) (J : ℕ) : Bool :=
  decide (3 / 2 ≤ ρ) && decide (ρ ≤ 2) &&
    decide (1 + ((v * (v - 1) : ℕ) : ℚ) * (2 - ρ) * ((qh : ℚ) / 2 ^ D) ≤ ρ) &&
    decide (1 + ((v + 2 : ℕ) : ℚ) * ((qh : ℚ) / 2 ^ D) ≤ ρ) &&
    decide ((v : ℚ) * ((qh : ℚ) / 2 ^ D) ≤ 1) && decide (qh ≤ 2 ^ (D - 1)) &&
    decide (N ≤ 2 ^ (slackOf D - D - 2)) &&
    decide (cthr ≤ ρ / 2 ^ D) && decide (0 ≤ B) && decide (0 ≤ cN) && decide (1 ≤ qh) && decide (J ≤ qh) &&
    decide ((N : ℚ) / (2 ^ b * 2 ^ a) ≤ ρ - 1) &&
    decide (ρ + 2 ^ D * B + (2 - ρ + (N : ℚ) / (2 ^ b * 2 ^ a)) *
      nearCapD qh J (cN + ((2 * H0.scanMb H b - 1 : ℕ) : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ D) + 1 / 2 ^ D) + 1 / 2 ^ 60 ≤ 2)

/-! ### The small route at graded rates

A segment `(top, ρ)` gives the rate `ρ` to the levels `[lo, top)`; the segments are listed from the
level `0` up and the last one ends at `qh`. -/

/-- `Σ_{a ≤ j < b} j`. -/
def sumIco (a b : ℕ) : ℕ := (b * (b - 1)) / 2 - (a * (a - 1)) / 2

/-- The conditions of the segments from level `lo`; `W` is the arming cost below `lo`, `prev` the rate below. -/
def segsOKD (D v : ℕ) (Nr : ℚ) : ℕ → ℚ → ℚ → List (ℕ × ℚ) → Bool
  | _, _, _, [] => true
  | lo, W, prev, (top, r) :: rest =>
      decide (lo < top) && decide (prev ≤ r) && decide (r ≤ 2) &&
      decide (1 + ((v * (v - 1) : ℕ) : ℚ) * (W + ((top - lo : ℕ) : ℚ) * (2 - r) / 2 ^ D) ≤ r) &&
      decide (1 + ((v + 2 : ℕ) : ℚ) * ((top : ℚ) / 2 ^ D) ≤ r) &&
      decide (2 - r + Nr ≤ 1) &&
      segsOKD D v Nr top (W + ((top - lo : ℕ) : ℚ) * (2 - r) / 2 ^ D) r rest

def segsLast : ℕ → List (ℕ × ℚ) → ℕ
  | lo, [] => lo
  | _, (top, _) :: rest => segsLast top rest

/-- The costs of the levels of the segments from the level `lo`. -/
def segsSumD (D : ℕ) (Nr PB c : ℚ) (J : ℕ) : ℕ → List (ℕ × ℚ) → ℚ
  | _, [] => 0
  | lo, (top, r) :: rest =>
      ((top - lo : ℕ) : ℚ) * (r + PB) +
        (2 - r + Nr) * (c * (sumIco lo (min (max J lo) top) : ℚ) +
          ((top - min (max J lo) top : ℕ) : ℚ)) +
        segsSumD D Nr PB c J top rest

/-- The rational small-route check at graded rates, for the segments `segs` of the rates. -/
def checkSmallLD (D v H b a N qh : ℕ) (segs : List (ℕ × ℚ)) (cthr B cN : ℚ) (J : ℕ) : Bool :=
  match segs with
  | [] => false
  | (_, r0) :: _ =>
      decide (3 / 2 ≤ r0) &&
      segsOKD D v ((N : ℚ) / (2 ^ b * 2 ^ a)) 0 0 r0 segs && decide (segsLast 0 segs = qh) &&
      decide ((v : ℚ) * ((qh : ℚ) / 2 ^ D) ≤ 1) && decide (qh ≤ 2 ^ (D - 1)) &&
      decide (N ≤ 2 ^ (slackOf D - D - 2)) &&
      decide (cthr ≤ r0 / 2 ^ D) && decide (0 ≤ B) && decide (0 ≤ cN) && decide (1 ≤ qh) && decide (1 ≤ J) &&
      decide (J ≤ qh) &&
      decide (((J - 1 : ℕ) : ℚ) * (cN + ((2 * H0.scanMb H b - 1 : ℕ) : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ D) + 1 / 2 ^ D) ≤ 1) &&
      decide (segsSumD D ((N : ℚ) / (2 ^ b * 2 ^ a)) (2 ^ D * B)
        (cN + ((2 * H0.scanMb H b - 1 : ℕ) : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ D) + 1 / 2 ^ D) J 0 segs + (qh : ℚ) / 2 ^ 60 ≤
          2 * qh)

/-! ### The small route chunk by chunk

A chunk of the segments is checked from the state `(lo, W, prev)` that the segments below it leave: the top, the
arming cost and the rate of the last one. -/

/-- The arming cost after the segments, from the cost `W` below `lo`. -/
def segsW (D : ℕ) : ℕ → ℚ → List (ℕ × ℚ) → ℚ
  | _, W, [] => W
  | lo, W, (top, r) :: rest => segsW D top (W + ((top - lo : ℕ) : ℚ) * (2 - r) / 2 ^ D) rest

/-- The rate of the last segment, `prev` without one. -/
def segsRate : ℚ → List (ℕ × ℚ) → ℚ
  | prev, [] => prev
  | _, (_, r) :: rest => segsRate r rest

/-- The check of a chunk from the state `st`, with the arguments of `checkSmallLD`: its conditions, the state
`st'` after it and a bound `S` of its costs. -/
def checkChunkLD (D v H b a N : ℕ) (B cN : ℚ) (J : ℕ) (st : ℕ × ℚ × ℚ) (segs : List (ℕ × ℚ)) (st' : ℕ × ℚ × ℚ)
    (S : ℚ) : Bool :=
  segsOKD D v ((N : ℚ) / (2 ^ b * 2 ^ a)) st.1 st.2.1 st.2.2 segs && decide (segsLast st.1 segs = st'.1) &&
    decide (segsW D st.1 st.2.1 segs = st'.2.1) && decide (segsRate st.2.2 segs = st'.2.2) &&
    decide (segsSumD D ((N : ℚ) / (2 ^ b * 2 ^ a)) (2 ^ D * B)
      (cN + ((2 * H0.scanMb H b - 1 : ℕ) : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ D) + 1 / 2 ^ D) J st.1 segs ≤ S)

/-- What `checkSmallLD` asks beyond the chunks, which start at `st`, end at `st'` and cost at most `S`. -/
def checkSmallEndD (D v H b N qh : ℕ) (segs : List (ℕ × ℚ)) (cthr B cN : ℚ) (J : ℕ) (st st' : ℕ × ℚ × ℚ)
    (S : ℚ) : Bool :=
  decide (st.1 = 0) && decide (st.2.1 = 0) && decide (segs.head?.map Prod.snd = some st.2.2) &&
    decide (st'.1 = qh) && decide (3 / 2 ≤ st.2.2) &&
    decide ((v : ℚ) * ((qh : ℚ) / 2 ^ D) ≤ 1) && decide (qh ≤ 2 ^ (D - 1)) &&
    decide (N ≤ 2 ^ (slackOf D - D - 2)) &&
    decide (cthr ≤ st.2.2 / 2 ^ D) && decide (0 ≤ B) && decide (0 ≤ cN) && decide (1 ≤ qh) && decide (1 ≤ J) &&
    decide (J ≤ qh) &&
    decide (((J - 1 : ℕ) : ℚ) * (cN + ((2 * H0.scanMb H b - 1 : ℕ) : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ D) + 1 / 2 ^ D) ≤ 1) &&
    decide (S + (qh : ℚ) / 2 ^ 60 ≤ 2 * qh)

end leanSphincs.Security.ForsPotential

