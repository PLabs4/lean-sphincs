module

public import Proof.Checkers.Levels
public import Proof.Certificates.Build

@[expose] public section

/-! Certificates rebuilt from their scalars, at a digest of `D` bits. `buildOptD` and `buildOptND` rebuild an
option and a near certificate, which pass `checkOptF` and `checkOptN` by construction. A cover is checked
option by option: `checkOptBD` on one option, `chainQD` on the thresholds and the bounds of all. The small
route at graded rates is checked chunk by chunk: `checkChunkLD` on a chunk, `checkSmallLD_of_chunks` from all. -/

set_option exponentiation.threshold 512

section

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-! ### Covers option by option -/

/-- The check of one option, with its threshold and its bound `p = (cthr, B)`. -/
def checkOptBD (D H b k a : ℕ) (t : PoisT) (o : Opt) (p : ℚ × ℚ) : Bool :=
  checkOptD D H b k a t o && decide (o.cthr = p.1) && decide (o.B = p.2)

/-- `checkEntryFD` on the thresholds and the bounds of the options. -/
def checkEntryQD (D K N : ℕ) (ps : List (ℚ × ℚ)) (e : EntryF) : Bool :=
  match ps[e.2.2]? with
  | none => false
  | some p =>
      decide (2 * e.2.1 ≤ 2 ^ D) && decide (p.1 ≤ ForsPotential.betaWQD D e.2.1) &&
        decide ((e.2.1 : ℚ) * p.2 + ((e.2.1 : ℚ) + K + N) / 2 ^ slackOf D ≤
          ((e.1 : ℚ) / 2 ^ D) ^ 2 + (K : ℚ) / 2 ^ (D - 1))

def chainQD (D K N qtop : ℕ) (ps : List (ℚ × ℚ)) : ℕ → List EntryF → Bool
  | last, [] => decide (qtop < last)
  | last, e :: rest =>
      decide (e.1 ≤ last) && checkEntryQD D K N ps e && chainQD D K N qtop ps (e.2.1 + 1) rest

theorem checkEntryQD_map (D K N : ℕ) (opts : List Opt) (e : EntryF) :
    checkEntryQD D K N (opts.map fun o => (o.cthr, o.B)) e = checkEntryFD D K N opts e := by
  unfold checkEntryQD checkEntryFD
  rw [List.getElem?_map]
  cases opts[e.2.2]? <;> rfl

theorem chainQD_map (D K N qtop : ℕ) (opts : List Opt) : ∀ (es : List EntryF) (last : ℕ),
    chainQD D K N qtop (opts.map fun o => (o.cthr, o.B)) last es = chainFD D K N qtop opts last es
  | [], _ => rfl
  | e :: rest, last => by
      simp only [chainQD, chainFD, checkEntryQD_map, chainQD_map D K N qtop opts rest]

theorem checkOptBD_all {D H b k a : ℕ} {t : PoisT} : ∀ {opts : List Opt} {ps : List (ℚ × ℚ)},
    List.Forall₂ (fun o p => checkOptBD D H b k a t o p = true) opts ps →
      opts.all (checkOptD D H b k a t) = true ∧ (opts.map fun o => (o.cthr, o.B)) = ps
  | _, _, .nil => ⟨rfl, rfl⟩
  | _, _, .cons (a := o) (b := p) h hs => by
      obtain ⟨h1, h2⟩ := checkOptBD_all hs
      simp only [checkOptBD, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ho, hc⟩, hB⟩ := h
      refine ⟨by simp only [List.all_cons, ho, h1, Bool.and_self], ?_⟩
      simp only [List.map_cons, h2, hc, hB]

/-- A light cover from its options and its table checked separately. -/
theorem checkCoverWD_of_pt {D H b k a K N qstart : ℕ} {c : CoverW} (ps : List (ℚ × ℚ))
    (ho : List.Forall₂ (fun o p => checkOptBD D H b k a c.tab o p = true) c.opts ps) (hpt : checkPT c.tab = true)
    (h : (checkRateD D H b N c.qtop c.tab && chainQD D K N c.qtop ps qstart c.entries) = true) :
    checkCoverWD D H b k a K N qstart c = true := by
  obtain ⟨h1, h2⟩ := checkOptBD_all ho
  simp only [Bool.and_eq_true] at h
  simp only [checkCoverWD, Bool.and_eq_true]
  exact ⟨⟨⟨h.1, hpt⟩, h1⟩, by rw [← chainQD_map, h2]; exact h.2⟩

/-- A heavy cover from its options and its table checked separately. -/
theorem checkCoverHD_of_pt {D H b k a K N qstart : ℕ} {c : CoverW} (ps : List (ℚ × ℚ))
    (ho : List.Forall₂ (fun o p => checkOptBD D H b k a c.tab o p = true) c.opts ps) (hpt : checkPT c.tab = true)
    (h : (checkRateHD D H b N c.qtop c.tab && chainQD D K N c.qtop ps qstart c.entries) = true) :
    checkCoverHD D H b k a K N qstart c = true := by
  obtain ⟨h1, h2⟩ := checkOptBD_all ho
  simp only [Bool.and_eq_true] at h
  simp only [checkCoverHD, Bool.and_eq_true]
  exact ⟨⟨⟨h.1, hpt⟩, h1⟩, by rw [← chainQD_map, h2]; exact h.2⟩

/-! ### Tables -/

/-- The numerators of `gBound` over `2^(D + 63)`, `n ≤ n1`, for `k` trees of height `a`. -/
def gZD (D H k a n1 : ℕ) (c1 : ℚ) : List ℤ :=
  zipTab n1 (fun x y : ℕ => min (cdivZ (((x ^ k : ℕ) : ℤ) * 2 ^ (D + 63)) (p2 (H + 128 * k)))
    (cdivZ (((y ^ k : ℕ) * c1.den : ℕ) * 2 ^ (D + 63)) (p2 (2 * H + 128 * k) * 4 * c1.num))) (P1L a) (P2L a)

def nZD (D H k a n1 : ℕ) : List ℤ :=
  zipTab n1 (fun x _ : ℕ => cdivZ (((k * x ^ (k - 1) : ℕ) : ℤ) * 2 ^ (D + 63)) (p2 (H + 128 * (k - 1))))
    (P1L a) (P1L a)

theorem gZD_bound {D H k a n1 n : ℕ} {o : OptF} (hc : 0 < o.c1) (hn1 : n1 ≤ 255) (hn : n < n1 + 1) :
    gBound H k a o n ≤ ((gZD D H k a n1 o.c1).getD n 0 : ℚ) / 2 ^ (D + 63) := by
  have l1 : n1 + 1 ≤ (P1L a).length := by rw [length_P1L]; omega
  have l2 : n1 + 1 ≤ (P2L a).length := by rw [length_P2L]; omega
  rw [gZD, getD_zipTab (a := 0) (b := 0) l1 l2 hn, min_overP, gBound, getD_tab (P1L_eq a) (by omega),
    getD_tab (P2L_eq a) (by omega)]
  have hu : 0 < o.c1.num := Rat.num_pos.mpr hc
  have hc1 : (o.c1 : ℚ) = o.c1.num / o.c1.den := (Rat.num_div_den o.c1).symm
  apply min_le_min
  · apply le_cdivZ_div (p2_pos _)
    unfold κQ; simp only [tab_pow]; push_cast; field_simp; ring
  · apply le_cdivZ_div (mul_pos (mul_pos (p2_pos _) (by norm_num)) hu)
    conv_lhs => rw [hc1]
    unfold κQ; simp only [tab_pow]; push_cast
    have : (0 : ℚ) < o.c1.num := by exact_mod_cast hu
    have : (0 : ℚ) < o.c1.den := by exact_mod_cast o.c1.den_pos
    field_simp; ring

theorem nZD_bound {D H k a n1 n : ℕ} (hn1 : n1 ≤ 255) (hn : n < n1 + 1) :
    nBound H k a n ≤ ((nZD D H k a n1).getD n 0 : ℚ) / 2 ^ (D + 63) := by
  have l1 : n1 + 1 ≤ (P1L a).length := by rw [length_P1L]; omega
  rw [nZD, getD_zipTab (a := 0) (b := 0) l1 l1 hn, nBound, getD_tab (P1L_eq a) (by omega)]
  apply le_cdivZ_div (p2_pos _)
  unfold κQ; simp only [tab_pow]; push_cast; field_simp; ring

/-! ### Options and near certificates -/

/-- The option with cap `c1`, Chernoff parameter `θ`, `s` squarings and threshold `cthr`. -/
def buildOptD (D H b k a : ℕ) (t : PoisT) (c1 θ : ℚ) (s : ℕ) (cthr : ℚ) : OptF :=
  let eC := expUp (θ * c1) s t.P
  let A2 := rup ((eC - 1 - θ * c1) / c1 ^ 2) (2 * 127 + 64)
  let gk := convexZ (gZD D H k a t.n1 c1)
  let hk := convexZ (hZ H k a t.n1 θ A2 ⌈(eC - 1) * 2 ^ 128⌉)
  let gt := overP (D + 63) gk
  let ht := overP 128 hk
  let Jg := leafJ t.n1 gt (κQ H)
  let Jh := leafJ t.n1 ht (eC - 1)
  let Eg := rup (meanZ t (D + 63) gk Jg) (D + 63 + 2 * b)
  let Ee := rup (meanZ t 128 hk Jh) (64 + 2 * b)
  let L := (expLowN (θ * cthr).num.toNat (θ * cthr).den t.P t.J 0 (2 ^ t.P) 0 : ℚ) / 2 ^ t.P
  let B := rup (2 ^ b * Eg + sqUp t.P b (1 + Ee) / (L * eLowQ * θ)) (D + 63)
  ⟨c1, θ, cthr, s, eC, A2, gt, Jg, ht, Jh, Eg, Ee, B⟩

/-- A built option passes `checkOptF`. -/
theorem checkOptF_buildD {D H b k a : ℕ} {t : PoisT} {c1 θ : ℚ} {s : ℕ} {cthr : ℚ}
    (h : buildOk t (buildOptD D H b k a t c1 θ s cthr) = true) :
    checkOptF H b k a t (buildOptD D H b k a t c1 θ s cthr) = true := by
  simp only [buildOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hn1⟩, hn⟩, hg0⟩, hh0⟩, hEg⟩, hEe⟩ := h
  set o := buildOptD D H b k a t c1 θ s cthr with ho
  have hp : 2 ≤ t.pm.length := by unfold PoisT.n1 at hn1; omega
  have l1 : t.n1 + 1 ≤ (P1L a).length := by rw [length_P1L]; omega
  have l2 : t.n1 + 1 ≤ (P2L a).length := by rw [length_P2L]; omega
  have lgz : (gZD D H k a t.n1 c1).length = t.n1 + 1 := length_zipTab l1 l2
  have lhz : (hZ H k a t.n1 θ o.A2 ⌈(o.eC - 1) * 2 ^ 128⌉).length = t.n1 + 1 := length_zipTab l1 l2
  have lg : (convexZ (gZD D H k a t.n1 c1)).length = t.n1 + 1 := by rw [length_convexZ, lgz]
  have lh : (convexZ (hZ H k a t.n1 θ o.A2 ⌈(o.eC - 1) * 2 ^ 128⌉)).length = t.n1 + 1 := by
    rw [length_convexZ, lhz]
  have hE : o.eC - 1 ≤ (⌈(o.eC - 1) * 2 ^ 128⌉ : ℚ) / 2 ^ 128 := by
    rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have p12 : ∀ n < t.n1 + 1, gBound H k a o n ≤ o.gt.getD n 0 := fun n hn' =>
    le_overP (lt_of_lt_of_eq hn' lgz.symm) (gZD_bound (o := o) h1 hn hn')
  have p13 : ∀ n < t.n1 + 1, hBound H k a o n ≤ o.ht.getD n 0 := fun n hn' =>
    le_overP (lt_of_lt_of_eq hn' lhz.symm) (hZ_bound (o := o) hE hn hn')
  have hL : expLow (o.θ * o.cthr) t.J t.P =
      (expLowN (θ * cthr).num.toNat (θ * cthr).den t.P t.J 0 (2 ^ t.P) 0 : ℚ) / 2 ^ t.P := by
    have h0 : 0 ≤ (θ * cthr).num := Rat.num_nonneg.mpr (mul_nonneg h2.le h3)
    refine expLow_eq (θ * cthr).den_pos ?_
    show θ * cthr = _
    rw [show (((θ * cthr).num.toNat : ℕ) : ℚ) = ((θ * cthr).num : ℚ) by exact_mod_cast Int.toNat_of_nonneg h0,
      Rat.num_div_den]
  have p18 : 2 ^ b * o.Eg + sqUp t.P b (1 + o.Ee) / (expLow (o.θ * o.cthr) t.J t.P * eLowQ * o.θ) ≤ o.B := by
    rw [hL]; exact le_rup _ _
  simp only [checkOptF, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, le_rfl⟩, le_rup _ _⟩, hn⟩,
    (length_overP _ _).trans lg⟩, (length_overP _ _).trans lh⟩,
    checkLeaf_overP lgz hn1 hg0 _⟩, checkLeaf_overP lhz hn1 hh0 _⟩, p12⟩, p13⟩,
    le_leafJ _ _ _⟩, le_leafJ _ _ _⟩, ?_⟩, ?_⟩, p18⟩, hEg⟩, hEe⟩
  · exact (meanZ_eq (P := D + 63) o.Jg lg hp).trans_le (le_rup _ _)
  · exact (meanZ_eq (P := 128) o.Jh lh hp).trans_le (le_rup _ _)

theorem checkOptBD_build {D H b k a : ℕ} {t : PoisT} {c1 θ : ℚ} {s : ℕ} {cthr : ℚ} {p : ℚ × ℚ}
    (h : (buildOk t (buildOptD D H b k a t c1 θ s cthr) && decide (cthr = p.1) &&
      decide ((buildOptD D H b k a t c1 θ s cthr).B = p.2)) = true) :
    checkOptBD D H b k a t (.F (buildOptD D H b k a t c1 θ s cthr)) p = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [checkOptBD, checkOptD, Opt.cthr, Opt.B, Bool.and_eq_true]
  exact ⟨⟨checkOptF_buildD h1, decide_eq_true h2⟩, decide_eq_true h3⟩

/-- The near certificate of a Poisson table, rounded to `D + 63` bits. -/
def buildOptND (D H b k a : ℕ) (t : PoisT) : OptN :=
  let nk := convexZ (nZD D H k a t.n1)
  let nt := overP (D + 63) nk
  let Jn := leafJ t.n1 nt ((k : ℚ) * κQ H)
  ⟨nt, Jn, rup (meanZ t (D + 63) nk Jn) (D + 63 + 2 * b)⟩

theorem checkOptN_buildD {D H b k a : ℕ} {t : PoisT} (h : buildOkN t (buildOptND D H b k a t) = true) :
    checkOptN H k a t (buildOptND D H b k a t) = true := by
  simp only [buildOkN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn1, hn⟩, h0⟩ := h
  have hp : 2 ≤ t.pm.length := by unfold PoisT.n1 at hn1; omega
  have l1 : t.n1 + 1 ≤ (P1L a).length := by rw [length_P1L]; omega
  have lnz : (nZD D H k a t.n1).length = t.n1 + 1 := length_zipTab l1 l1
  have ln : (convexZ (nZD D H k a t.n1)).length = t.n1 + 1 := by rw [length_convexZ, lnz]
  simp only [checkOptN, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hn, (length_overP _ _).trans ln⟩, checkLeaf_overP lnz hn1 h0 _⟩,
    fun n hn' => le_overP (lt_of_lt_of_eq hn' lnz.symm) (nZD_bound hn hn')⟩, le_leafJ _ _ _⟩, ?_⟩
  exact (meanZ_eq (P := D + 63) _ ln hp).trans_le (le_rup _ _)

end leanSphincs.Security.H0

/-! ### The small route chunk by chunk -/

namespace leanSphincs.Security.ForsPotential

open leanSphincs.Security.H0

theorem segsLast_append : ∀ (s s' : List (ℕ × ℚ)) (lo : ℕ), segsLast lo (s ++ s') = segsLast (segsLast lo s) s'
  | [], _, _ => rfl
  | (top, _) :: rest, s', _ => by simp only [List.cons_append, segsLast, segsLast_append rest s' top]

theorem segsRate_append : ∀ (s s' : List (ℕ × ℚ)) (prev : ℚ), segsRate prev (s ++ s') = segsRate (segsRate prev s) s'
  | [], _, _ => rfl
  | (_, r) :: rest, s', _ => by simp only [List.cons_append, segsRate, segsRate_append rest s' r]

theorem segsW_append (D : ℕ) : ∀ (s s' : List (ℕ × ℚ)) (lo : ℕ) (W : ℚ),
    segsW D lo W (s ++ s') = segsW D (segsLast lo s) (segsW D lo W s) s'
  | [], _, _, _ => rfl
  | (top, _) :: rest, s', _, _ => by simp only [List.cons_append, segsW, segsLast, segsW_append D rest s' top]

theorem segsOKD_append (D v : ℕ) (Nr : ℚ) : ∀ (s s' : List (ℕ × ℚ)) (lo : ℕ) (W prev : ℚ),
    segsOKD D v Nr lo W prev (s ++ s') =
      (segsOKD D v Nr lo W prev s && segsOKD D v Nr (segsLast lo s) (segsW D lo W s) (segsRate prev s) s')
  | [], _, _, _, _ => by simp only [List.nil_append, segsOKD, segsLast, segsW, segsRate, Bool.true_and]
  | (top, r) :: rest, s', _, _, _ => by
      simp only [List.cons_append, segsOKD, segsLast, segsW, segsRate, segsOKD_append D v Nr rest s' top,
        Bool.and_assoc]

theorem segsSumD_append (D : ℕ) (Nr PB c : ℚ) (J : ℕ) : ∀ (s s' : List (ℕ × ℚ)) (lo : ℕ),
    segsSumD D Nr PB c J lo (s ++ s') = segsSumD D Nr PB c J lo s + segsSumD D Nr PB c J (segsLast lo s) s'
  | [], _, _ => by simp only [List.nil_append, segsSumD, segsLast, zero_add]
  | (top, _) :: rest, s', _ => by
      simp only [List.cons_append, segsSumD, segsLast, segsSumD_append D Nr PB c J rest s' top, add_assoc]

/-- Two chunks in a row are a chunk. -/
theorem checkChunkLD_append {D v H b a N : ℕ} {B cN : ℚ} {J : ℕ} {st st' st'' : ℕ × ℚ × ℚ}
    {s s' : List (ℕ × ℚ)} {S S' : ℚ} (h : checkChunkLD D v H b a N B cN J st s st' S = true)
    (h' : checkChunkLD D v H b a N B cN J st' s' st'' S' = true) :
    checkChunkLD D v H b a N B cN J st (s ++ s') st'' (S + S') = true := by
  simp only [checkChunkLD, Bool.and_eq_true, decide_eq_true_eq] at h h' ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := h'
  rw [segsOKD_append, segsLast_append, segsW_append, segsRate_append, segsSumD_append, h2, h3, h4,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨h1, g1⟩, g2⟩, g3⟩, g4⟩, add_le_add h5 g5⟩

/-- The small-route check from its segments checked chunk by chunk. -/
theorem checkSmallLD_of_chunks {D v H b a N qh : ℕ} {segs : List (ℕ × ℚ)} {cthr B cN : ℚ} {J : ℕ}
    {st st' : ℕ × ℚ × ℚ} {S : ℚ} (h : checkChunkLD D v H b a N B cN J st segs st' S = true)
    (he : checkSmallEndD D v H b N qh segs cthr B cN J st st' S = true) :
    checkSmallLD D v H b a N qh segs cthr B cN J = true := by
  obtain ⟨lo, W, r0⟩ := st
  simp only [checkChunkLD, checkSmallEndD, Bool.and_eq_true, decide_eq_true_eq] at h he
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h5⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩, g12⟩ := he
  subst e1 e2
  cases segs with
  | nil => simp only [List.head?_nil, Option.map_none, reduceCtorEq] at e3
  | cons x rest =>
    obtain ⟨top, r⟩ := x
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at e3
    subst e3
    simp only [checkSmallLD, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, h1⟩, h2.trans e4⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩, by linarith⟩

end leanSphincs.Security.ForsPotential

end
