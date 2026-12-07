module

public import leanSphincs.Proof.Checkers.Covers

@[expose] public section

section

/-! **Helpers for the certificates rebuilt from their scalars**: the entries of a Poisson table
(`poisGo`). -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-! ### Tables -/

/-- The entries of a Poisson table after the first: `p (n + 1) = ⌈p n · m / ((n + 1) 2^64)⌉`. -/
def poisGo (m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, n, p =>
      ((p * m + ((n + 1) * 2 ^ 64 - 1)) / ((n + 1) * 2 ^ 64)) ::
        poisGo m k (n + 1) ((p * m + ((n + 1) * 2 ^ 64 - 1)) / ((n + 1) * 2 ^ 64))

end leanSphincs.Security.H0

end

section

/-! **Certificates checked by construction.** What the constructions of `Certificates/BuildLevels.lean`
(`buildOptD`, `buildOptND`) share whatever the digest size: the table of the exponential bound, which
keeps 128 bits (`hZ`), and the scalar conditions that the kernel evaluates beside a construction
(`buildOk`, `buildOkN`, `buildOkPT`). A Poisson table rebuilt by `poisOf` passes the steps of
`checkPT` by construction (`checkPT_poisOf`), and `expLow` is evaluated in integers (`expLow_eq`). -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The numerators of `hBound` over `2^128`, `n ≤ n1`, with `E = ⌈(eC - 1) 2^128⌉`. -/
def hZ (H k a n1 : ℕ) (θ A2 : ℚ) (E : ℤ) : List ℤ :=
  zipTab n1 (fun x y : ℕ => min E
    (cdivZ ((θ.num * A2.den * ((x ^ k : ℕ) : ℤ) * p2 H + A2.num * θ.den * ((y ^ k : ℕ) : ℤ)) * 2 ^ 128)
      (θ.den * A2.den * p2 (2 * H + 128 * k)))) (P1L a) (P2L a)

theorem hZ_bound {H k a n1 n : ℕ} {o : OptF} {E : ℤ} (hE : o.eC - 1 ≤ (E : ℚ) / 2 ^ 128) (hn1 : n1 ≤ 255)
    (hn : n < n1 + 1) : hBound H k a o n ≤ ((hZ H k a n1 o.θ o.A2 E).getD n 0 : ℚ) / 2 ^ 128 := by
  have l1 : n1 + 1 ≤ (P1L a).length := by rw [length_P1L]; omega
  have l2 : n1 + 1 ≤ (P2L a).length := by rw [length_P2L]; omega
  rw [hZ, getD_zipTab (a := 0) (b := 0) l1 l2 hn, min_overP, hBound, getD_tab (P1L_eq a) (by omega),
    getD_tab (P2L_eq a) (by omega)]
  have hθ : (o.θ : ℚ) = o.θ.num / o.θ.den := (Rat.num_div_den o.θ).symm
  have hA : (o.A2 : ℚ) = o.A2.num / o.A2.den := (Rat.num_div_den o.A2).symm
  apply min_le_min hE
  apply le_cdivZ_div (mul_pos (mul_pos (by exact_mod_cast o.θ.den_pos) (by exact_mod_cast o.A2.den_pos)) (p2_pos _))
  conv_lhs => rw [hθ, hA]
  unfold κQ; simp only [tab_pow]; push_cast
  have : (0 : ℚ) < o.θ.den := by exact_mod_cast o.θ.den_pos
  have : (0 : ℚ) < o.A2.den := by exact_mod_cast o.A2.den_pos
  field_simp; ring

/-! ### Options -/

/-- What `checkOptF` needs beyond the construction. -/
def buildOk (t : PoisT) (o : OptF) : Bool :=
  decide (0 < o.c1) && decide (0 < o.θ) && decide (0 ≤ o.cthr) && decide (o.θ * o.c1 < 2 ^ o.s) &&
    decide (1 ≤ t.n1) && decide (t.n1 ≤ 255) && decide (0 ≤ o.gt.getD 0 0) && decide (0 ≤ o.ht.getD 0 0) &&
    decide (0 ≤ o.Eg) && decide (0 ≤ o.Ee)

/-! ### Near certificates -/

/-- What `checkOptN` needs beyond the construction. -/
def buildOkN (t : PoisT) (o : OptN) : Bool :=
  decide (1 ≤ t.n1) && decide (t.n1 ≤ 255) && decide (0 ≤ o.nt.getD 0 0)

/-! ### Poisson tables -/

theorem length_poisGo (m : ℕ) : ∀ (k n p : ℕ), (poisGo m k n p).length = k
  | 0, _, _ => rfl
  | k + 1, n, _ => by simp only [poisGo, List.length_cons, length_poisGo m k (n + 1)]

/-- Each entry of a rebuilt table passes the step of `checkPT` to the next. -/
theorem poisGo_step (m : ℕ) : ∀ (k n p i : ℕ), i < k →
    (p :: poisGo m k n p).getD i 0 * m ≤ (p :: poisGo m k n p).getD (i + 1) 0 * ((n + i + 1) * 2 ^ 64)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, p, 0, _ => by
      simp only [poisGo, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      exact le_ceilDiv _ _ (by positivity)
  | k + 1, n, p, i + 1, h => by
      have := poisGo_step m k (n + 1) ((p * m + ((n + 1) * 2 ^ 64 - 1)) / ((n + 1) * 2 ^ 64)) i (by omega)
      simp only [poisGo, List.getD_cons_succ] at this ⊢
      rwa [show n + (i + 1) + 1 = n + 1 + i + 1 by omega]

/-- The Poisson table of rate `m / 2^64` with entries `0, …, n1 + 1`, precision `P`, `J + 1` terms
of the exponential series and first weight `p0` (with `p0 ≥ 2^P / expLow μ̄ J P` given instead of
computed: `checkPT` checks it). -/
def poisOf (m P J n1 p0 : ℕ) : PoisT := ⟨m, P, J, p0 :: poisGo m (n1 + 1) 0 p0⟩

/-- What `checkPT` needs beyond the construction: the first weight, through `expLowN`. -/
def buildOkPT (t : PoisT) : Bool :=
  decide (2 ^ t.P * 2 ^ t.P ≤ t.pm.getD 0 0 * expLowN t.m (2 ^ 64) t.P t.J 0 (2 ^ t.P) 0) && decide (t.r < 1)

/-- **A rebuilt Poisson table passes `checkPT`.** -/
theorem checkPT_poisOf {m P J n1 p0 : ℕ} (h : buildOkPT (poisOf m P J n1 p0) = true) :
    checkPT (poisOf m P J n1 p0) = true := by
  simp only [buildOkPT, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [checkPT, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, fun n hn => ?_⟩, h.2⟩
  · show 2 ≤ (_ :: poisGo _ _ _ _).length
    simp only [List.length_cons, length_poisGo]; omega
  · rw [expLow_eq (by positivity) (show (poisOf m P J n1 p0).mu = (m : ℚ) / ((2 ^ 64 : ℕ) : ℚ) by
      simp only [PoisT.mu, poisOf, Nat.cast_pow, Nat.cast_ofNat])]
    have h1 : ((2 ^ (poisOf m P J n1 p0).P * 2 ^ (poisOf m P J n1 p0).P : ℕ) : ℚ) ≤
        (((poisOf m P J n1 p0).pm.getD 0 0 * expLowN (poisOf m P J n1 p0).m (2 ^ 64) (poisOf m P J n1 p0).P
          (poisOf m P J n1 p0).J 0 (2 ^ (poisOf m P J n1 p0).P) 0 : ℕ) : ℚ) := by exact_mod_cast h.1
    push_cast at h1
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    exact h1
  · have hl : (poisOf m P J n1 p0).pm.length = n1 + 2 := by
      show (_ :: poisGo _ _ _ _).length = _
      simp only [List.length_cons, length_poisGo]
    have := poisGo_step m (n1 + 1) 0 p0 n (by omega)
    rw [show 0 + n + 1 = n + 1 by omega] at this
    exact this

end leanSphincs.Security.H0

end
