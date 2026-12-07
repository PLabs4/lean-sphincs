module

public import leanSphincs.Proof.Seed.Coupling
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import leanSphincs.Proof.Scheme.Uniform

@[expose] public section

/-!
# Proof of seed: resampling a uniform table

Generic facts about a uniform table `g : D → R` on a finite type:

* `evalDist_overwrite`: overwriting `g` on the image of an injective `ι : J → D` with an
  independent uniform `u : J → R` leaves it uniform;
* `probEvent_point`: one entry of a uniform table is uniform;
* `probEvent_fresh_pair`: two entries of a set `A`, chosen by reading `g` only outside `A`,
  collide in their first `n` bytes with probability at most `2^-D` when they differ.

In the comments of this file `n` is `hashBytes`, the bytes of a hash value (18), and `D = 8 n` is
`digestBits`, its bits. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame.Resample

variable [Params]

section Overwrite

variable {J D R : Type} [Fintype J] [Fintype D] [Fintype R] [Nonempty R] [DecidableEq J]
  [DecidableEq D] [DecidableEq R]

/-- `g` with the entry at `ι j` replaced by `u j`, for every `j`. -/
noncomputable def overwrite (ι : J → D) (g : D → R) (u : J → R) : D → R :=
  fun d => @dite R (∃ j, ι j = d) (Classical.propDecidable _)
    (fun h => u (Classical.choose h)) (fun _ => g d)

theorem overwrite_apply {ι : J → D} (hι : Function.Injective ι) (g : D → R) (u : J → R) (j : J) :
    overwrite ι g u (ι j) = u j := by
  have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
  rw [overwrite, dite_eq_left h]
  exact congrArg u (hι (Classical.choose_spec h))

theorem overwrite_apply_of_not {ι : J → D} (g : D → R) (u : J → R) {d : D}
    (hd : ∀ j, ι j ≠ d) : overwrite ι g u d = g d := by
  rw [overwrite, dite_eq_right (fun ⟨j, hj⟩ => hd j hj)]

theorem overwrite_overwrite {ι : J → D} (hι : Function.Injective ι) (target : D → R)
    (g : D → R) (u : J → R) (h : overwrite ι g u = target) :
    g = overwrite ι target (g ∘ ι) ∧ u = target ∘ ι := by
  constructor
  · funext d
    by_cases hd : ∃ j, ι j = d
    · obtain ⟨j, rfl⟩ := hd
      rw [overwrite_apply hι]
      rfl
    · push Not at hd
      rw [overwrite_apply_of_not _ _ hd, ← h, overwrite_apply_of_not _ _ hd]
  · funext j
    rw [Function.comp_apply, ← h, overwrite_apply hι]

/-- The fibre of `overwrite` over a table has one element per value of the overwritten entries. -/
theorem card_overwrite_fiber {ι : J → D} (hι : Function.Injective ι) (target : D → R) :
    (Finset.univ.filter fun p : (D → R) × (J → R) => overwrite ι p.1 p.2 = target).card =
      Fintype.card (J → R) := by
  have himage : (Finset.univ.filter fun p : (D → R) × (J → R) => overwrite ι p.1 p.2 = target) =
      Finset.univ.image (fun v : J → R => (overwrite ι target v, target ∘ ι)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨hg, hu⟩ := overwrite_overwrite hι target p.1 p.2 h
      exact ⟨p.1 ∘ ι, by rw [← hg, ← hu]⟩
    · rintro ⟨v, hv⟩
      rw [← hv]
      show overwrite ι (overwrite ι target v) (target ∘ ι) = target
      funext d
      by_cases hd : ∃ j, ι j = d
      · obtain ⟨j, rfl⟩ := hd
        rw [overwrite_apply hι]
        rfl
      · push Not at hd
        rw [overwrite_apply_of_not _ _ hd, overwrite_apply_of_not _ _ hd]
  rw [himage, Finset.card_image_of_injective, Finset.card_univ]
  intro v v' h
  have h1 := congrArg Prod.fst h
  funext j
  have := congrFun h1 (ι j)
  simp only [overwrite_apply hι] at this
  exact this

variable [SampleableType (D → R)] [SampleableType (J → R)]

/-- Overwriting a uniform table on the image of an injective map with independent uniform values
leaves it uniform. -/
theorem evalDist_overwrite {ι : J → D} (hι : Function.Injective ι) :
    (do
      let g ← ($ᵗ (D → R) : ProbComp (D → R))
      let u ← ($ᵗ (J → R) : ProbComp (J → R))
      pure (overwrite ι g u)) =ᵈ ($ᵗ (D → R) : ProbComp (D → R)) := by
  let : SampleableType ((D → R) × (J → R)) := SampleableType.ofFintype _
  have hpair := leanSphincs.Security.SeedCoupling.evalDist_independent_uniform_pair (α := D → R)
    (β := J → R)
  calc (do
        let g ← ($ᵗ (D → R) : ProbComp (D → R))
        let u ← ($ᵗ (J → R) : ProbComp (J → R))
        pure (overwrite ι g u) : ProbComp (D → R))
      =ᵈ ((fun p : (D → R) × (J → R) => overwrite ι p.1 p.2) <$> (do
          let g ← ($ᵗ (D → R) : ProbComp (D → R))
          let u ← ($ᵗ (J → R) : ProbComp (J → R))
          pure (g, u)) : ProbComp (D → R)) := by simp [map_bind]
    _ =ᵈ ((fun p : (D → R) × (J → R) => overwrite ι p.1 p.2) <$>
          ($ᵗ ((D → R) × (J → R)) : ProbComp _)) := hpair.map _
    _ =ᵈ _ := leanSphincs.Security.SeedCoupling.evalDist_map_uniform_of_fiber _ _
          (card_overwrite_fiber hι)

/-- Averaging a continuation over a uniform table equals averaging it over the overwritten table. -/
theorem evalDist_overwrite_bind {α : Type} {ι : J → D} (hι : Function.Injective ι)
    (k : (D → R) → ProbComp α) :
    (do
      let g ← ($ᵗ (D → R) : ProbComp (D → R))
      let u ← ($ᵗ (J → R) : ProbComp (J → R))
      k (overwrite ι g u)) =ᵈ (($ᵗ (D → R) : ProbComp (D → R)) >>= k) := by
  have h := evalDist_overwrite (R := R) hι
  calc _ =ᵈ ((do
          let g ← ($ᵗ (D → R) : ProbComp (D → R))
          let u ← ($ᵗ (J → R) : ProbComp (J → R))
          pure (overwrite ι g u)) >>= k) := by simp [bind_assoc]
    _ =ᵈ _ := h.bind_left k

end Overwrite

/-- A bound for every continuation bounds the bind. -/
theorem probEvent_bind_le {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (event : β → Prop)
    (bound : ℝ≥0∞) (h : ∀ a, Pr{let x ← k a}[event x] ≤ bound) : Pr{let x ← p >>= k}[event x] ≤ bound := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' a, Pr{let x ← p}[x = a] * bound := tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ ≤ bound := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)

section Point

variable {D R : Type} [DecidableEq D] [Fintype D] [Fintype R] [Nonempty R]
  [SampleableType R] [SampleableType (D → R)]

/-- One entry of a uniform table is uniform. -/
theorem evalDist_point (a : D) :
    ((fun g : D → R => g a) <$> ($ᵗ (D → R) : ProbComp (D → R))) =ᵈ ($ᵗ R : ProbComp R) := by
  have h := (uniformSample_bind_update_evalDistEq (D := D) (R := R) a).map (fun g => g a)
  simp only [map_bind, map_pure, Function.update_self] at h
  refine h.symm.trans ?_
  conv_rhs => rw [← bind_pure ($ᵗ R : ProbComp R)]
  refine EvalDistEq.bind_right _ fun u => ?_
  exact OracleComp.EvalDistEq.bind_const _ _

theorem probEvent_point (a : D) (event : R → Prop) :
    Pr{let g ← ($ᵗ (D → R) : ProbComp (D → R))}[event (g a)] =
      Pr{let x ← ($ᵗ R : ProbComp R)}[event x] := by
  rw [← (evalDist_point (D := D) a).prEvent_eq event, prEvent_map]

end Point

theorem card_digest : Fintype.card Digest = 2 ^ digestBits := by
  simp [digestBits]

/-- A uniform output hits a given digest in its first `n` bytes with probability `2^-D`. -/
theorem probEvent_truncate_eq (c : Digest) :
    Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[truncateHash u = c] =
      (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  have h := probEvent_uniform_truncateHash_mem ({c} : Finset Digest)
  rw [Finset.card_singleton, card_digest] at h
  calc Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[truncateHash u = c]
      = Pr{let u ←
          ($ᵗ HashOutput : ProbComp HashOutput)}[truncateHash u ∈ ({c} : Finset Digest)] :=
        prEvent_congr _ _ _ fun u => Finset.mem_singleton.symm
    _ = _ := by rw [h, Nat.cast_one, one_div, Nat.cast_pow, Nat.cast_ofNat]

section Pair

variable {D : Type} [DecidableEq D] [Fintype D] [SampleableType (D → HashOutput)]

/-- Two given entries of a uniform table collide in their first `n` bytes with probability at most
`2^-D`. -/
theorem probEvent_pair_le {a b : D} (hab : a ≠ b) :
    Pr{let g ←
      ($ᵗ (D → HashOutput) : ProbComp (D → HashOutput))}[truncateHash (g a) = truncateHash (g b)] ≤ (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  have h := (uniformSample_bind_update_evalDistEq (D := D) (R := HashOutput) a).map
    (fun g => (g a, g b))
  simp only [map_bind, map_pure, Function.update_self, Function.update_of_ne (Ne.symm hab)] at h
  rw [← prEvent_map ($ᵗ (D → HashOutput) : ProbComp (D → HashOutput)) (fun g => (g a, g b))
      (fun p : HashOutput × HashOutput => truncateHash p.1 = truncateHash p.2),
    h.symm.prEvent_eq,
    (OracleComp.EvalDistEq.bind_bind_swap _ _ _).prEvent_eq]
  refine probEvent_bind_le _ _ _ _ fun g => ?_
  rw [show (($ᵗ HashOutput : ProbComp HashOutput) >>= fun u =>
      (pure (u, g b) : ProbComp (HashOutput × HashOutput))) =
      (fun u => (u, g b)) <$> ($ᵗ HashOutput : ProbComp HashOutput) by rw [bind_pure_comp],
    prEvent_map]
  exact le_of_eq (probEvent_truncate_eq (truncateHash (g b)))

/-- Two entries of a set `A`, each chosen by reading the table only outside `A`, collide in
their first `n` bytes, while different, with probability at most `2^-D`. -/
theorem probEvent_fresh_pair (A : D → Prop) (X Y : (D → HashOutput) → D)
    (hX : ∀ g, A (X g)) (hY : ∀ g, A (Y g))
    (hXdep : ∀ g g', (∀ d, ¬A d → g d = g' d) → X g = X g')
    (hYdep : ∀ g g', (∀ d, ¬A d → g d = g' d) → Y g = Y g') :
    Pr{let g ←
      ($ᵗ (D → HashOutput) : ProbComp (D → HashOutput))}[X g ≠ Y g ∧ truncateHash (g (X g)) = truncateHash (g (Y g))] ≤ (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  classical
  let : SampleableType ({d // A d} → HashOutput) := SampleableType.ofFintype _
  have hι : Function.Injective (Subtype.val : {d // A d} → D) := Subtype.val_injective
  have hagree : ∀ (g : D → HashOutput) (u : {d // A d} → HashOutput) (d : D), ¬A d →
      overwrite Subtype.val g u d = g d := by
    intro g u d hd
    exact overwrite_apply_of_not g u (fun j hj => hd (hj ▸ j.2))
  rw [← (evalDist_overwrite (R := HashOutput) hι).prEvent_eq]
  refine probEvent_bind_le _ _ _ _ fun g => ?_
  have hX' : ∀ u, X (overwrite Subtype.val g u) = X g :=
    fun u => hXdep _ _ (fun d hd => hagree g u d hd)
  have hY' : ∀ u, Y (overwrite Subtype.val g u) = Y g :=
    fun u => hYdep _ _ (fun d hd => hagree g u d hd)
  rw [show (($ᵗ ({d // A d} → HashOutput) : ProbComp _) >>= fun u =>
      (pure (overwrite Subtype.val g u) : ProbComp (D → HashOutput))) =
      (fun u => overwrite Subtype.val g u) <$> ($ᵗ ({d // A d} → HashOutput) : ProbComp _) by
    rw [bind_pure_comp], prEvent_map]
  by_cases hxy : X g = Y g
  · refine le_trans (le_of_eq ?_) zero_le
    rw [OracleComp.prEvent_eq_zero_iff]
    intro u _ hu
    simp only [hX', hY'] at hu
    exact hu.1 hxy
  · have hne : (⟨X g, hX g⟩ : {d // A d}) ≠ ⟨Y g, hY g⟩ := fun h => hxy (congrArg Subtype.val h)
    have hXv : ∀ u : {d // A d} → HashOutput,
        overwrite Subtype.val g u (X g) = u ⟨X g, hX g⟩ :=
      fun u => overwrite_apply hι g u ⟨X g, hX g⟩
    have hYv : ∀ u : {d // A d} → HashOutput,
        overwrite Subtype.val g u (Y g) = u ⟨Y g, hY g⟩ :=
      fun u => overwrite_apply hι g u ⟨Y g, hY g⟩
    refine le_trans (le_of_eq (prEvent_congr _ _ _ fun u => ?_)) (probEvent_pair_le hne)
    simp only [hX', hY', hXv, hYv]
    exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩

end Pair

end leanSphincs.SeedGame.Resample
