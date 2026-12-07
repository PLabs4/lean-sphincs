module

public import leanSphincs.Proof.Transfer.RomComm
public import leanSphincs.Proof.Transfer.Fold
public import leanSphincs.Proof.Transfer.Prob

@[expose] public section

/-!
# One long random oracle on tagged inputs is two independent random oracles

The transfer of the sponge (`Common.transfer`) gives a random-oracle model with one oracle, on the
tagged inputs `X ⊕ Y` of the two functions, whose answers are the sponge's whole output `W`. A
scheme's proof lives in another model: two independent random oracles `X → A` and `Y → W₂`, where
the first function's answer is only a part of the sponge's output (`W ≃ A × B`: for Keccak-256 the
first 32 of its 126 bytes) and the second's is the whole output read through a bijection
(`W ≃ W₂`). This file moves a game from the first model to the second.

A game is a computation with both kinds of query (`MixedSpec`): the honest parties' queries of the
two functions (`NarrowSpec`), and an adversary's queries of the long oracle. It is run

* in the long model (`mixedToWide`): a query `x` of the first function reads the `A` part of the
  long oracle at `.inl x`, a query `y` of the second reads the long oracle at `.inr y`;
* in the two-oracle model (`mixedToNarrow`): the honest queries are the two oracles', and a long
  query at `.inl x` is the first oracle's answer at `x` completed by a `B` part that the adversary
  samples itself, once per `x` (its state is the table of these parts), a long query at `.inr y`
  the second oracle's answer.

`mixed_wide_evalDistEq_narrow`: the two runs have one distribution. The proof goes through a model
with three random oracles, the two and one for the `B` parts (`ThreeSpec`):

* the long oracle is the three, the first and the third always asked together
  (`wide_evalDistEq_three`), a projection of the caches;
* an honest query of the first function then asks the third oracle too and discards the answer; a
  discarded random-oracle query changes no output distribution, wherever it stands
  (`run'_simulateQ_dummy`, from the commutation of random-oracle queries,
  `Common.run_query_bind_evalDistEq`), so the honest queries may leave the third oracle alone
  (`three_dummy_evalDistEq`);
* the third oracle, now asked by the adversary only, is a table of the adversary's
  (`narrow_evalDistEq_three`), a rearrangement of the caches.

This file is not leanVM's, whose one hash function fills the sponge's output read through a
bijection (`Common.SufCma.romRun_toK`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

/-! ## Discarded random-oracle queries -/

section Dummy

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)]

/-- A hash query among coins and hashes. -/
theorem hq_eq (t : ι) : hq (hs := hs) t = liftM ((unifSpec + hs).query (.inr t)) := rfl

/-- **A discarded random-oracle query changes no output distribution.** -/
theorem run'_hq_bind_evalDistEq {α : Type} (t : ι) (oa : OracleComp (unifSpec + hs) α)
    (c : hs.QueryCache) :
    (simulateQ hs.romImpl (hq t >>= fun _ ↦ oa)).run' c =ᵈ (simulateQ hs.romImpl oa).run' c := by
  have h := (run_query_bind_evalDistEq t oa c).map Prod.fst
  rw [StateT.run'_eq, StateT.run'_eq]
  refine h.trans ?_
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure,
    run_hq]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun z ↦ EvalDistEq.bind_const _ _

/-- **Discarded random-oracle queries after the steps of a simulation change no output
distribution**: if `impl' t` is `impl t` followed by a discarded hash query `d t` (or by nothing),
the two simulations of a computation, run in the random-oracle model, have one output
distribution. -/
theorem run'_simulateQ_dummy {κ : Type} {spec : OracleSpec.{0, 0} κ} {α : Type}
    (impl impl' : QueryImpl spec (OracleComp (unifSpec + hs))) (d : κ → Option ι)
    (h : ∀ t, impl' t = impl t >>= fun u ↦
      match d t with
      | some s => hq s >>= fun _ ↦ pure u
      | none => pure u)
    (Y : OracleComp spec α) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (simulateQ impl' Y)).run' c =ᵈ
      (simulateQ hs.romImpl (simulateQ impl Y)).run' c := by
  induction Y using OracleComp.inductionOn generalizing c with
  | pure a => simp only [simulateQ_pure]; exact EvalDistEq.rfl
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    change (simulateQ hs.romImpl (impl' t >>= fun u ↦ simulateQ impl' (k u))).run' c =ᵈ
      (simulateQ hs.romImpl (impl t >>= fun u ↦ simulateQ impl (k u))).run' c
    rw [h t, bind_assoc, simulateQ_bind, simulateQ_bind, StateT.run'_eq, StateT.run'_eq,
      StateT.run_bind, StateT.run_bind, map_bind, map_bind]
    refine EvalDistEq.bind_right _ fun z ↦ ?_
    rw [← StateT.run'_eq, ← StateT.run'_eq]
    rcases d t with _ | s
    · simp only [pure_bind]
      exact ih z.1 z.2
    · simp only [bind_assoc, pure_bind]
      exact (run'_hq_bind_evalDistEq s _ z.2).trans (ih z.1 z.2)

end Dummy

/-! ## The models -/

section Split

variable {X Y A B W W₂ : Type} [DecidableEq X] [DecidableEq Y]
  [SampleableType A] [SampleableType B] [SampleableType W] [SampleableType W₂]

/-- The two oracles of the scheme: the first function, with answers in `A`, and the second, with
answers in `W₂`. -/
abbrev NarrowSpec (X Y A W₂ : Type) := (X →ₒ A) + (Y →ₒ W₂)

/-- The long oracle: both functions on tagged inputs, with answers in `W`. -/
abbrev WideSpec (X Y W : Type) := (X ⊕ Y) →ₒ W

/-- The two oracles and a third for the `B` parts of the first function's long answers. -/
abbrev ThreeSpec (X Y A B W₂ : Type) := NarrowSpec X Y A W₂ + (X →ₒ B)

/-- A game's queries: coins, the honest parties' queries of the two functions, and an adversary's
queries of the long oracle. -/
abbrev MixedSpec (X Y A W W₂ : Type) := unifSpec + (NarrowSpec X Y A W₂ + WideSpec X Y W)

variable (j : W ≃ A × B) (e₂ : W ≃ W₂)

/-- **A game read in the long model**: an honest query of the first function is the `A` part of the
long oracle's answer, one of the second the long oracle's answer read through `e₂`. -/
def mixedToWide : QueryImpl (MixedSpec X Y A W W₂) (OracleComp (unifSpec + WideSpec X Y W))
  | .inl n => liftM ((unifSpec + WideSpec X Y W).query (.inl n))
  | .inr (.inl (.inl x)) => (fun w : W ↦ (j w).1) <$> hq (hs := WideSpec X Y W) (.inl x)
  | .inr (.inl (.inr y)) => (fun w : W ↦ e₂ w) <$> hq (hs := WideSpec X Y W) (.inr y)
  | .inr (.inr t) => hq (hs := WideSpec X Y W) t

/-- A game read in the three-oracle model: a long query of the first function asks the first and
the third oracles, one of the second asks the second. An honest query of the first function asks the
first oracle, and, with `dummy`, the third too, discarding its answer. -/
def mixedToThree (dummy : Bool) :
    QueryImpl (MixedSpec X Y A W W₂) (OracleComp (unifSpec + ThreeSpec X Y A B W₂))
  | .inl n => liftM ((unifSpec + ThreeSpec X Y A B W₂).query (.inl n))
  | .inr (.inl (.inl x)) =>
      hq (hs := ThreeSpec X Y A B W₂) (.inl (.inl x)) >>= fun a ↦
        if dummy then hq (hs := ThreeSpec X Y A B W₂) (.inr x) >>= fun _ ↦ pure a else pure a
  | .inr (.inl (.inr y)) => hq (hs := ThreeSpec X Y A B W₂) (.inl (.inr y))
  | .inr (.inr (.inl x)) =>
      hq (hs := ThreeSpec X Y A B W₂) (.inl (.inl x)) >>= fun a ↦
        hq (hs := ThreeSpec X Y A B W₂) (.inr x) >>= fun b ↦ pure (j.symm (a, b))
  | .inr (.inr (.inr y)) =>
      (fun u : W₂ ↦ e₂.symm u) <$> hq (hs := ThreeSpec X Y A B W₂) (.inl (.inr y))

/-- **A game read in the two-oracle model**: the honest queries are the two oracles'; a long query
of the first function is the first oracle's answer completed by a `B` part from the table in the
state, sampled at the first use; a long query of the second is the second oracle's answer. -/
def mixedToNarrow :
    QueryImpl (MixedSpec X Y A W W₂)
      (StateT (X →ₒ B).QueryCache (OracleComp (unifSpec + NarrowSpec X Y A W₂)))
  | .inl n => StateT.mk fun c ↦
      (·, c) <$> liftM ((unifSpec + NarrowSpec X Y A W₂).query (.inl n))
  | .inr (.inl t) => StateT.mk fun c ↦ (·, c) <$> hq (hs := NarrowSpec X Y A W₂) t
  | .inr (.inr (.inl x)) => StateT.mk fun c ↦
      hq (hs := NarrowSpec X Y A W₂) (.inl x) >>= fun a ↦
        match c x with
        | some b => pure (j.symm (a, b), c)
        | none => (liftM ($ᵗ B) : OracleComp (unifSpec + NarrowSpec X Y A W₂) B) >>= fun b ↦
            pure (j.symm (a, b), c.cacheQuery x b)
  | .inr (.inr (.inr y)) => StateT.mk fun c ↦
      (fun u : W₂ ↦ (e₂.symm u, c)) <$> hq (hs := NarrowSpec X Y A W₂) (.inr y)

/-! ## The long oracle is the three oracles -/

/-- The long oracle's cache that a three-oracle cache stands for. -/
def threeToWideCache (c : (ThreeSpec X Y A B W₂).QueryCache) : (WideSpec X Y W).QueryCache :=
  QueryCache.ofFn fun t ↦
    match t with
    | .inl x =>
      match c (.inl (.inl x)), c (.inr x) with
      | some a, some b => some (j.symm (a, b))
      | _, _ => none
    | .inr y => (c (.inl (.inr y))).map fun u : W₂ ↦ e₂.symm u

/-- The first and the third oracles are cached at the same points. -/
def PairedCache (c : (ThreeSpec X Y A B W₂).QueryCache) : Prop :=
  ∀ x, c (.inl (.inl x)) = none ↔ c (.inr x) = none

omit [DecidableEq X] [DecidableEq Y] [SampleableType A] [SampleableType B] [SampleableType W]
  [SampleableType W₂] in
theorem threeToWideCache_empty :
    threeToWideCache j e₂ (∅ : (ThreeSpec X Y A B W₂).QueryCache) = ∅ := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with x | y <;> rfl

omit [SampleableType A] [SampleableType B] [SampleableType W] [SampleableType W₂] in
theorem threeToWideCache_cacheQuery_pair (c : (ThreeSpec X Y A B W₂).QueryCache) (x : X) (a : A)
    (b : B) :
    threeToWideCache j e₂ ((c.cacheQuery (.inl (.inl x)) a).cacheQuery (.inr x) b) =
      (threeToWideCache j e₂ c).cacheQuery (.inl x) (j.symm (a, b)) := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with x' | y
  · by_cases h : x' = x
    · subst h
      simp [threeToWideCache]
    · have h1 : (Sum.inl x' : X ⊕ Y) ≠ Sum.inl x := fun h' ↦ h (Sum.inl.inj h')
      have h2 : (Sum.inr x' : (X ⊕ Y) ⊕ X) ≠ Sum.inr x := fun h' ↦ h (Sum.inr.inj h')
      have h3 : (Sum.inl (Sum.inl x') : (X ⊕ Y) ⊕ X) ≠ Sum.inl (Sum.inl x) :=
        fun h' ↦ h (Sum.inl.inj (Sum.inl.inj h'))
      rw [QueryCache.cacheQuery_of_ne _ _ h1]
      simp only [threeToWideCache, QueryCache.ofFn_apply]
      rw [QueryCache.cacheQuery_of_ne _ _ h2, QueryCache.cacheQuery_of_ne _ _ (by simp),
        QueryCache.cacheQuery_of_ne _ _ h3, QueryCache.cacheQuery_of_ne _ _ (by simp)]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    simp only [threeToWideCache, QueryCache.ofFn_apply]
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]

omit [SampleableType A] [SampleableType B] [SampleableType W] [SampleableType W₂] in
theorem threeToWideCache_cacheQuery_snd (c : (ThreeSpec X Y A B W₂).QueryCache) (y : Y) (u : W₂) :
    threeToWideCache j e₂ (c.cacheQuery (.inl (.inr y)) u) =
      (threeToWideCache j e₂ c).cacheQuery (.inr y) (e₂.symm u) := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with x | y'
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    simp only [threeToWideCache, QueryCache.ofFn_apply]
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
  · by_cases h : y' = y
    · subst h
      simp [threeToWideCache]
    · have h1 : (Sum.inr y' : X ⊕ Y) ≠ Sum.inr y := fun h' ↦ h (Sum.inr.inj h')
      have h2 : (Sum.inl (Sum.inr y') : (X ⊕ Y) ⊕ X) ≠ Sum.inl (Sum.inr y) :=
        fun h' ↦ h (Sum.inr.inj (Sum.inl.inj h'))
      rw [QueryCache.cacheQuery_of_ne _ _ h1]
      simp only [threeToWideCache, QueryCache.ofFn_apply]
      rw [QueryCache.cacheQuery_of_ne _ _ h2]

omit [SampleableType A] [SampleableType B] [SampleableType W₂] in
theorem pairedCache_cacheQuery_pair {c : (ThreeSpec X Y A B W₂).QueryCache} (hc : PairedCache c)
    (x : X) (a : A) (b : B) :
    PairedCache ((c.cacheQuery (.inl (.inl x)) a).cacheQuery (.inr x) b) := by
  intro x'
  by_cases h : x' = x
  · subst h
    simp
  · have h2 : (Sum.inr x' : (X ⊕ Y) ⊕ X) ≠ Sum.inr x := fun h' ↦ h (Sum.inr.inj h')
    have h3 : (Sum.inl (Sum.inl x') : (X ⊕ Y) ⊕ X) ≠ Sum.inl (Sum.inl x) :=
      fun h' ↦ h (Sum.inl.inj (Sum.inl.inj h'))
    rw [QueryCache.cacheQuery_of_ne _ _ h2, QueryCache.cacheQuery_of_ne _ _ (by simp),
      QueryCache.cacheQuery_of_ne _ _ h3, QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hc x'

omit [SampleableType A] [SampleableType B] [SampleableType W₂] in
theorem pairedCache_cacheQuery_snd {c : (ThreeSpec X Y A B W₂).QueryCache} (hc : PairedCache c)
    (y : Y) (u : W₂) : PairedCache (c.cacheQuery (.inl (.inr y)) u) := by
  intro x
  rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
  exact hc x

/-- The first and third oracles asked together, from a cache where they are cached at the same
points: both cached answers, or two fresh ones. -/
theorem pairStep_eq {γ : Type} {c : (ThreeSpec X Y A B W₂).QueryCache} (hc : PairedCache c)
    (x : X) (f : A → B → γ) :
    (roStep (hs := ThreeSpec X Y A B W₂) (.inl (.inl x)) c >>= fun v ↦
        roStep (hs := ThreeSpec X Y A B W₂) (.inr x) v.2 >>= fun w ↦ pure (f v.1 w.1, w.2)) =
      match c (.inl (.inl x)), c (.inr x) with
      | some a, some b => pure (f a b, c)
      | _, _ => ($ᵗ A) >>= fun a ↦ ($ᵗ B) >>= fun b ↦
          pure (f a b, (c.cacheQuery (.inl (.inl x)) a).cacheQuery (.inr x) b) := by
  rcases hK : c (.inl (.inl x)) with _ | a
  · have hE : c (.inr x) = none := (hc x).mp hK
    rw [roStep_of_none hK, hE]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun a ↦ ?_
    rw [roStep_cacheQuery_of_none hE (by simp) a]
    simp only [bind_assoc, pure_bind]
    rfl
  · rcases hE : c (.inr x) with _ | b
    · exact absurd ((hc x).mpr hE) (by simp [hK])
    · rw [roStep_of_some hK]
      simp only [pure_bind]
      rw [roStep_of_some hE]
      simp only [pure_bind]

/-- A uniform long answer is uniform `A` and `B` parts. -/
theorem uniform_pair_evalDistEq {γ : Type} (F : W → ProbComp γ) :
    (($ᵗ A) >>= fun a ↦ ($ᵗ B) >>= fun b ↦ F (j.symm (a, b))) =ᵈ (($ᵗ W) >>= F) := by
  have h1 : (($ᵗ A) >>= fun a ↦ ($ᵗ B) >>= fun b ↦ F (j.symm (a, b))) =
      ((fun p : A × B ↦ j.symm p) <$> ($ᵗ (A × B))) >>= F := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [bind_assoc, pure_bind, bind_map_left]
  rw [h1]
  exact EvalDistEq.bind_left
    (SampleableType.map_uniformSample_evalDistEq_of_bijective j.symm.bijective) F

/-- The first and third oracles asked together are the long oracle asked at the first function's
input. -/
theorem pairStep_proj {γ : Type} {c : (ThreeSpec X Y A B W₂).QueryCache} (hc : PairedCache c)
    (x : X) (f : A → B → γ) (g : W → γ) (hfg : ∀ a b, f a b = g (j.symm (a, b))) :
    Prod.map id (threeToWideCache j e₂) <$>
        (roStep (hs := ThreeSpec X Y A B W₂) (.inl (.inl x)) c >>= fun v ↦
          roStep (hs := ThreeSpec X Y A B W₂) (.inr x) v.2 >>= fun w ↦ pure (f v.1 w.1, w.2)) =ᵈ
      (fun p ↦ (g p.1, p.2)) <$>
        roStep (hs := WideSpec X Y W) (.inl x) (threeToWideCache j e₂ c) := by
  rw [pairStep_eq hc]
  rcases hK : c (.inl (.inl x)) with _ | a
  · have hE : c (.inr x) = none := (hc x).mp hK
    have hW : threeToWideCache j e₂ c (.inl x) = none := by
      simp [threeToWideCache, hK]
    rw [hE, roStep_of_none hW]
    simp only [map_bind, map_pure, Prod.map_apply, id_eq, threeToWideCache_cacheQuery_pair, hfg]
    exact uniform_pair_evalDistEq j fun w ↦
      pure (g w, (threeToWideCache j e₂ c).cacheQuery (.inl x) w)
  · rcases hE : c (.inr x) with _ | b
    · exact absurd ((hc x).mpr hE) (by simp [hK])
    · have hW : threeToWideCache j e₂ c (.inl x) = some (j.symm (a, b)) := by
        simp [threeToWideCache, hK, hE]
      rw [roStep_of_some hW]
      simp only [map_pure, Prod.map_apply, id_eq, hfg]
      exact EvalDistEq.rfl

/-- The first and third oracles asked together keep them cached at the same points. -/
theorem pairStep_paired {γ : Type} {c : (ThreeSpec X Y A B W₂).QueryCache} (hc : PairedCache c)
    (x : X) (f : A → B → γ) {z}
    (hz : z ∈ support (roStep (hs := ThreeSpec X Y A B W₂) (.inl (.inl x)) c >>= fun v ↦
      roStep (hs := ThreeSpec X Y A B W₂) (.inr x) v.2 >>= fun w ↦ pure (f v.1 w.1, w.2))) :
    PairedCache z.2 := by
  rw [pairStep_eq hc] at hz
  rcases hK : c (.inl (.inl x)) with _ | a
  · have hE : c (.inr x) = none := (hc x).mp hK
    rw [hK, hE] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨a, -, b, -, rfl⟩ := hz
    exact pairedCache_cacheQuery_pair hc x a b
  · rcases hE : c (.inr x) with _ | b
    · exact absurd ((hc x).mpr hE) (by simp [hK])
    · rw [hK, hE] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hc

/-- The second oracle asked is the long oracle asked at the second function's input. -/
theorem sndStep_proj {γ : Type} (c : (ThreeSpec X Y A B W₂).QueryCache) (y : Y) (f : W₂ → γ)
    (g : W → γ) (hfg : ∀ u, f u = g (e₂.symm u)) :
    Prod.map id (threeToWideCache j e₂) <$>
        ((fun p ↦ (f p.1, p.2)) <$> roStep (hs := ThreeSpec X Y A B W₂) (.inl (.inr y)) c) =ᵈ
      (fun p ↦ (g p.1, p.2)) <$>
        roStep (hs := WideSpec X Y W) (.inr y) (threeToWideCache j e₂ c) := by
  rcases hS : c (.inl (.inr y)) with _ | u
  · have hW : threeToWideCache j e₂ c (.inr y) = none := by
      simp [threeToWideCache, hS]
    rw [roStep_of_none hS, roStep_of_none hW]
    simp only [map_bind, map_pure, Prod.map_apply, id_eq, threeToWideCache_cacheQuery_snd, hfg]
    have h := EvalDistEq.bind_left
      (SampleableType.map_uniformSample_evalDistEq_of_bijective e₂.symm.bijective)
      (fun w : W ↦ (pure (g w, (threeToWideCache j e₂ c).cacheQuery (.inr y) w) : ProbComp _))
    rw [bind_map_left] at h
    exact h
  · have hW : threeToWideCache j e₂ c (.inr y) = some (e₂.symm u) := by
      simp [threeToWideCache, hS]
    rw [roStep_of_some hS, roStep_of_some hW]
    simp only [map_pure, Prod.map_apply, id_eq, hfg]
    exact EvalDistEq.rfl

/-- The second oracle asked keeps the first and third cached at the same points. -/
theorem sndStep_paired {c : (ThreeSpec X Y A B W₂).QueryCache} (hc : PairedCache c) (y : Y) {z}
    (hz : z ∈ support (roStep (hs := ThreeSpec X Y A B W₂) (.inl (.inr y)) c)) :
    PairedCache z.2 := by
  rcases hS : c (.inl (.inr y)) with _ | u
  · rw [roStep_of_none hS] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact pairedCache_cacheQuery_snd hc y u
  · rw [roStep_of_some hS] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hc

/-- A coin in the random-oracle model. -/
theorem run_romImpl_coin {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] (n : ℕ) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (liftM ((unifSpec + hs).query (.inl n)))).run c =
      (fun u ↦ (u, c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [simulateQ_spec_query]
  exact roSim.run_apply_inl _ n c

/-- A step of the three-oracle model, with the discarded queries: the first function's queries,
honest or long, ask the first and third oracles together. -/
theorem run_three_fst (x : X) (c : (ThreeSpec X Y A B W₂).QueryCache) :
    (simulateQ (ThreeSpec X Y A B W₂).romImpl
        (mixedToThree (B := B) (W := W) j e₂ true (.inr (.inl (.inl x))))).run c =
      (roStep (hs := ThreeSpec X Y A B W₂) (.inl (.inl x)) c >>= fun v ↦
        roStep (hs := ThreeSpec X Y A B W₂) (.inr x) v.2 >>= fun w ↦ pure (v.1, w.2)) := by
  simp only [mixedToThree, ↓reduceIte, simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure,
    StateT.run_pure]

theorem run_three_wideFst (dummy : Bool) (x : X) (c : (ThreeSpec X Y A B W₂).QueryCache) :
    (simulateQ (ThreeSpec X Y A B W₂).romImpl
        (mixedToThree (B := B) (W := W) j e₂ dummy (.inr (.inr (.inl x))))).run c =
      (roStep (hs := ThreeSpec X Y A B W₂) (.inl (.inl x)) c >>= fun v ↦
        roStep (hs := ThreeSpec X Y A B W₂) (.inr x) v.2 >>= fun w ↦
          pure (j.symm (v.1, w.1), w.2)) := by
  simp only [mixedToThree, simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure,
    StateT.run_pure]

/-- **The long oracle is the three oracles**, the first and the third asked together: a game read
in the three-oracle model, its honest queries of the first function asking the third oracle too,
has the output distribution of the game read in the long model. -/
theorem wide_evalDistEq_three {β : Type} (G : OracleComp (MixedSpec X Y A W W₂) β) :
    (simulateQ (ThreeSpec X Y A B W₂).romImpl (simulateQ (mixedToThree j e₂ true) G)).run' ∅ =ᵈ
      (simulateQ (WideSpec X Y W).romImpl (simulateQ (mixedToWide j e₂) G)).run' ∅ := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    ← threeToWideCache_empty (B := B) j e₂]
  refine run'_simulateQ_evalDistEq_of_inv _ _ PairedCache (threeToWideCache j e₂)
    (fun t s hs z hz ↦ ?_) (fun t s hs ↦ ?_) G ∅ (fun x ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)
  · rcases t with n | (x | y) | (x | y)
    · rw [QueryImpl.apply_compose] at hz
      change z ∈ support ((simulateQ (ThreeSpec X Y A B W₂).romImpl
        (liftM ((unifSpec + ThreeSpec X Y A B W₂).query (.inl n)))).run s) at hz
      rw [run_romImpl_coin, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact hs
    · rw [QueryImpl.apply_compose, run_three_fst] at hz
      exact pairStep_paired hs x (fun a _ ↦ a) hz
    · rw [QueryImpl.apply_compose] at hz
      change z ∈ support ((simulateQ (ThreeSpec X Y A B W₂).romImpl
        (hq (hs := ThreeSpec X Y A B W₂) (.inl (.inr y)))).run s) at hz
      rw [run_hq] at hz
      exact sndStep_paired hs y hz
    · rw [QueryImpl.apply_compose, run_three_wideFst] at hz
      exact pairStep_paired hs x (fun a b ↦ j.symm (a, b)) hz
    · rw [QueryImpl.apply_compose] at hz
      change z ∈ support ((simulateQ (ThreeSpec X Y A B W₂).romImpl
        ((fun u : W₂ ↦ e₂.symm u) <$> hq (hs := ThreeSpec X Y A B W₂) (.inl (.inr y)))).run s) at hz
      rw [simulateQ_map, StateT.run_map, run_hq, support_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact sndStep_paired hs y hz'
  · rcases t with n | (x | y) | (x | y)
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
      change Prod.map id (threeToWideCache j e₂) <$>
          (simulateQ (ThreeSpec X Y A B W₂).romImpl
            (liftM ((unifSpec + ThreeSpec X Y A B W₂).query (.inl n)))).run s =ᵈ
        (simulateQ (WideSpec X Y W).romImpl
          (liftM ((unifSpec + WideSpec X Y W).query (.inl n)))).run (threeToWideCache j e₂ s)
      rw [run_romImpl_coin, run_romImpl_coin, Functor.map_map]
      exact EvalDistEq.rfl
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, run_three_fst]
      change _ =ᵈ (simulateQ (WideSpec X Y W).romImpl
        ((fun w : W ↦ (j w).1) <$> hq (hs := WideSpec X Y W) (.inl x))).run _
      rw [simulateQ_map, StateT.run_map, run_hq]
      exact pairStep_proj j e₂ hs x (fun a _ ↦ a) (fun w ↦ (j w).1) (fun a b ↦ by simp)
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
      change Prod.map id (threeToWideCache j e₂) <$>
          (simulateQ (ThreeSpec X Y A B W₂).romImpl
            (hq (hs := ThreeSpec X Y A B W₂) (.inl (.inr y)))).run s =ᵈ
        (simulateQ (WideSpec X Y W).romImpl
          ((fun w : W ↦ e₂ w) <$> hq (hs := WideSpec X Y W) (.inr y))).run _
      rw [run_hq, simulateQ_map, StateT.run_map, run_hq]
      have h := sndStep_proj j e₂ s y (fun u ↦ u) (fun w ↦ e₂ w) (fun u ↦ by simp)
      simpa using h
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, run_three_wideFst]
      change _ =ᵈ (simulateQ (WideSpec X Y W).romImpl
        (hq (hs := WideSpec X Y W) (.inl x))).run _
      rw [run_hq]
      have h := pairStep_proj j e₂ hs x (fun a b ↦ j.symm (a, b)) (fun w ↦ w) (fun a b ↦ rfl)
      simpa using h
    · rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
      change Prod.map id (threeToWideCache j e₂) <$>
          (simulateQ (ThreeSpec X Y A B W₂).romImpl
            ((fun u : W₂ ↦ e₂.symm u) <$> hq (hs := ThreeSpec X Y A B W₂) (.inl (.inr y)))).run s =ᵈ
        (simulateQ (WideSpec X Y W).romImpl (hq (hs := WideSpec X Y W) (.inr y))).run _
      rw [simulateQ_map, StateT.run_map, run_hq, run_hq]
      have h := sndStep_proj j e₂ s y (fun u ↦ e₂.symm u) (fun w ↦ w) (fun u ↦ rfl)
      simpa using h

/-- **The honest queries may leave the third oracle alone**: a game read in the three-oracle model
has the same output distribution whether or not its honest queries of the first function ask the
third oracle and discard the answer. -/
theorem three_dummy_evalDistEq {β : Type} (G : OracleComp (MixedSpec X Y A W W₂) β) :
    (simulateQ (ThreeSpec X Y A B W₂).romImpl (simulateQ (mixedToThree j e₂ true) G)).run' ∅ =ᵈ
      (simulateQ (ThreeSpec X Y A B W₂).romImpl
        (simulateQ (mixedToThree j e₂ false) G)).run' ∅ := by
  refine run'_simulateQ_dummy (mixedToThree j e₂ false) (mixedToThree j e₂ true)
    (fun t ↦ match t with
      | .inr (.inl (.inl x)) => some (.inr x)
      | _ => none) (fun t ↦ ?_) G ∅
  rcases t with n | (x | y) | (x | y) <;> simp [mixedToThree]

/-! ## The third oracle is a table of the adversary's -/

section AddEquiv

variable {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂] {hs₁ : OracleSpec.{0, 0} ι₁}
  {hs₂ : OracleSpec.{0, 0} ι₂} [∀ t : hs₁.Domain, SampleableType (hs₁.Range t)]
  [∀ t : hs₂.Domain, SampleableType (hs₂.Range t)]

/-- A step of the random oracle on a sum of oracles, at a query of the first, is a step of the
first's random oracle, the caches paired. -/
theorem roStep_addEquiv_inl (t : ι₁) (c₁ : hs₁.QueryCache) (c₂ : hs₂.QueryCache) :
    roStep (hs := hs₁ + hs₂) (.inl t) (QueryCache.addEquiv hs₁ hs₂ (c₁, c₂)) =
      (fun p ↦ (p.1, QueryCache.addEquiv hs₁ hs₂ (p.2, c₂))) <$> roStep (hs := hs₁) t c₁ := by
  rcases h : c₁ t with _ | u
  · have h' : QueryCache.addEquiv hs₁ hs₂ (c₁, c₂) (.inl t) = none := h
    rw [roStep_of_none h, roStep_of_none h']
    simp only [map_bind, map_pure, QueryCache.addEquiv_cacheQuery_inl]
    rfl
  · have h' : QueryCache.addEquiv hs₁ hs₂ (c₁, c₂) (.inl t) = some u := h
    rw [roStep_of_some h, roStep_of_some h']
    simp only [map_pure]

/-- The same at a query of the second. -/
theorem roStep_addEquiv_inr (t : ι₂) (c₁ : hs₁.QueryCache) (c₂ : hs₂.QueryCache) :
    roStep (hs := hs₁ + hs₂) (.inr t) (QueryCache.addEquiv hs₁ hs₂ (c₁, c₂)) =
      (fun p ↦ (p.1, QueryCache.addEquiv hs₁ hs₂ (c₁, p.2))) <$> roStep (hs := hs₂) t c₂ := by
  rcases h : c₂ t with _ | u
  · have h' : QueryCache.addEquiv hs₁ hs₂ (c₁, c₂) (.inr t) = none := h
    rw [roStep_of_none h, roStep_of_none h']
    simp only [map_bind, map_pure, QueryCache.addEquiv_cacheQuery_inr]
    rfl
  · have h' : QueryCache.addEquiv hs₁ hs₂ (c₁, c₂) (.inr t) = some u := h
    rw [roStep_of_some h, roStep_of_some h']
    simp only [map_pure]

end AddEquiv

/-- **The third oracle is a table of the adversary's**: a game read in the two-oracle model, the
`B` parts of the long answers sampled into a table kept in the state, has the output distribution of
the game read in the three-oracle model. -/
theorem narrow_evalDistEq_three {β : Type} (G : OracleComp (MixedSpec X Y A W W₂) β) :
    (simulateQ (NarrowSpec X Y A W₂).romImpl ((simulateQ (mixedToNarrow j e₂) G).run' ∅)).run' ∅ =ᵈ
      (simulateQ (ThreeSpec X Y A B W₂).romImpl
        (simulateQ (mixedToThree j e₂ false) G)).run' ∅ := by
  have h0 : (fun p : (X →ₒ B).QueryCache × (NarrowSpec X Y A W₂).QueryCache ↦
      QueryCache.addEquiv (NarrowSpec X Y A W₂) (X →ₒ B) (p.2, p.1)) (∅, ∅) = ∅ :=
    QueryCache.addEquiv_empty
  rw [run'_simulateQ_foldRO, ← QueryImpl.simulateQ_compose, ← h0]
  refine run'_simulateQ_evalDistEq_of_inv (foldRO (mixedToNarrow j e₂))
    ((ThreeSpec X Y A B W₂).romImpl ∘ₛ mixedToThree j e₂ false) (fun _ ↦ True)
    (fun p : (X →ₒ B).QueryCache × (NarrowSpec X Y A W₂).QueryCache ↦
      QueryCache.addEquiv (NarrowSpec X Y A W₂) (X →ₒ B) (p.2, p.1))
    (fun _ _ _ _ _ ↦ trivial) (fun t s _ ↦ ?_) G (∅, ∅) trivial
  obtain ⟨sE, sN⟩ := s
  rw [foldRO_run, QueryImpl.apply_compose]
  rcases t with n | (x | y) | (x | y)
  · change _ =ᵈ (simulateQ (ThreeSpec X Y A B W₂).romImpl
      (liftM ((unifSpec + ThreeSpec X Y A B W₂).query (.inl n)))).run _
    simp only [mixedToNarrow, StateT.run_mk, simulateQ_map, StateT.run_map, run_romImpl_coin,
      Functor.map_map]
    exact EvalDistEq.rfl
  · have hT : (simulateQ (ThreeSpec X Y A B W₂).romImpl
        (mixedToThree (B := B) (W := W) j e₂ false (.inr (.inl (.inl x))))).run
          (QueryCache.addEquiv (NarrowSpec X Y A W₂) (X →ₒ B) (sN, sE)) =
        roStep (hs := ThreeSpec X Y A B W₂) (.inl (.inl x))
          (QueryCache.addEquiv (NarrowSpec X Y A W₂) (X →ₒ B) (sN, sE)) := by
      simp only [mixedToThree, Bool.false_eq_true, ↓reduceIte, bind_pure, run_hq]
    rw [hT, roStep_addEquiv_inl]
    simp only [mixedToNarrow, StateT.run_mk, simulateQ_map, StateT.run_map, run_hq,
      Functor.map_map]
    exact EvalDistEq.rfl
  · change _ =ᵈ (simulateQ (ThreeSpec X Y A B W₂).romImpl
      (hq (hs := ThreeSpec X Y A B W₂) (.inl (.inr y)))).run _
    rw [run_hq, roStep_addEquiv_inl]
    simp only [mixedToNarrow, StateT.run_mk, simulateQ_map, StateT.run_map, run_hq,
      Functor.map_map]
    exact EvalDistEq.rfl
  · rw [run_three_wideFst, roStep_addEquiv_inl]
    simp only [bind_map_left, roStep_addEquiv_inr]
    simp only [mixedToNarrow, StateT.run_mk, simulateQ_bind, StateT.run_bind, run_hq, map_bind]
    refine EvalDistEq.bind_right _ fun p ↦ ?_
    rcases hE : sE x with _ | b
    · rw [roStep_of_none hE]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, simulateQ_pure,
        StateT.run_pure, bind_map_left, map_bind, map_pure, pure_bind, Prod.map_apply, id_eq,
        bind_assoc]
      exact EvalDistEq.rfl
    · rw [roStep_of_some hE]
      simp only [simulateQ_pure, StateT.run_pure, map_pure, pure_bind, Prod.map_apply, id_eq]
      exact EvalDistEq.rfl
  · change _ =ᵈ (simulateQ (ThreeSpec X Y A B W₂).romImpl
      ((fun u : W₂ ↦ e₂.symm u) <$> hq (hs := ThreeSpec X Y A B W₂) (.inl (.inr y)))).run _
    rw [simulateQ_map, StateT.run_map, run_hq, roStep_addEquiv_inl]
    simp only [mixedToNarrow, StateT.run_mk, simulateQ_map, StateT.run_map, run_hq,
      Functor.map_map]
    exact EvalDistEq.rfl

/-- **One long random oracle on tagged inputs is two independent random oracles.** A game with
honest queries of the two functions and an adversary's queries of the long oracle has one output
distribution in the long model (`mixedToWide`: the honest queries read parts of the long oracle) and
in the two-oracle model (`mixedToNarrow`: the long oracle is the two oracles, the missing part of
the first function's long answers sampled by the adversary). -/
theorem mixed_wide_evalDistEq_narrow {β : Type} (G : OracleComp (MixedSpec X Y A W W₂) β) :
    (simulateQ (WideSpec X Y W).romImpl (simulateQ (mixedToWide j e₂) G)).run' ∅ =ᵈ
      (simulateQ (NarrowSpec X Y A W₂).romImpl
        ((simulateQ (mixedToNarrow j e₂) G).run' ∅)).run' ∅ :=
  ((wide_evalDistEq_three j e₂ G).symm.trans (three_dummy_evalDistEq j e₂ G)).trans
    (narrow_evalDistEq_three j e₂ G).symm

end Split

end Common
