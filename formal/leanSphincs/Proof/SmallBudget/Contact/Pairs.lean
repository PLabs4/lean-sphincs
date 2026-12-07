module

public import leanSphincs.Proof.SmallBudget.Contact.Weights

@[expose] public section

/-! **Later partners of recorded contacts.** The guesses are recorded newest first. A recorded FORS
leaf query `g` is *later* than a recorded `f` when the first record of `g` comes after the first record
of `f`. The later-partner weight of `f` is the weight of the recorded queries later than `f` at
another leaf of its index: two related recorded contacts are charged to the earlier one, which carries
the weight of its later partners in its coefficient.

Through a run the guesses only grow at the front (`interp_guesses_suffix`), so the order of two
recorded queries never changes. Through one ordinary query the recorded contact weights with the
coefficients `min(1, C + plw)` keep their mean when `C` drops by `2^-D`, except that a fresh FORS leaf
query at an unexposed read coordinate adds `2^-D min(1, C)` (`wsumP_ordinary`): it is the newest record,
so it has no later partner, and it is a later partner of the older ones with mean weight `2^-D`.

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-! ### The order of first records -/

section Older

variable {α : Type}

/-- **`a` was first recorded before the first record of `b`**, in a list of records with the newest
first: `l₂` is what follows the oldest occurrence of `b`. -/
def Older (L : List α) (a b : α) : Prop := ∃ l₁ l₂, L = l₁ ++ b :: l₂ ∧ b ∉ l₂ ∧ a ∈ l₂

/-- A new record in front. -/
theorem older_cons {x : α} {L : List α} {a b : α} :
    Older (x :: L) a b ↔ Older L a b ∨ (b = x ∧ x ∉ L ∧ a ∈ L) := by
  constructor
  · rintro ⟨l₁, l₂, h, hb, ha⟩
    cases l₁ with
    | nil =>
        rw [List.nil_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h2
        exact Or.inr ⟨h1.symm, by rw [h1]; exact hb, ha⟩
    | cons y l₁ =>
        rw [List.cons_append, List.cons.injEq] at h
        exact Or.inl ⟨l₁, l₂, h.2, hb, ha⟩
  · rintro (⟨l₁, l₂, h, hb, ha⟩ | ⟨h1, hx, ha⟩)
    · exact ⟨x :: l₁, l₂, by rw [h, List.cons_append], hb, ha⟩
    · exact ⟨[], L, by rw [h1, List.nil_append], by rw [h1]; exact hx, ha⟩

/-- New records in front do not change the order of a record already there. -/
theorem older_append {L : List α} {b : α} (hb : b ∈ L) (pre : List α) (a : α) :
    Older (pre ++ L) a b ↔ Older L a b := by
  induction pre with
  | nil => rw [List.nil_append]
  | cons x pre ih =>
      rw [List.cons_append, older_cons, ih]
      refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
      obtain ⟨hbx, hx, -⟩ := h'
      rw [← hbx] at hx
      exact absurd (List.mem_append_right pre hb) hx

/-- Two different records are ordered. -/
theorem older_total {L : List α} {a b : α} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    Older L a b ∨ Older L b a := by
  induction L with
  | nil => cases ha
  | cons x M ih =>
      rw [older_cons, older_cons]
      by_cases haM : a ∈ M
      · by_cases hbM : b ∈ M
        · rcases ih haM hbM with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · have hbx : b = x := (List.mem_cons.1 hb).resolve_right hbM
          exact Or.inl (Or.inr ⟨hbx, hbx ▸ hbM, haM⟩)
      · have hax : a = x := (List.mem_cons.1 ha).resolve_right haM
        have hbM : b ∈ M := (List.mem_cons.1 hb).resolve_left fun h => hab (hax.trans h.symm)
        exact Or.inr (Or.inr ⟨hax, hax ▸ haM, hbM⟩)

/-- Ordered records are records. -/
theorem Older.mem {L : List α} {a b : α} (h : Older L a b) : a ∈ L ∧ b ∈ L := by
  obtain ⟨l₁, l₂, rfl, -, ha⟩ := h
  exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ ha), List.mem_append_right _ (by simp)⟩

end Older

/-- **`g` was recorded after `f`**: the first record of `f` is older than the first record of `g`. -/
def Later (s : St) (f g : FIn) : Prop := Older s.guesses (f.inC, f.v) (g.inC, g.v)

theorem Later.recd {s : St} {f g : FIn} (h : Later s f g) : Ctx.Recd s f ∧ Ctx.Recd s g := Older.mem h

/-- A FORS leaf query is determined by its read coordinate and its payload. -/
theorem FIn.key_inj {f g : FIn} (h : (f.inC, f.v) = (g.inC, g.v)) : f = g := by
  obtain ⟨i, k, l, v⟩ := f
  obtain ⟨i', k', l', v'⟩ := g
  simp only [FIn.inC, Prod.mk.injEq, Coordinate.fors.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, -⟩, rfl⟩ := h
  rfl

namespace Ctx

variable (K : Ctx)

/-- **The later-partner weight** of a FORS leaf query: the weights of the queries recorded after it
at another leaf of its index. -/
noncomputable def plw (s : St) (f : FIn) : ℝ≥0∞ := ∑ g, if f.Rel g ∧ Later s f g then K.cw s g else 0

/-- The later-partner weight is a sum of recorded contact weights. -/
theorem plw_eq_wsum (s : St) (f : FIn) :
    K.plw s f = K.wsum (fun g => if f.Rel g ∧ Later s f g then 1 else 0) s := by
  unfold plw wsum
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only
  by_cases h : f.Rel g ∧ Later s f g
  · rw [ite_eq_left h, ite_eq_left (Later.recd h.2).2, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, ite_self]

/-- The later-partner weight sees the guesses and the weights of the recorded queries. -/
theorem plw_congr {s s' : St} (hg : s'.guesses = s.guesses) (hcw : ∀ g, Recd s g → K.cw s' g = K.cw s g)
    (f : FIn) : K.plw s' f = K.plw s f := by
  unfold plw
  have hL : ∀ g, Later s' f g ↔ Later s f g := fun g => by unfold Later; rw [hg]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [hL]
  split_ifs with h
  · exact hcw g (Later.recd h.2).2
  · rfl

end Ctx

end leanSphincs.Security.PotentialA

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenBridge
open PotentialA
open PotentialA.Ctx (cwNew sum_single meanD_cwNew)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-! ### The guesses grow at the front -/

section Suffix

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

theorem costStep_guesses (input : (SourceCostSpec HashInput HashOutput Coordinate).Domain) (s : St) :
    ∀ r ∈ support (costStep model input s), ∃ pre, r.2.guesses = pre ++ s.guesses := by
  intro r hr
  rcases input with (draw | (bytes | coordinate)) | amount
  · change r ∈ support ((fun v => (v, s)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact ⟨[], rfl⟩
  · rw [costStep_ordinary] at hr
    rcases ordinaryStep_shape bytes s r hr with ⟨_, h1 | ⟨_, h1⟩⟩ | ⟨a, v, _, _, ⟨_, h1⟩ | ⟨_, h1⟩⟩ |
        ⟨a, v, val, _, h1⟩
    · exact ⟨[], by rw [h1]; rfl⟩
    · exact ⟨[], by rw [h1]; rfl⟩
    · exact ⟨[_], by rw [h1]; rfl⟩
    · exact ⟨[_], by rw [h1]; rfl⟩
    · exact ⟨[], by rw [h1]; rfl⟩
  · change r ∈ support (sampleCoordinate coordinate s) at hr
    rw [sampleCoordinate_expose _ s r hr]
    exact ⟨[], rfl⟩
  · change r ∈ support (pure ((), s) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨[], rfl⟩

/-- **Interpreted runs add guesses in front only.** -/
theorem interp_guesses_suffix {α : Type} (computation : OracleComp CostSpec α) :
    ∀ budget (s : St), ∀ out ∈ support (interp tg initial model computation budget s),
      ∃ pre, out.2.guesses = pre ++ s.guesses := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget s out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨[], rfl⟩
  | query_bind input next ih =>
      intro budget s out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        obtain ⟨pre1, h1⟩ := costStep_guesses model input s result hresult
        obtain ⟨pre2, h2⟩ := ih result.1 _ result.2 inner hinner
        exact ⟨pre2 ++ pre1, by rw [List.append_assoc, ← h1]; exact h2⟩
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact ⟨[], rfl⟩

/-- Through a run that records no new FORS leaf query, the order of the recorded queries is kept. -/
theorem later_of_suffix {s s' : St} {pre : List (Coordinate × Digest)} (hpre : s'.guesses = pre ++ s.guesses)
    (hrecd : ∀ g, Ctx.Recd s' g → Ctx.Recd s g) (f g : FIn) : Later s' f g ↔ Later s f g := by
  by_cases hg : Ctx.Recd s g
  · unfold Later
    rw [hpre]
    exact older_append hg pre _
  · exact ⟨fun h => absurd (hrecd g (Later.recd h).2) hg, fun h => absurd (Later.recd h).2 hg⟩

end Suffix

/-! ### Capped coefficients -/

theorem tsum_min_leF {α : Type} (mx : ProbComp α) (X : α → ℝ≥0∞) :
    ∑' a, Pr{let x ← mx}[x = a] * min 1 (X a) ≤ min 1 (∑' a, Pr{let x ← mx}[x = a] * X a) := by
  refine le_min ?_ (tsum_le_tsum fun a => mul_le_mul_right (min_le_right _ _) _)
  calc ∑' a, Pr{let x ← mx}[x = a] * min 1 (X a) ≤ ∑' a, Pr{let x ← mx}[x = a] * 1 :=
        tsum_le_tsum fun a => mul_le_mul_right (min_le_left _ _) _
    _ = ∑' a, Pr{let x ← mx}[x = a] := by simp only [mul_one]
    _ ≤ 1 := (OracleComp.tsum_prEvent_le_one _)

/-- The leaf of a FORS leaf query is opened by a reveal of its secret. -/
def Settled (R : List Coordinate) (f : FIn) : Prop := f.inC ∈ R

/-- Coefficient of a contact: one once settled, `C` otherwise. -/
noncomputable def gA (R : List Coordinate) (C : ℝ≥0∞) (f : FIn) : ℝ≥0∞ := if Settled R f then 1 else C

theorem gA_mono (R : List Coordinate) {C C' : ℝ≥0∞} (h : C ≤ C') (f : FIn) : gA R C f ≤ gA R C' f := by
  unfold gA
  split_ifs
  · exact le_rfl
  · exact h

theorem gA_min_mono (R : List Coordinate) {C C' : ℝ≥0∞} (h : C ≤ C') (f : FIn) :
    gA R (min 1 C) f ≤ gA R (min 1 C') f :=
  gA_mono R (min_le_min le_rfl h) f

/-- **The cap of a mean is at least the mean of the cap**, for a coefficient. -/
theorem tsum_gA_min_le {α : Type} (mx : ProbComp α) (R : List Coordinate) (f : FIn) (X : α → ℝ≥0∞) :
    ∑' z, Pr{let x ← mx}[x = z] * gA R (min 1 (X z)) f ≤ gA R (min 1 (∑' z, Pr{let x ← mx}[x = z] * X z)) f := by
  unfold gA
  split_ifs
  · simp only [mul_one]
    exact OracleComp.tsum_prEvent_le_one _
  · exact tsum_min_leF mx X

/-- A mean of a constant plus a quantity. -/
theorem tsum_const_add_le {α : Type} (mx : ProbComp α) (a : ℝ≥0∞) (X : α → ℝ≥0∞) :
    ∑' z, Pr{let x ← mx}[x = z] * (a + X z) ≤ a + ∑' z, Pr{let x ← mx}[x = z] * X z := by
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
  exact add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) le_rfl

theorem wsum_mono_g (K : Ctx) {g g' : FIn → ℝ≥0∞} (h : ∀ f, g f ≤ g' f) (s : St) : K.wsum g s ≤ K.wsum g' s := by
  unfold Ctx.wsum
  refine Finset.sum_le_sum fun f _ => ?_
  split_ifs
  · exact mul_le_mul_left (h f) _
  · exact le_rfl

/-- **The recorded contact weights with capped coefficients**, in the mean over a fixed state. -/
theorem tsum_wsum_gA_le (K : Ctx) {α : Type} (mx : ProbComp α) (R : List Coordinate) (s : St)
    (X : α → FIn → ℝ≥0∞) :
    ∑' z, Pr{let x ← mx}[x = z] * K.wsum (fun f => gA R (min 1 (X z f)) f) s ≤
      K.wsum (fun f => gA R (min 1 (∑' z, Pr{let x ← mx}[x = z] * X z f)) f) s := by
  unfold Ctx.wsum
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_le_sum fun f _ => ?_
  split_ifs with hr
  · calc ∑' z, Pr{let x ← mx}[x = z] * (gA R (min 1 (X z f)) f * K.cw s f)
        = (∑' z, Pr{let x ← mx}[x = z] * gA R (min 1 (X z f)) f) * K.cw s f := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun z => by ring
      _ ≤ _ := mul_le_mul_left (tsum_gA_min_le mx R f _) _
  · simp

/-! ### The recorded contacts with their later partners -/

section WsumP

variable (K : Ctx)

/-- **The recorded contacts with coefficient `min(1, C + plw)`.** -/
noncomputable def wsumP (C : ℝ≥0∞) (R : List Coordinate) (s : St) : ℝ≥0∞ :=
  K.wsum (fun f => gA R (min 1 (C + K.plw s f)) f) s

theorem wsumP_mono (R : List Coordinate) (s : St) {C C' : ℝ≥0∞} (h : C ≤ C') :
    wsumP K C R s ≤ wsumP K C' R s :=
  wsum_mono_g K (fun f => gA_min_mono R (add_le_add h le_rfl) f) s

theorem wsumP_congr (C : ℝ≥0∞) (R : List Coordinate) {s s' : St} (hg : s'.guesses = s.guesses)
    (hcw : ∀ g, Ctx.Recd s g → K.cw s' g = K.cw s g) : wsumP K C R s' = wsumP K C R s := by
  unfold wsumP Ctx.wsum
  have hR : ∀ f, Ctx.Recd s' f ↔ Ctx.Recd s f := fun f => by unfold Ctx.Recd; rw [hg]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only
  rw [K.plw_congr hg hcw f]
  simp only [hR]
  split_ifs with hr
  · rw [hcw f hr]
  · rfl

/-- A fresh store at no recorded FORS leaf input keeps the recorded contacts. -/
theorem wsumP_store_unrec (C : ℝ≥0∞) (R : List Coordinate) {s : St} {x : HashInput} (u : HashOutput)
    (hx : s.cache x = none) (hi : K.initial x = none) (hF : ∀ f : FIn, x = f.input K.p → ¬Ctx.Recd s f) :
    wsumP K C R (s.store x u) = wsumP K C R s :=
  wsumP_congr K C R rfl fun g hg => K.cw_store_other u hx hi fun h => hF g h hg

/-- A record already there, or of queries of weight zero, keeps the recorded contacts. -/
theorem wsumP_record (C : ℝ≥0∞) (R : List Coordinate) (s : St) (g0 : Coordinate × Digest)
    (h : g0 ∈ s.guesses ∨ ∀ f : FIn, (f.inC, f.v) = g0 → K.cw s f = 0) :
    wsumP K C R (s.record g0) = wsumP K C R s := by
  have hcw : ∀ f, K.cw (s.record g0) f = K.cw s f := fun f => K.cw_congr1 f (fun _ => Iff.rfl) rfl
  have hL : ∀ f g, Later (s.record g0) f g ↔
      Later s f g ∨ ((g.inC, g.v) = g0 ∧ g0 ∉ s.guesses ∧ Ctx.Recd s f) := fun f g => older_cons
  have hplw : ∀ f, K.plw (s.record g0) f = K.plw s f := by
    intro f
    unfold Ctx.plw
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hcw g]
    by_cases h1 : f.Rel g ∧ Later s f g
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, (hL f g).2 (Or.inl h1.2)⟩]
    · rw [ite_eq_right h1]
      split_ifs with h2
      · rcases (hL f g).1 h2.2 with h3 | ⟨h3, h4, -⟩
        · exact absurd ⟨h2.1, h3⟩ h1
        · rcases h with h5 | h5
          · exact absurd h5 h4
          · exact h5 g h3
      · rfl
  unfold wsumP Ctx.wsum
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only
  rw [hcw f, hplw f]
  by_cases hr : Ctx.Recd s f
  · rw [ite_eq_left (show Ctx.Recd (s.record g0) f from List.mem_cons_of_mem _ hr), ite_eq_left hr]
  · rw [ite_eq_right hr]
    by_cases hk : (f.inC, f.v) = g0
    · rcases h with h5 | h5
      · exact absurd (show Ctx.Recd s f by unfold Ctx.Recd; rw [hk]; exact h5) hr
      · rw [h5 f hk]
        simp
    · rw [ite_eq_right (show ¬Ctx.Recd (s.record g0) f from fun h' => (List.mem_cons.1 h').elim hk hr)]

/-- **A new record and a fresh answer of its FORS leaf query.** The new query has no later partner; it
is a later partner of every older recorded query. -/
theorem wsumP_newRecord (C : ℝ≥0∞) (R : List Coordinate) {s : St} {f0 : FIn} {g0 : Coordinate × Digest}
    {x : HashInput} (hkey : g0 = (f0.inC, f0.v)) (hxf : x = f0.input K.p) (hc : s.cache x = none)
    (hi : K.initial x = none) (hnr : ¬Ctx.Recd s f0) (u : HashOutput) :
    wsumP K C R ((s.record g0).store x u) =
      K.wsum (fun f => gA R (min 1 (C + K.plw s f + (if f.Rel f0 then cwNew s f0 (truncateHash u) else 0))) f) s +
        gA R (min 1 C) f0 * cwNew s f0 (truncateHash u) := by
  subst hkey hxf
  set r := (s.record (f0.inC, f0.v)).store (f0.input K.p) u with hr
  have hc' : (s.record (f0.inC, f0.v)).cache (f0.input K.p) = none := hc
  have hcwo : ∀ g, g ≠ f0 → K.cw r g = K.cw s g := fun g hg =>
    (K.cw_store_other u hc' hi fun h => hg (fleaf_inj h.symm)).trans (K.cw_congr1 g (fun _ => Iff.rfl) rfl)
  have hcw0 : K.cw r f0 = cwNew s f0 (truncateHash u) := K.cw_store_new u hc' hi rfl
  have hkeq : ∀ g : FIn, (g.inC, g.v) = (f0.inC, f0.v) ↔ g = f0 :=
    fun g => ⟨FIn.key_inj, fun h => by rw [h]⟩
  have hL : ∀ f g, Later r f g ↔ Later s f g ∨ (g = f0 ∧ Ctx.Recd s f) := by
    intro f g
    have h := (older_cons (x := (f0.inC, f0.v)) (L := s.guesses) (a := (f.inC, f.v)) (b := (g.inC, g.v)))
    rw [hkeq g] at h
    exact h.trans (or_congr Iff.rfl ⟨fun h' => ⟨h'.1, h'.2.2⟩, fun h' => ⟨h'.1, hnr, h'.2⟩⟩)
  have hRr : ∀ f, Ctx.Recd r f ↔ f = f0 ∨ Ctx.Recd s f := by
    intro f
    change (f.inC, f.v) ∈ (f0.inC, f0.v) :: s.guesses ↔ _
    rw [List.mem_cons, hkeq f]
    rfl
  have hplw0 : K.plw r f0 = 0 := by
    unfold Ctx.plw
    refine Finset.sum_eq_zero fun g _ => ite_eq_right fun h => ?_
    rcases (hL f0 g).1 h.2 with h1 | h1
    · exact hnr (Later.recd h1).1
    · exact hnr h1.2
  have hplw : ∀ f, Ctx.Recd s f →
      K.plw r f = K.plw s f + if f.Rel f0 then cwNew s f0 (truncateHash u) else 0 := by
    intro f hf
    unfold Ctx.plw
    rw [sum_single (fun g => if f.Rel g ∧ Later s f g then K.cw s g else 0)
      (fun g => if f.Rel g ∧ Later r f g then K.cw r g else 0) f0 (fun g hg => ?_)
      (ite_eq_right fun h => hnr (Later.recd h.2).2)]
    · rw [hcw0]
      by_cases hrel : f.Rel f0
      · rw [ite_eq_left ⟨hrel, (hL f f0).2 (Or.inr ⟨rfl, hf⟩)⟩, ite_eq_left hrel]
      · rw [ite_eq_right fun h => hrel h.1, ite_eq_right hrel]
    · have hLg : Later r f g ↔ Later s f g := by
        rw [hL f g]
        exact ⟨fun h => h.elim id fun h' => absurd h'.1 hg, Or.inl⟩
      simp only [hLg, hcwo g hg]
  unfold wsumP Ctx.wsum
  rw [sum_single (fun f => if Ctx.Recd s f then
      gA R (min 1 (C + K.plw s f + (if f.Rel f0 then cwNew s f0 (truncateHash u) else 0))) f * K.cw s f else 0)
    (fun f => if Ctx.Recd r f then gA R (min 1 (C + K.plw r f)) f * K.cw r f else 0) f0 (fun g hg => ?_)
    (ite_eq_right hnr)]
  · simp only
    rw [ite_eq_left ((hRr f0).2 (Or.inl rfl)), hplw0, add_zero, hcw0]
  · have hRg : Ctx.Recd r g ↔ Ctx.Recd s g := by
      rw [hRr g]
      exact ⟨fun h => h.resolve_left hg, Or.inr⟩
    by_cases hrg : Ctx.Recd s g
    · rw [ite_eq_left hrg, ite_eq_left (hRg.2 hrg), hplw g hrg, hcwo g hg, add_assoc]
    · rw [ite_eq_right hrg, ite_eq_right (mt hRg.1 hrg)]

/-- The mean over the fresh answer of a new recorded query. -/
theorem newRecord_mean (R : List Coordinate) (s : St) (f0 : FIn) (hS : ¬Settled R f0) {C C' : ℝ≥0∞}
    (hCC : C' + ν ≤ C) :
    ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
      (K.wsum (fun f => gA R (min 1 (C' + K.plw s f + (if f.Rel f0 then cwNew s f0 (truncateHash u) else 0))) f) s +
        gA R (min 1 C') f0 * cwNew s f0 (truncateHash u)) ≤
      wsumP K C R s + ν * min 1 C' := by
  simp only [mul_add]
  rw [tsum_add]
  refine add_le_add ?_ ?_
  · refine le_trans (tsum_wsum_gA_le K _ R s
      (fun u f => C' + K.plw s f + (if f.Rel f0 then cwNew s f0 (truncateHash u) else 0)))
      (wsum_mono_g K (fun f => gA_min_mono R ?_ f) s)
    calc ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          (C' + K.plw s f + (if f.Rel f0 then cwNew s f0 (truncateHash u) else 0))
        ≤ C' + K.plw s f + ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
          (if f.Rel f0 then cwNew s f0 (truncateHash u) else 0) := tsum_const_add_le _ _ _
      _ ≤ C' + K.plw s f + ν := by
          refine add_le_add le_rfl ?_
          rw [mean_trunc (fun t => if f.Rel f0 then cwNew s f0 t else 0)]
          by_cases hrel : f.Rel f0
          · simp only [ite_eq_left hrel]
            have h := meanD_cwNew s f0 1
            simp only [mul_one] at h
            exact le_of_eq h
          · simp only [ite_eq_right hrel]
            rw [meanD_const]
            exact zero_le
      _ = (C' + ν) + K.plw s f := by ring
      _ ≤ C + K.plw s f := add_le_add hCC le_rfl
  · have hg : gA R (min 1 C') f0 = min 1 C' := ite_eq_right hS
    rw [hg]
    refine le_of_eq ?_
    calc ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * (min 1 C' * cwNew s f0 (truncateHash u))
        = ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] * (cwNew s f0 (truncateHash u) * min 1 C') :=
          tsum_congr fun u => by ring
      _ = ν * min 1 C' := by
          rw [mean_trunc (fun t => cwNew s f0 t * min 1 C'), meanD_cwNew]

/-- The later-partner weight keeps its mean through an exposure. -/
theorem plw_expose_mean (s : St) (c : Coordinate) (hc : s.known c = none) (f : FIn) :
    ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * K.plw (s.expose c v) f = K.plw s f := by
  simp only [probOutput_digest]
  rw [tsum_fintype]
  unfold Ctx.plw
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : f.Rel g ∧ Later s f g
  · have h' : ∀ v, f.Rel g ∧ Later (s.expose c v) f g := fun _ => h
    simp only [ite_eq_left (h' _), ite_eq_left h]
    exact K.mean_cw s c hc g
  · have h' : ∀ v, ¬(f.Rel g ∧ Later (s.expose c v) f g) := fun _ => h
    simp only [ite_eq_right (h' _), ite_eq_right h, mul_zero, Finset.sum_const_zero]

/-- **An exposure.** The recorded contacts with their later partners keep their mean or drop. -/
theorem wsumP_sample_le (C : ℝ≥0∞) (R : List Coordinate) (s : St) (c : Coordinate) :
    ∑' r, Pr{let x ← sampleCoordinate c s}[x = r] * wsumP K C R r.2 ≤ wsumP K C R s := by
  cases hc : s.known c with
  | some v =>
      rw [sampleCoordinate_known c s v hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      rw [sampleCoordinate_unknown c s hc, OracleComp.tsum_prEvent_map_mul]
      unfold wsumP Ctx.wsum
      simp only [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_le_sum fun f _ => ?_
      have hR : ∀ v, Ctx.Recd (s.expose c v) f ↔ Ctx.Recd s f := fun _ => Iff.rfl
      simp only [hR]
      split_ifs with hr
      · by_cases hf : f.outC = c
        · -- the written coordinate of `f` is exposed: its partners write other coordinates
          have hp : ∀ v, K.plw (s.expose c v) f = K.plw s f := by
            intro v
            unfold Ctx.plw
            refine Finset.sum_congr rfl fun g _ => ?_
            have hLg : Later (s.expose c v) f g ↔ Later s f g := Iff.rfl
            rw [hLg]
            split_ifs with h
            · exact K.cw_expose_ne s c v g fun e => FIn.outC_ne_of_rel h.1 (hf.trans e.symm)
            · rfl
          simp only [hp]
          refine le_of_eq ?_
          calc ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] *
                (gA R (min 1 (C + K.plw s f)) f * K.cw (s.expose c v) f)
              = gA R (min 1 (C + K.plw s f)) f *
                  ∑ v, ν * K.cw (s.expose c v) f := by
                simp only [probOutput_digest]
                rw [tsum_fintype, Finset.mul_sum]
                exact Finset.sum_congr rfl fun v _ => by ring
            _ = _ := by rw [K.mean_cw s c hc f]
        · -- the weight of `f` stays, its later partners keep their mean
          have hw : ∀ v, K.cw (s.expose c v) f = K.cw s f := fun v => K.cw_expose_ne s c v f hf
          simp only [hw]
          calc ∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] *
                (gA R (min 1 (C + K.plw (s.expose c v) f)) f * K.cw s f)
              = (∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] *
                  gA R (min 1 (C + K.plw (s.expose c v) f)) f) * K.cw s f := by
                rw [← ENNReal.tsum_mul_right]
                exact tsum_congr fun v => by ring
            _ ≤ gA R (min 1 (C + K.plw s f)) f * K.cw s f := by
                refine mul_le_mul_left (le_trans (tsum_gA_min_le _ R f _) (gA_min_mono R ?_ f)) _
                refine le_trans (tsum_const_add_le _ _ _) (le_of_eq ?_)
                rw [plw_expose_mean K s c hc f]
      · simp

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : M.incoming = Address.inputCoordinate)

theorem not_settled_of_unknown {s : St} {R : List Coordinate} (hrinv : ∀ c ∈ R, s.known c ≠ none)
    {f : FIn} (hk : s.known f.inC = none) : ¬Settled R f := fun hmem => hrinv _ hmem hk

include hMp hMi in
/-- **One ordinary query.** The recorded contacts with coefficients `min(1, C + plw)` keep their mean
when `C` drops by `2^-D`, except that a fresh FORS leaf query at an unexposed read coordinate adds
`2^-D min(1, C)`. -/
theorem wsumP_ordinary {s : St} {R : List Coordinate} (hinv : K.Inv s) (hgc : GuessCached M s)
    (hrinv : ∀ c ∈ R, s.known c ≠ none) (x : HashInput) {C C' : ℝ≥0∞} (hCC : C' + ν ≤ C) :
    ∑' r, Pr{let y ← ordinaryStep M x s.known s}[y = r] * wsumP K C' R r.2 ≤
      wsumP K C R s + ν * min 1 C' * (if IsFleafIn K.p x then 1 else 0) := by
  have hmono : wsumP K C' R s ≤ wsumP K C R s := wsumP_mono K R s (le_trans le_self_add hCC)
  have hread : ∑' r, Pr{let y ← readOutside x s}[y = r] * wsumP K C' R r.2 ≤ wsumP K C R s := by
    cases hc : s.cache x with
    | some u =>
        rw [readOutside_cached x s u hc, OracleComp.tsum_prEvent_pure_mul]
        exact hmono
    | none =>
        rw [readOutside_fresh x s hc, OracleComp.tsum_prEvent_map_mul]
        have hi := initial_none_of_fresh K.initial s hinv.prepared x hc
        have hF : ∀ f : FIn, x = f.input K.p → ¬Ctx.Recd s f := fun f hxf =>
          K.not_recd_of_fresh M hMp hMi hgc (by rw [← hxf]; exact hc)
        simp only [wsumP_store_unrec K C' R _ hc hi hF]
        rw [ENNReal.tsum_mul_right]
        exact le_trans (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) hmono
  cases hp : M.parse x with
  | none =>
      simp only [ordinaryStep, hp]
      exact le_trans hread le_self_add
  | some q =>
      obtain ⟨a, v⟩ := q
      cases hk : s.known (M.incoming a) with
      | none =>
          simp only [ordinaryStep, hp, hk]
          set g0 : Coordinate × Digest := (M.incoming a, v) with hg0
          have hrec : ∀ f : FIn, (f.inC, f.v) = g0 → x = f.input K.p := fun f hf =>
            K.input_of_guess M hMp hMi hp hf.symm
          cases hc : s.cache x with
          | some u =>
              have hc' : (s.record g0).cache x = some u := hc
              rw [readOutside_cached x _ u hc', OracleComp.tsum_prEvent_pure_mul]
              refine le_trans (le_of_eq (wsumP_record K C' R s g0 ?_)) (le_trans hmono le_self_add)
              by_cases hg : g0 ∈ s.guesses
              · exact Or.inl hg
              · refine Or.inr fun f hf => ?_
                by_contra hcw
                apply hg
                have hfe : K.FE s f := by
                  by_contra hn
                  exact hcw (K.cw_of_not_fe hn)
                obtain ⟨w, hw⟩ := hfe
                have hxf := hrec f hf
                rw [← hxf] at hw
                have hq : HiddenGraph.parse K.p (candidateActive) x = some (a, v) := by rw [← hMp, hp]
                have hk' : s.known (a, v).1.inputCoordinate = none := by rw [← hMi]; exact hk
                have := hinv.guessed x w (a, v) hw hq hk'
                rw [hg0, hMi]
                exact this
          | none =>
              have hc' : (s.record g0).cache x = none := hc
              rw [readOutside_fresh x _ hc', OracleComp.tsum_prEvent_map_mul]
              have hi := initial_none_of_fresh K.initial s hinv.prepared x hc
              by_cases hF : ∃ f0 : FIn, x = f0.input K.p
              · obtain ⟨f0, hxf⟩ := hF
                have hp' : M.parse (f0.input K.p) = some (a, v) := by rw [← hxf]; exact hp
                rw [hMp] at hp'
                obtain ⟨hxe, -⟩ := (parse_some_iff _ _ _ (a, v)).1 hp'
                have hfe : f0.input K.p = HiddenGraph.input K.p
                    (Address.fleaf f0.index f0.κ f0.leaf, f0.v) := rfl
                have hav := input_injective K.p (hxe.symm.trans hfe)
                rw [Prod.mk.injEq] at hav
                have hkey : g0 = (f0.inC, f0.v) := by
                  rw [hg0, hMi, hav.1, hav.2]
                  rfl
                have hk0 : s.known f0.inC = none := by
                  rw [hMi, hav.1] at hk
                  exact hk
                have hnr : ¬Ctx.Recd s f0 := K.not_recd_of_fresh M hMp hMi hgc (by rw [← hxf]; exact hc)
                rw [ite_eq_left (show IsFleafIn K.p x from ⟨f0, hxf⟩), mul_one]
                simp only [wsumP_newRecord K C' R hkey hxf hc hi hnr]
                exact newRecord_mean K R s f0 (not_settled_of_unknown hrinv hk0) hCC
              · push Not at hF
                have hnone : ∀ f : FIn, (f.inC, f.v) = g0 → K.cw s f = 0 :=
                  fun f hf => absurd (hrec f hf) (hF f)
                simp only [wsumP_store_unrec K C' R (s := s.record g0) _ hc' hi (fun f hxf _ => hF f hxf),
                  wsumP_record K C' R s g0 (Or.inr hnone)]
                rw [ENNReal.tsum_mul_right]
                exact le_trans (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _))
                  (le_trans hmono le_self_add)
      | some canonical =>
          by_cases heq : v = canonical
          · simp only [ordinaryStep, hp, hk, ite_eq_left heq]
            rw [OracleComp.tsum_prEvent_map_mul]
            exact le_trans (wsumP_sample_le K C' R s _) (le_trans hmono le_self_add)
          · simp only [ordinaryStep, hp, hk, ite_eq_right heq]
            exact le_trans hread le_self_add

end Model

end WsumP

end leanSphincs.Security.ForsPotential
