module

public import Proof.SmallBudget.Contact.RunFacts

@[expose] public section

/-! Recorded contact weights with coefficients: the sum `Σ_f [recorded] g(f) cw(f)` over FORS leaf queries. A
fresh query changes the contact weight of the FORS leaf it is the input of and of no other (`cw_store_new`,
`cw_store_other`), and a FORS leaf whose input is not cached is not recorded (`not_recd_of_fresh`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable


namespace Ctx

variable (K : Ctx)

/-- The recorded contact weights with coefficients `g`. -/
noncomputable def wsum (g : FIn → ℝ≥0∞) (s : St) : ℝ≥0∞ := ∑ f, if Recd s f then g f * K.cw s f else 0

theorem cw_store_new {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none) (hi : K.initial x = none)
    {f : FIn} (hxf : x = f.input K.p) : K.cw (s.store x u) f = cwNew s f (truncateHash u) := by
  have hnfe : ¬K.FE s f := fun ⟨w, hw⟩ => by
    have h1 := hw.1
    rw [← hxf, hx] at h1
    cases h1
  have hnfc : ¬K.FC s f := fun ⟨w, _, hw, _⟩ => hnfe ⟨w, hw⟩
  have hnlat : ¬K.Lat s f := fun hl => hnfe hl.1
  have hFC : K.FC (s.store x u) f ↔ ∃ w, s.known f.outC = some w ∧ truncateHash u = w := by
    rw [K.fc_store u hx hi f]
    simp only [hnfc, false_or]
    exact ⟨fun h => h.2, fun h => ⟨hxf, h⟩⟩
  have hLat : K.Lat (s.store x u) f ↔ s.known f.outC = none := by
    rw [K.lat_store u hx hi f]
    simp only [hnlat, false_or]
    exact ⟨fun h => h.2, fun h => ⟨hxf, h⟩⟩
  unfold cw cwNew
  cases hk : s.known f.outC with
  | none =>
      have h1 : ¬K.FC (s.store x u) f := fun h => by
        obtain ⟨w, hw, _⟩ := hFC.1 h
        rw [hk] at hw
        cases hw
      rw [ite_eq_right h1, ite_eq_left (hLat.2 hk), ite_eq_left rfl]
  | some w =>
      have h2 : ¬K.Lat (s.store x u) f := fun h => by
        have := hLat.1 h
        rw [hk] at this
        cases this
      simp only [reduceCtorEq, ite_false, Option.some.injEq]
      by_cases ht : w = truncateHash u
      · rw [ite_eq_left (hFC.2 ⟨w, hk, ht.symm⟩), ite_eq_left ht]
      · rw [ite_eq_right (fun h => by
          obtain ⟨w', hw', ht'⟩ := hFC.1 h
          rw [hk] at hw'
          cases hw'
          exact ht ht'.symm), ite_eq_right h2, ite_eq_right ht]

theorem cw_store_other {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none) (hi : K.initial x = none)
    {f : FIn} (hxf : x ≠ f.input K.p) : K.cw (s.store x u) f = K.cw s f := by
  refine K.cw_congr1 f (fun w => ?_) rfl
  rw [K.fr_store u hx hi]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h.symm hxf
  · exact Or.inl

theorem wsum_store_other (g : FIn → ℝ≥0∞) {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) (hF : ∀ f : FIn, x ≠ f.input K.p) : K.wsum g (s.store x u) = K.wsum g s := by
  unfold wsum
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [K.cw_store_other u hx hi (hF f)]
  rfl

theorem wsum_storeAll_other (g : FIn → ℝ≥0∞) : ∀ {n : ℕ} (x : Fin n → HashInput) (u : Fin n → HashOutput)
    (s : St), Function.Injective x → (∀ i, s.cache (x i) = none) → (∀ i, K.initial (x i) = none) →
      (∀ i (f : FIn), x i ≠ f.input K.p) → K.wsum g (storeAll x u s) = K.wsum g s
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, x, u, s, hx, hc, hi, hF => by
      rw [storeAll_succ, wsum_storeAll_other g (Fin.tail x) (Fin.tail u) _
        (fun a b e => Fin.succ_injective _ (hx e))
        (fun i => by
          show (s.store (x 0) (u 0)).cache (x i.succ) = none
          rw [store_cache_ne s (x 0) _ fun e => Fin.succ_ne_zero i (hx e)]
          exact hc i.succ)
        (fun i => hi i.succ) (fun i => hF i.succ),
        K.wsum_store_other g (u 0) (hc 0) (hi 0) (hF 0)]

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : M.incoming = Address.inputCoordinate)

include hMp hMi in
theorem input_of_guess {x : HashInput} {a : Address} {v : Digest} (hp : M.parse x = some (a, v)) {f : FIn}
    (hf : (M.incoming a, v) = (f.inC, f.v)) : x = f.input K.p := by
  rw [hMp] at hp
  obtain ⟨hx, -⟩ := (parse_some_iff _ _ x (a, v)).1 hp
  rw [hMi] at hf
  cases a with
  | chain lay tree leaf chainIdx step =>
      simp only [Address.inputCoordinate, FIn.inC, Prod.mk.injEq] at hf
      cases hf.1
  | fleaf index κ leaf =>
      rw [fin_eq_of_inC hf, hx]
      rfl

include hMp hMi in
theorem not_recd_of_fresh {s : St} (hgc : ForsPotential.GuessCached M s) {f : FIn}
    (hx : s.cache (f.input K.p) = none) : ¬Recd s f := by
  intro hr
  obtain ⟨x', a, v, hp, hg, hc⟩ := hgc _ hr
  have := K.input_of_guess M hMp hMi hp hg.symm
  rw [this, hx] at hc
  exact hc rfl

end Model

end Ctx

end leanSphincs.Security.PotentialA
