module

public import Proof.SmallBudget.Linear.Payoff
public import Proof.CoverPotential.Game
public import Proof.CoverPotential.OneCoin
public import Proof.Reduction.NoRepeat
public import Proof.SmallBudget.Contact.RunFacts

@[expose] public section

/-! The types of a paid potential of the lazy run (`PotF`) and of a final value (`FinalF`), with three facts for
their steps. The paid potentials are in `Proof/Own/Contact.lean`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable


theorem interp_reveals_known {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
    {α : Type} (computation : OracleComp CostSpec α) :
    ∀ budget (s : State), ∀ out ∈ support (interp tg initial model computation budget s),
      ∀ c ∈ out.1.2.1, out.2.known c ≠ none := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget s out hout c hc
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      cases hc
  | query_bind input next ih =>
      intro budget s out hout c hc
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        show inner.2.known c ≠ none
        change c ∈ HiddenBridge.revealed input ++ inner.1.2.1 at hc
        rcases List.mem_append.1 hc with hc | hc
        · rcases input with (draw | (bytes | coordinate)) | amount
          · cases hc
          · cases hc
          · simp only [HiddenBridge.revealed, List.mem_singleton] at hc
            subst hc
            change result ∈ support (sampleCoordinate _ s) at hresult
            have hexp := sampleCoordinate_expose _ s result hresult
            have hext := interp_extends tg initial model (next result.1) _ result.2 inner hinner
            have hres : result.2.known c = some result.1 := by
              rw [hexp]
              simp [DebtState.expose, QueryCache.cacheQuery_self]
            rw [hext.2.1 _ _ hres]
            exact Option.some_ne_none _
          · cases hc
        · exact ih result.1 _ result.2 inner hinner c hc
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        cases hc

/-! ### Potentials and final values -/

section Defs

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

abbrev PotF := State → List Pair → List Message → QueryLog SigningSpec → Multiset View → List Coordinate → ℕ → ℝ≥0∞

/-- A final value: of the result, of all reveals and of the final state. -/
abbrev FinalF := Option HiddenBridge.Outcome → List Coordinate → State → ℝ≥0∞

end Defs

/-! ### The invariant after storing a family of answers -/

section Inv

variable {K : Ctx} {data : PublicData} {Qtot : ℕ} {model : HiddenRows.Model HashInput HashOutput Address Coordinate}

theorem inv_storeAll (hMp : model.parse = HiddenGraph.parse K.p (candidateActive)) :
    ∀ {n : ℕ} (x : Fin n → HashInput) (u : Fin n → HashOutput) (s : State), K.Inv s →
      Function.Injective x → (∀ i, s.cache (x i) = none) → (∀ i, model.parse (x i) = none) →
        K.Inv (storeAll x u s)
  | 0, _, _, _, h, _, _, _ => h
  | _ + 1, x, u, s, h, hx, hc, hp => by
      have hstep : K.Inv (s.store (x 0) (u 0)) := h.store (x 0) (u 0) (hc 0) fun q hq _ => by
        rw [← hMp, hp 0] at hq
        cases hq
      rw [storeAll_succ]
      exact inv_storeAll hMp (Fin.tail x) (Fin.tail u) _ hstep
        (fun a b e => Fin.succ_injective _ (hx e))
        (fun i => by
          show (s.store (x 0) (u 0)).cache (x i.succ) = none
          rw [store_cache_ne s (x 0) _ fun e => Fin.succ_ne_zero i (hx e)]
          exact hc i.succ)
        (fun i => hp i.succ)

end Inv

/-! ### A constant under a mean -/

section Steps

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (w : Entry HashInput → ℕ → ℝ≥0∞) (payN : ℕ → ℝ≥0∞) {Φ : PotF} {G : FinalF}

theorem tsum_bound_payF {α : Type} (mx : ProbComp α) (X : ℝ≥0∞) (Y : α → ℝ≥0∞) :
    ∑' a, Pr{let x ← mx}[x = a] * (X + Y a) ≤ X + ∑' a, Pr{let x ← mx}[x = a] * Y a := by
  calc ∑' a, Pr{let x ← mx}[x = a] * (X + Y a)
      = (∑' a, Pr{let x ← mx}[x = a]) * X + ∑' a, Pr{let x ← mx}[x = a] * Y a := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
    _ ≤ 1 * X + ∑' a, Pr{let x ← mx}[x = a] * Y a := add_le_add (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl) le_rfl
    _ = _ := by rw [one_mul]

end Steps

end leanSphincs.Security.ForsPotential
