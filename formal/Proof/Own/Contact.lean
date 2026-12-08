module

public import Proof.SmallBudget.Contact.PaidPotential
public import Proof.Own.SignCount
public import Proof.Own.PayInv

@[expose] public section

/-! Paid potentials of the lazy run at the adversary's own count. The potential is read at a level `y`, the number
of paid hash queries still allowed; the interpreter budget is arbitrary. A potential pays a final value of the
run if it pays a new pair and any other paid query (from the level `y + 1` to `y`), a signing call on a fresh
message at a fixed level, and the end of the game. The payments are a functional of the interpreter budget and
the state (`PayFn`), unchanged by the presampling of an untargeted input (`PayInv`). -/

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

/-! ### The invariants -/

section Defs

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- The invariants of the lazy run at the level `y`. -/
structure BInvF (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate) (y : ℕ) : Prop where
  inv : K.Inv s
  pinv : PInv K.p data s P
  minv : MInv K.p data s Ms
  dinv : DInv R d
  count : CountInvOwn K.p data Qtot L s y
  gc : GuessCached model s
  rinv : ∀ c ∈ R, s.known c ≠ none

/-- A paid query reading a new pair, from the level `y + 1`, is paid, unless the potential is already at least
one. -/
def NewPairPaysF (payN : ℕ → ℝ≥0∞) (Φ : PotF) : Prop :=
  ∀ y (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate),
    BInvF K data Qtot model s P Ms L d R (y + 1) →
      ∀ p : Pair, s.cache (pblk K.p data p firstCall) = none →
        1 ≤ Φ s P Ms L d R (y + 1) ∨
        pairE (fun u => Φ (withPair K.p data s p u) (addPair P p u) (addMsg Ms p.1) L d R y) ≤
          Φ s P Ms L d R (y + 1) + payN (y + 1)

/-- A signing call on a fresh message keeps the level: the signer's queries are not paid. -/
def SignPaysF (Φ : PotF) : Prop :=
  ∀ budget y (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate),
    BInvF K data Qtot model s P Ms L d R y → ∀ m : Message, (∀ entry ∈ L, entry.1 ≠ m) →
      ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] *
          o1.1.1.elim 0 (fun r => Φ o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
            (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) ≤
        Φ s P Ms L d R y

def FinalPaysF (Φ : PotF) (G : FinalF) : Prop :=
  ∀ y (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate),
    BInvF K data Qtot model s P Ms L d R y → ∀ (forgery : SignedMessage) (verified : Bool),
      G (some (forgery, L, verified)) R s ≤ Φ s P Ms L d R y

/-- Any other paid query, from the level `y + 1`, is paid up to the weight of its entry at this level. -/
def OrdinaryPaysF (w : Entry HashInput → ℕ → ℝ≥0∞) (Φ : PotF) : Prop :=
  ∀ y (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate),
    BInvF K data Qtot model s P Ms L d R (y + 1) → ∀ x : HashInput,
      ¬(∃ p call, x = pblk K.p data p call ∧ s.cache (pblk K.p data p firstCall) = none) →
        ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] * Φ r.2 P Ms L d R y ≤
          Φ s P Ms L d R (y + 1) + w (.inl x) (y + 1)

/-- A program whose final value is paid by the potential at the level `y` and the payments `E`, at every
interpreter budget. -/
def GoodXF (Φ : PotF) (G : FinalF) (L : QueryLog SigningSpec)
    (prog : OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : PayFn) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    BInvF K data Qtot model s P Ms L d R y →
      ∑' out, Pr{let x ← interp K.tg K.initial model prog budget s}[x = out] * G out.1.1 (R ++ out.1.2.1) out.2 ≤
        Φ s P Ms L d R y + E budget s

end Defs

/-! ### The invariants along the run -/

section Inv

variable {K : Ctx} {data : PublicData} {Qtot : ℕ} {model : HiddenRows.Model HashInput HashOutput Address Coordinate}

theorem binvF_withPair (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    {y : ℕ} {s : State} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec} {d : Multiset View}
    {R : List Coordinate}
    (hB : BInvF K data Qtot model s P Ms L d R (y + 1)) {p : Pair}
    (hp0 : s.cache (pblk K.p data p firstCall) = none) (u : DigestCall → HashOutput) :
    BInvF K data Qtot model (withPair K.p data s p u) (addPair P p u) (addMsg Ms p.1) L d R y := by
  have hext := extends_withPair hB.pinv hp0 u
  have hknown := withPair_known (parameter := K.p) (data := data) s p u
  refine ⟨?_, pinv_withPair hB.pinv hp0 u, minv_withPair hB.minv p u, hB.dinv,
    countInvOwn_withPair hB.count p u, ?_, fun c hc => by rw [hknown.1]; exact hB.rinv c hc⟩
  · exact inv_storeAll hMp (pblk K.p data p) u s hB.inv (pblk_call_injective K.p data p)
      (hB.pinv.first p hp0) (hparse p)
  · intro g hg
    rw [hknown.2] at hg
    obtain ⟨x, a, v, hp, hgq, hc⟩ := hB.gc g hg
    exact ⟨x, a, v, hp, hgq, cache_ne_of_extends hext hc⟩

theorem binvF_ordinary (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    {y : ℕ} {s : State} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate} (hB : BInvF K data Qtot model s P Ms L d R (y + 1))
    (x : HashInput) (hnew : ¬∃ p call, x = pblk K.p data p call ∧ s.cache (pblk K.p data p firstCall) = none)
    (r : HashOutput × State) (hr : r ∈ support (ordinaryStep model x s.known s)) :
    BInvF K data Qtot model r.2 P Ms L d R y := by
  have hext := ordinaryStep_extends model x s r hr
  obtain ⟨hP', _⟩ := same_items K.p data hext (ordinaryStep_cache_ne model x s r hr) hnew hB.pinv
  refine ⟨K.inv_step model hMp hMi (.inl (.inr (.inl x))) s hB.inv r (by rw [costStep_ordinary]; exact hr),
    hP', minv_blocks (same_blocks hext (ordinaryStep_cache_ne model x s r hr) hnew) hB.minv, hB.dinv,
    countInvOwn_ordinary model x hB.count r hr, guessCached_ordinary model x s hB.gc r hr, fun c hc => ?_⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hB.rinv c hc)
  rw [hext.2.1 c v hv]
  exact Option.some_ne_none _

/-- The invariants after a signing call on a fresh message, at the same level. -/
theorem binvF_sign (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none) (m : Message)
    (budget y : ℕ) {s : State} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate}
    (hB : BInvF K data Qtot model s P Ms L d R y) (hm : ∀ entry ∈ L, entry.1 ≠ m)
    (o1 : Run HashInput Coordinate (Option Signature) × State)
    (ho1 : o1 ∈ support (interp K.tg K.initial model (signCostSource K.p data m) budget s))
    (r : Option Signature) (hr : o1.1.1 = some r) :
    BInvF K data Qtot model o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
      (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y := by
  obtain ⟨_, hP', hM', hD', _, _⟩ := sign_paramsS K.tg K.initial model Finset.univ
    (Fintype.card Randomness + budget) hparse
    (fun _ _ _ _ _ _ _ _ => Finset.mem_univ _) budget s P Ms d R hB.inv.prepared hB.pinv hB.minv hB.dinv
    (countInv_card K.p data s budget) o1 ho1 r hr
  have hext := interp_extends K.tg K.initial model _ budget s o1 ho1
  refine ⟨inv_interp K model hMp hMi K.tg K.initial _ budget s hB.inv o1 ho1, hP', hM', hD',
    countInvOwn_sign K.tg K.initial model m hB.count hm budget o1 ho1 r,
    interp_guessCached K.tg K.initial model _ budget s hB.gc o1 ho1, fun c hc => ?_⟩
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hB.rinv c hc)
    rw [hext.2.1 c v hv]
    exact Option.some_ne_none _
  · exact interp_reveals_known K.tg K.initial model _ budget s o1 ho1 c hc

theorem binvF_start (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (known : HiddenReveal.Knowledge Coordinate) (hinv : K.Inv (DebtState.start K.initial known)) (total : ℕ) :
    BInvF K data total model (DebtState.start K.initial known) [] [] [] 0 [] total :=
  ⟨hinv, start_pinv K.p data K.initial hclean known,
    ⟨List.nodup_nil, fun m ρ h => absurd (hclean (m, ρ) firstCall) h⟩,
    (fun i κ l q h => by cases h),
    countInvOwn_start K.initial hclean known total, guessCached_start K.initial model known,
    (fun c h => by cases h)⟩

end Inv

/-! ### The steps -/

section Steps

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (w : Entry HashInput → ℕ → ℝ≥0∞) (payN : ℕ → ℝ≥0∞) {Φ : PotF} {G : FinalF}

theorem goodXF_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : Fin (draw + 1) → PayFn)
    (h : ∀ v, GoodXF K data Qtot model Φ G L (next v) y (E v)) :
    GoodXF K data Qtot model Φ G L (liftM (CostSpec.query (.inl (.inl draw))) >>= next) y (payDraw draw E) := by
  intro budget s P Ms d R hB
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        (Φ s P Ms L d R y + E v budget s) :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R hB) _
    _ ≤ _ := tsum_bound_payF (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1))) _ fun v => E v budget s

/-- A paid query, from the level `y + 1` to the level `y`: it pays the weight of its entry at the level `y + 1`.
The payments of the rest are unchanged by the presampling of an untargeted input. -/
theorem goodXF_ordinary (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hwN : ∀ p call y, payN y ≤ w (.inl (pblk K.p data p call)) y)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hG0 : ∀ R s, G none R s = 0) (hG1 : ∀ o R s, G o R s ≤ 1)
    (hGstore : ∀ o R (s : State) x u, s.cache x = none → G o R s ≤ G o R (s.store x u))
    (hnewp : NewPairPaysF K data Qtot model payN Φ) (hord : OrdinaryPaysF K data Qtot model w Φ)
    (L : QueryLog SigningSpec) (x : HashInput) (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome)
    (y : ℕ) (E' : HashOutput → PayFn) (hE' : ∀ v, PayInv K.tg (E' v))
    (h : ∀ v, GoodXF K data Qtot model Φ G L (next v) y (E' v)) :
    GoodXF K data Qtot model Φ G L (liftM (CostSpec.query (.inl (.inr (.inl x)))) >>= next) (y + 1)
      (payQuery model (fun _ => w (.inl x) (y + 1)) x E') := by
  intro budget s P Ms d R hB
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul]
    simp only [hG0, zero_le]
  have hexp : payQuery model (fun _ => w (.inl x) (y + 1)) x E' budget s =
      w (.inl x) (y + 1) + ∑' r, Pr{let z ← (ordinaryStep model x s.known s)}[z = r] *
        E' r.1 (budget - 1) r.2 := by
    unfold payQuery
    rw [ite_eq_left hb]
  by_cases hnew : ∃ p call, x = pblk K.p data p call ∧ s.cache (pblk K.p data p firstCall) = none
  · obtain ⟨p, c, rfl, hp0⟩ := hnew
    rcases hnewp y s P Ms L d R hB p hp0 with hone | hnewp'
    ·
      calc _ ≤ ∑' out, Pr{let x ← (interp K.tg K.initial model
              (liftM (CostSpec.query (.inl (.inr (.inl (pblk K.p data p c))))) >>= next) budget s)}[x = out] * 1 :=
            tsum_le_tsum fun out => mul_le_mul_right (hG1 _ _ _) _
        _ ≤ 1 := by simp only [mul_one]; exact (OracleComp.tsum_prEvent_le_one _)
        _ ≤ _ := le_trans hone le_self_add
    have hfresh : ∀ call, s.cache (pblk K.p data p call) = none := hB.pinv.first p hp0
    have hkindAll : ∀ (q : Pair) call, K.tg.kind (pblk K.p data q call) = .none := fun q call =>
      hmsg _ (msgInput_digestInput K.p data.root q.1 q.2 call)
    have hkind : ∀ call, K.tg.kind (pblk K.p data p call) = .none := hkindAll p
    have hcard : (Fintype.card (DigestCall → HashOutput) : ℝ≥0∞) =
        (Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hpairE : ∀ F : (DigestCall → HashOutput) → ℝ≥0∞,
        pairE F = ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ * ∑ u, F u := by
      intro F
      unfold pairE
      rw [tsum_uniform_eq, hcard]
    -- the expected payments of the rest are unchanged by the presampling
    have hcount : pairE (fun u => E' (u c) (budget - 1) (withPair K.p data s p u)) =
        ∑' v, Pr{let x ← (($ᵗ HashOutput : ProbComp HashOutput))}[x = v] *
          E' v (budget - 1) (s.store (pblk K.p data p c) v) :=
      payInv_newPair K.tg hkindAll E' hE' (budget - 1) s p c hfresh
    rw [hexp, interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
    simp only [OracleComp.tsum_prEvent_map_mul]
    rw [ordinaryStep, hparse p c]
    simp only
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
    calc ∑' v, Pr{let x ← (($ᵗ HashOutput : ProbComp HashOutput))}[x = v] *
          ∑' out, Pr{let x ← (interp K.tg K.initial model (next v) (budget - 1)
            (s.store (pblk K.p data p c) v))}[x = out] * G out.1.1 (R ++ out.1.2.1) out.2
        ≤ pairE (fun u => ∑' out, Pr{let x ← (interp K.tg K.initial model (next (u c)) (budget - 1)
            (withPair K.p data s p u))}[x = out] * G out.1.1 (R ++ out.1.2.1) out.2) := by
          rw [hpairE]
          exact interp_presample_new K.tg K.initial model (pblk K.p data p)
            (pblk_call_injective K.p data p) hkind c next (budget - 1) s hfresh
            (fun out => G out.1.1 (R ++ out.1.2.1) out.2) fun out y v hy => hGstore _ _ _ _ _ hy
      _ ≤ pairE (fun u => Φ (withPair K.p data s p u) (addPair P p u) (addMsg Ms p.1) L d R y +
            E' (u c) (budget - 1) (withPair K.p data s p u)) :=
          pairE_mono fun u => h (u c) (budget - 1) _ _ _ d R (binvF_withPair hMp hparse hB hp0 u)
      _ = pairE (fun u => Φ (withPair K.p data s p u) (addPair P p u) (addMsg Ms p.1) L d R y) +
            pairE (fun u => E' (u c) (budget - 1) (withPair K.p data s p u)) := by
          rw [pairE_add]
      _ ≤ (Φ s P Ms L d R (y + 1) + payN (y + 1)) +
            pairE (fun u => E' (u c) (budget - 1) (withPair K.p data s p u)) := add_le_add hnewp' le_rfl
      _ ≤ _ := by
          rw [hcount, add_assoc]
          exact add_le_add le_rfl (add_le_add (hwN p c (y + 1)) le_rfl)
  · rw [hexp, interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
    simp only [OracleComp.tsum_prEvent_map_mul]
    calc _ ≤ ∑' r, Pr{let z ← (ordinaryStep model x s.known s)}[z = r] *
          (Φ r.2 P Ms L d R y + E' r.1 (budget - 1) r.2) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · exact mul_le_mul_right (h r.1 (budget - 1) r.2 P Ms d R
              (binvF_ordinary hMp hMi hB x hnew r hr)) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
      _ = ∑' r, Pr{let z ← (ordinaryStep model x s.known s)}[z = r] * Φ r.2 P Ms L d R y +
          ∑' r, Pr{let z ← (ordinaryStep model x s.known s)}[z = r] * E' r.1 (budget - 1) r.2 := by
          simp only [mul_add, tsum_add]
      _ ≤ (Φ s P Ms L d R (y + 1) + w (.inl x) (y + 1)) +
          ∑' r, Pr{let z ← (ordinaryStep model x s.known s)}[z = r] * E' r.1 (budget - 1) r.2 :=
          add_le_add (hord y s P Ms L d R hB x hnew) le_rfl
      _ = _ := by ring

theorem goodXF_pure (hfin : FinalPaysF K data Qtot model Φ G) (L : QueryLog SigningSpec)
    (forgery : SignedMessage) (verified : Bool) (y : ℕ) :
    GoodXF K data Qtot model Φ G L (pure (forgery, L, verified)) y (fun _ _ => 0) := by
  intro budget s P Ms d R hB
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  simp only [List.append_nil]
  exact le_trans (hfin y s P Ms L d R hB forgery verified) le_self_add

/-- A lifted hash computation of at most `n` queries, all paid, from a level `y` with `n ≤ y`. -/
theorem goodXF_liftHash (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hwN : ∀ p call y, payN y ≤ w (.inl (pblk K.p data p call)) y)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hG0 : ∀ R s, G none R s = 0) (hG1 : ∀ o R s, G o R s ≤ 1)
    (hGstore : ∀ o R (s : State) x u, s.cache x = none → G o R s ≤ G o R (s.store x u))
    (hnewp : NewPairPaysF K data Qtot model payN Φ) (hord : OrdinaryPaysF K data Qtot model w Φ)
    (L : QueryLog SigningSpec) {α : Type} (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpec HiddenBridge.Outcome) (E : α → ℕ → PayFn)
    (hE : ∀ a y, PayInv K.tg (E a y))
    (h : ∀ a y, GoodXF K data Qtot model Φ G L (next a) y (E a y)) :
    ∀ n y : ℕ, HashBound computation n → n ≤ y →
      GoodXF K data Qtot model Φ G L ((liftM computation : OracleComp CostSpec α) >>= next) y
        (payHash model (fun z _ x => w (.inl x) (z + 1)) computation E y) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro n y _ _
      simpa only [liftM_pure, pure_bind, payHash_pure] using h value y
  | query_bind query rest ih =>
      intro n y hn hy
      obtain ⟨hn1, hrest⟩ := (hashBound_query_bind query rest n).1 hn
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      rw [liftM_bind, bind_assoc, payHash_query_bind]
      simp only [Nat.add_sub_cancel]
      exact goodXF_ordinary K data Qtot model w payN hMp hMi hparse hwN hmsg hG0 hG1 hGstore hnewp hord
        L query _ y' _
        (fun v => payInv_payHash K.tg model _ (rateInv_const K.tg fun z x => w (.inl x) (z + 1)) (rest v) E hE y')
        fun v => ih v (n - 1) y' (hrest v) (by omega)

/-- A signing call on a fresh message, at a fixed level: the signer pays nothing. -/
theorem goodXF_sign (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hG0 : ∀ R s, G none R s = 0) (hsign : SignPaysF K data Qtot model Φ)
    (L : QueryLog SigningSpec) (m : Message) (hm : ∀ entry ∈ L, entry.1 ≠ m)
    (next : Option Signature → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (E : Option Signature → PayFn)
    (h : ∀ r, GoodXF K data Qtot model Φ G (L ++ [⟨m, r⟩]) (next r) y (E r)) :
    GoodXF K data Qtot model Φ G L (signCostSource K.p data m >>= next) y
      (paySign K.tg K.initial model K.p data m E) := by
  intro budget s P Ms d R hB
  set loop := signCostSource K.p data m with hloop
  set E1 : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 (fun r => E r (budget - traceCost o1.1.2.2.1) o1.2) with hE1
  have hpt : ∀ o1 ∈ support (interp K.tg K.initial model loop budget s),
      ∑' out, Pr{let x ← (interpThen K.tg K.initial model next budget o1)}[x = out] * G out.1.1 (R ++ out.1.2.1) out.2 ≤
        o1.1.1.elim 0 (fun r => Φ o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
          (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) + E1 o1 := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none K.tg K.initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        simp only [hG0, zero_le]
    | some r =>
        rw [interpThen_some K.tg K.initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        simp only [Option.elim, hE1, hres]
        have hB' := binvF_sign hMp hMi hparse m budget y hB hm o1 ho1 r hres
        refine le_trans (le_of_eq (tsum_congr fun o2 => ?_)) (h r _ o1.2 _ _ _ _ hB')
        simp only [List.append_assoc]
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← (interp K.tg K.initial model loop budget s)}[x = o1] *
        (o1.1.1.elim 0 (fun r => Φ o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
          (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) + E1 o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp K.tg K.initial model loop budget s)
        · exact mul_le_mul_right (hpt o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← (interp K.tg K.initial model loop budget s)}[x = o1] *
          o1.1.1.elim 0 (fun r => Φ o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
            (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) +
        ∑' o1, Pr{let x ← (interp K.tg K.initial model loop budget s)}[x = o1] * E1 o1 := by
        simp only [mul_add, tsum_add]
    _ ≤ Φ s P Ms L d R y + paySign K.tg K.initial model K.p data m E budget s :=
        add_le_add (hsign budget y s P Ms L d R hB m hm) (le_of_eq rfl)

/-- The game of an adversary that itself makes at most `a` hash queries, from a level `y` with
`a + vh ≤ y`, `vh` bounding the hash queries of a verification: its payments are `payAdv`. -/
theorem goodXF_advProg (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hwN : ∀ p call y, payN y ≤ w (.inl (pblk K.p data p call)) y)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hG0 : ∀ R s, G none R s = 0) (hG1 : ∀ o R s, G o R s ≤ 1)
    (hGstore : ∀ o R (s : State) x u, s.cache x = none → G o R s ≤ G o R (s.store x u))
    (hnewp : NewPairPaysF K data Qtot model payN Φ) (hord : OrdinaryPaysF K data Qtot model w Φ)
    (hsign : SignPaysF K data Qtot model Φ) (hfin : FinalPaysF K data Qtot model Φ G)
    {vh : ℕ} (hverify : ∀ forgery : SignedMessage,
      HashBound (Concrete.verify (⟨data.root, K.p⟩ : PublicKey) forgery.message forgery.signature) vh) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a y : ℕ),
      OwnBound M a → a + vh ≤ y → NoRepeat M (L.map Sigma.fst) →
        GoodXF K data Qtot model Φ G L (advProg K.p data M L) y
          (payAdv K.tg K.initial model (fun z _ x => w (.inl x) (z + 1)) K.p data
            (fun forgery => Concrete.verify ⟨data.root, K.p⟩ forgery.message forgery.signature) M y) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y _ hy _
      rw [advProg_pure, payAdv_pure]
      unfold finishGame
      exact goodXF_liftHash K data Qtot model w payN hMp hMi hparse hwN hmsg hG0 hG1 hGstore hnewp hord
        L _ _ (fun _ _ _ _ => 0) (fun _ _ => payInv_zero K.tg)
        (fun v y => goodXF_pure K data Qtot model hfin L forgery v y) vh y (hverify forgery) (by omega)
  | query_bind input next ih =>
      intro L a y hown hy hnr
      rcases input with (draw | bytes) | message
      · rw [advProg_draw, payAdv_draw]
        exact goodXF_draw K data Qtot model L draw _ y _ fun v =>
          ih v L a y ((ownBound_draw draw next a).1 hown v) hy (hnr v)
      · obtain ⟨ha, hrest⟩ := (ownBound_hash bytes next a).1 hown
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        rw [advProg_hash, payAdv_hash]
        simp only [Nat.add_sub_cancel]
        exact goodXF_ordinary K data Qtot model w payN hMp hMi hparse hwN hmsg hG0 hG1 hGstore hnewp hord
          L bytes _ y' _
          (fun v => payInv_payAdv K.tg K.initial model _ (rateInv_const K.tg fun z x => w (.inl x) (z + 1))
            K.p data _ (next v) y')
          fun v => ih v L (a - 1) y' (hrest v) (by omega) (hnr v)
      · rw [advProg_sign, payAdv_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : ∀ entry ∈ L, entry.1 ≠ message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine goodXF_sign K data Qtot model hMp hMi hparse hG0 hsign L message hm _ y _ fun r =>
          ih r _ a y ((ownBound_sign message next a).1 hown r) hy ?_
        rw [List.map_append]
        exact hrest r

/-- The final value of the whole run, at every interpreter budget, is at most the start potential at the level
`y` plus the payments of the game. -/
theorem final_le_startF (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hwN : ∀ p call y, payN y ≤ w (.inl (pblk K.p data p call)) y)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (y : ℕ) (hG0 : ∀ R s, G none R s = 0) (hG1 : ∀ o R s, G o R s ≤ 1)
    (hGstore : ∀ o R (s : State) x u, s.cache x = none → G o R s ≤ G o R (s.store x u))
    (hnewp : NewPairPaysF K data y model payN Φ) (hord : OrdinaryPaysF K data y model w Φ)
    (hsign : SignPaysF K data y model Φ) (hfin : FinalPaysF K data y model Φ G)
    (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (hnr : NoRepeat M [])
    {a vh : ℕ} (hown : OwnBound M a)
    (hverify : ∀ forgery : SignedMessage,
      HashBound (Concrete.verify (⟨data.root, K.p⟩ : PublicKey) forgery.message forgery.signature) vh)
    (hy : a + vh ≤ y) (known : HiddenReveal.Knowledge Coordinate)
    (hinv : K.Inv (DebtState.start K.initial known)) (budget : ℕ) :
    ∑' out, Pr{let x ← interp K.tg K.initial model (advProg K.p data M []) budget (DebtState.start K.initial known)}[x = out] *
        G out.1.1 out.1.2.1 out.2 ≤
      Φ (DebtState.start K.initial known) [] [] [] 0 [] y +
        payAdv K.tg K.initial model (fun z _ x => w (.inl x) (z + 1)) K.p data
          (fun forgery => Concrete.verify ⟨data.root, K.p⟩ forgery.message forgery.signature) M y budget
          (DebtState.start K.initial known) := by
  have h := goodXF_advProg K data y model w payN hMp hMi hparse hwN hmsg hG0 hG1 hGstore hnewp hord
    hsign hfin hverify M [] a y hown hy hnr budget
    (DebtState.start K.initial known) [] [] 0 [] (binvF_start hclean known hinv y)
  simpa only [List.nil_append] using h

end Steps

end leanSphincs.Security.ForsPotential
