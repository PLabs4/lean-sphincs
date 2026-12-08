module

public import Proof.SmallBudget.Contact.Pairs
public import Proof.SmallBudget.Contact.NearWitness
public import Proof.SmallBudget.Contact.PaidPotential
public import Proof.SmallBudget.Contact.RevealRate

@[expose] public section

/-! The FORS contact potential (A4) over the recorded FORS leaf queries, the contacts (`D = digestBits`, 144):
  `Ψ = Σ_{recorded f} cw f · (settled ? 1 : min(1, sig + coin(y) + potN(y) + y 2^-D + plw f)) +
      2^-D Σ_{j < y} κ_j min(1, coin(j) + potN(j) + j 2^-D) + lam Lmax (live landed pairs) y`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open PotentialA
open leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

theorem pairE_min_leF (F : (DigestCall → HashOutput) → ℝ≥0∞) :
    pairE (fun a => min 1 (F a)) ≤ min 1 (pairE F) :=
  tsum_min_leF _ F

theorem capped_splitF {pay κ : ℝ≥0∞} (hκ : ν ≤ pay + κ * ν) (Q : ℝ≥0∞) :
    ν * min 1 Q ≤ pay + κ * ν * Q :=
  calc ν * min 1 Q ≤ (pay + κ * ν) * min 1 Q := mul_le_mul_left hκ _
    _ = pay * min 1 Q + κ * ν * min 1 Q := add_mul _ _ _
    _ ≤ pay * 1 + κ * ν * Q :=
        add_le_add (mul_le_mul_right (min_le_left _ _) _) (mul_le_mul_right (min_le_right _ _) _)
    _ = pay + κ * ν * Q := by rw [mul_one]

theorem capped_split1F {pay κ : ℝ≥0∞} (hκ : ν ≤ pay + κ * ν) (Q : ℝ≥0∞) :
    ν * min 1 Q ≤ pay + κ * ν * min 1 Q :=
  calc ν * min 1 Q ≤ (pay + κ * ν) * min 1 Q := mul_le_mul_left hκ _
    _ = pay * min 1 Q + κ * ν * min 1 Q := add_mul _ _ _
    _ ≤ pay * 1 + κ * ν * min 1 Q := add_le_add (mul_le_mul_right (min_le_left _ _) _) le_rfl
    _ = pay + κ * ν * min 1 Q := by rw [mul_one]

theorem min_one_add_le_addF (a b : ℝ≥0∞) : min 1 (a + b) ≤ a + min 1 b := by
  rcases le_total 1 b with h | h
  · rw [min_eq_left h]
    exact le_trans (min_le_left _ _) le_add_self
  · rw [min_eq_right h]
    exact min_le_right _ _

theorem pairE_sum_range (n : ℕ) (F : (DigestCall → HashOutput) → ℕ → ℝ≥0∞) :
    pairE (fun a => ∑ j ∈ Finset.range n, F a j) = ∑ j ∈ Finset.range n, pairE fun a => F a j := by
  unfold pairE
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]

/-! ### The potential -/

section DefsA4

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

/-- The reveal rate of the remaining signatures. -/
noncomputable def sigRiskF (L : QueryLog SigningSpec) : ℝ≥0∞ := ((signatureLimit - L.length : ℕ) : ℝ≥0∞) * revRate

/-- The creation rate of the scan signer: `(2 − landing)/2^D` per query. -/
noncomputable def rateS : ℝ≥0∞ := (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((1 - landing) + 1)

/-- The mass off the identity of the group of a message: a mean over the starts of a walk value. -/
noncomputable def offMass (parameter : PublicParameter) (data : PublicData) (s : State) (m : Message) : ℝ≥0∞ :=
  (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
    gv nextRand landing (stOf parameter data m s) (fun _ => 1) 0 1 digestAttemptLimit

/-- The coin risk: the masses off the identity of the live messages and the creation rate of the budget. -/
noncomputable def coinRiskF (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (budget : ℕ) : ℝ≥0∞ :=
  ((live L Ms).map fun m => offMass K.p data s m).sum + budget * rateS

/-- The near potential: one coin, subtree-free near witness, baseline zero, no gate. -/
noncomputable def potNF (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (k : ℕ) : ℝ≥0∞ :=
  potG K.p data witnessNear wbar 0 Fail (fun _ => False) s P Ms L d k

/-- The capped coefficient of an unsettled contact `f`. -/
noncomputable def coefP (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (budget : ℕ) (f : FIn) : ℝ≥0∞ :=
  min 1 (sigRiskF L + coinRiskF K data s Ms L budget + potNF K data wbar Fail s P Ms L d budget +
    (budget : ℝ≥0∞) * ν + K.plw s f)

/-- The capped risk at the level `k` below the budget: coin risk, near forecast and future-pair risk. -/
noncomputable def levelF (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (k : ℕ) : ℝ≥0∞ :=
  min 1 (coinRiskF K data s Ms L k + potNF K data wbar Fail s P Ms L d k + (k : ℝ≥0∞) * ν)

noncomputable def psiCoreF : PotF := fun s P Ms L d R budget =>
  if signatureLimit < L.length then 0
  else K.wsum (fun f => gA R (coefP K data wbar Fail s P Ms L d budget f) f) s +
    ν * ∑ j ∈ Finset.range budget, κ j * levelF K data wbar Fail s P Ms L d j

/-- The contact potential, with the cap term of the landed pairs of unsigned messages. -/
noncomputable def psiF (Lmax : ℕ) : PotF := fun s P Ms L d R budget =>
  psiCoreF K data wbar κ Fail s P Ms L d R budget + lam Lmax (livePairs L P).length budget

/-- The near forecast of a new pair at the start of the run. -/
noncomputable def startNearF (k : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (fun I => virtualOnce Finset.univ wbar (excessW witnessNear 0) signatureLimit I 0) k []

end DefsA4

section Basic

variable (K : Ctx)

theorem coinRiskF_mono (data : PublicData) (s : State) (Ms : List Message) (L : QueryLog SigningSpec) {k k' : ℕ}
    (h : k ≤ k') : coinRiskF K data s Ms L k ≤ coinRiskF K data s Ms L k' := by
  unfold coinRiskF
  gcongr

theorem potNF_mono (data : PublicData) (wbar : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (hw : wbar ≤ 1)
    (s : State) (P : List Pair) (hPl : ∀ q ∈ P, LandedIn K.p data s q) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) {k k' : ℕ} (h : k ≤ k') :
    potNF K data wbar Fail s P Ms L d k ≤ potNF K data wbar Fail s P Ms L d k' :=
  potG_grow wbar 0 Fail witnessNear_props (fun _ _ _ h => h) hw ENNReal.zero_ne_top (Extends.refl s)
    (fun _ => rfl) (fun _ _ _ => rfl) hPl Ms L d h

end Basic

/-! ### The mass off the identity -/

section OffMass

variable {parameter : PublicParameter} {data : PublicData}

theorem hitMass_le_offMass (s : State) (m : Message) :
    hitMass parameter data s m ≤ offMass parameter data s m := by
  unfold hitMass offMass gv
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun ρ _ => ?_)
  exact walk_mono _ (fun _ => le_rfl) bot_le le_rfl _ _

theorem offMass_untouched (s : State) (m : Message) (h : ∀ ρ, s.cache (blk parameter data m ρ) = none) :
    offMass parameter data s m = 0 := by
  unfold offMass
  rw [gv_fresh landing_le_one _ (fun ρ => by simp [stOf, h ρ])]
  simp

theorem offMass_congr {s s' : State} {m : Message}
    (h : ∀ ρ, s'.cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ)) :
    offMass parameter data s' m = offMass parameter data s m := by
  have hst : stOf parameter data m s' = stOf parameter data m s := by
    funext ρ
    simp only [stOf]
    rw [h ρ]
  unfold offMass
  rw [hst]

theorem offMass_blocks {s s' : State}
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (m : Message) : offMass parameter data s' m = offMass parameter data s m :=
  offMass_congr fun ρ => h (m, ρ)

theorem offMass_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) {m : Message}
    (hm : m ≠ p.1) :
    offMass parameter data (withPair parameter data s p u) m = offMass parameter data s m := by
  unfold offMass
  rw [stOf_withPair_other s p u hm]

theorem offMass_newPair (s : State) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    pairE (fun u => offMass parameter data (withPair parameter data s p u) p.1) ≤
      offMass parameter data s p.1 + rateS := by
  set cinv := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hcinv
  set st := stOf parameter data p.1 s with hstdef
  have hst : st p.2 = .fresh := by
    have h : s.cache (blk parameter data p.1 p.2) = none := hp0
    simp [hstdef, stOf, h]
  set Gh := gv nextRand landing (Function.update st p.2 .hit) (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit with hGh
  set Gm := gv nextRand landing (Function.update st p.2 .miss) (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit with hGm
  have hpt : ∀ u, offMass parameter data (withPair parameter data s p u) p.1 =
      if Landed (blockIndex (u firstCall)) then (fun _ : View => cinv * Gh) (viewOf u)
      else cinv * Gm := by
    intro u
    unfold offMass
    rw [stOf_withPair_self]
    split_ifs <;> rfl
  simp only [hpt]
  rw [pairE_landed (fun _ => cinv * Gh) (cinv * Gm), freshAvg_const _ Finset.univ_nonempty]
  have hc := creation_le (σ := nextRand) (p := landing) landing_le_one st (fun _ => (1 : ℝ≥0∞)) 0 1
    ENNReal.zero_ne_top ENNReal.one_ne_top p.2 hst digestAttemptLimit
    (fun j h0 hj => nextRand_pow_ne p.2 j h0 (lt_trans hj digestAttemptLimit_lt))
  have hupd : Function.update (fun _ : Randomness => (1 : ℝ≥0∞)) p.2 (0 + 1) = fun _ => 1 := by
    funext x
    by_cases hx : x = p.2
    · rw [hx, Function.update_self, zero_add]
    · rw [Function.update_of_ne hx]
  rw [hupd, zero_add, mul_one] at hc
  unfold offMass rateS
  calc landing * (cinv * Gh) + (1 - landing) * (cinv * Gm)
      = cinv * (landing * Gh + (1 - landing) * Gm) := by ring
    _ ≤ cinv * (gv nextRand landing st (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit + (1 - landing) + 1) :=
        mul_le_mul' le_rfl hc
    _ = _ := by ring

theorem offSum_newPair (s : State) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (l : List Message) (hl : l.Nodup) :
    pairE (fun u => (l.map fun m => offMass parameter data (withPair parameter data s p u) m).sum) ≤
      (l.map fun m => offMass parameter data s m).sum + rateS := by
  have hsame : ∀ (l' : List Message), p.1 ∉ l' → ∀ u,
      (l'.map fun m => offMass parameter data (withPair parameter data s p u) m).sum =
        (l'.map fun m => offMass parameter data s m).sum := by
    intro l' hnot u
    rw [List.map_congr_left fun m hm => offMass_withPair_other s p u fun h => hnot (h ▸ hm)]
  by_cases hp : p.1 ∈ l
  · have hperm : l.Perm (p.1 :: l.erase p.1) := List.perm_cons_erase hp
    have hnot : p.1 ∉ l.erase p.1 := fun h => ((List.Nodup.mem_erase_iff hl).1 h).1 rfl
    have hpt : ∀ u, (l.map fun m => offMass parameter data (withPair parameter data s p u) m).sum =
        offMass parameter data (withPair parameter data s p u) p.1 +
          ((l.erase p.1).map fun m => offMass parameter data s m).sum := by
      intro u
      rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons, hsame _ hnot u]
    simp only [hpt]
    rw [pairE_add, pairE_const, (hperm.map _).sum_eq, List.map_cons, List.sum_cons, add_right_comm]
    exact add_le_add (offMass_newPair s p hp0) le_rfl
  · simp only [hsame l hp, pairE_const]
    exact le_self_add

theorem offSum_addMsg {s : State} {Ms : List Message} (hM : MInv parameter data s Ms) (L : QueryLog SigningSpec)
    (m : Message) :
    ((live L (addMsg Ms m)).map fun m' => offMass parameter data s m').sum =
      ((live L Ms).map fun m' => offMass parameter data s m').sum := by
  unfold addMsg
  split_ifs with hm
  · rfl
  · have hun : ∀ ρ, s.cache (blk parameter data m ρ) = none := by
      intro ρ
      by_contra h
      exact hm (hM.mem m ρ h)
    unfold live
    rw [List.filter_cons]
    split_ifs
    · rw [List.map_cons, List.sum_cons, offMass_untouched s m hun, zero_add]
    · rfl

end OffMass

/-! ### The steps and the start -/

/-- The drops of the level weights below `y`: a new pair moves every level down by one. -/
noncomputable def dropK (κ : ℕ → ℝ≥0∞) (y : ℕ) : ℝ≥0∞ := ∑ j ∈ Finset.range y, (κ j - κ (j + 1))

/-- The weights of the trace paid to the contact potential, at FORS leaf queries and message-digest queries. -/
noncomputable def wA4 (K : Ctx) (κ payB : ℕ → ℝ≥0∞) : Entry HashInput → ℕ → ℝ≥0∞
  | .inl x, y => (if IsFleafIn K.p x then ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB (y - 1) else 0) +
      (if IsMsgInput x then ν * dropK κ (y - 1) else 0)
  | .inr _, _ => 0

theorem wA4_newPair (K : Ctx) (data : PublicData) (κ payB : ℕ → ℝ≥0∞) (p : Pair) (call : DigestCall) (y : ℕ) :
    ν * dropK κ (y - 1) ≤ wA4 K κ payB (.inl (pblk K.p data p call)) y := by
  simp only [wA4]
  rw [ite_eq_left (msgInput_digestInput K.p data.root p.1 p.2 call)]
  exact le_add_self

section NewPair

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

theorem potNF_newPair (hw : wbar ≤ 1) {s : State} {P : List Pair} {Ms : List Message} (hP : PInv K.p data s P)
    (hM : MInv K.p data s Ms) {p : Pair}
    (hp0 : s.cache (pblk K.p data p firstCall) = none) (L : QueryLog SigningSpec)
    (hrate : MsgLive L p.1 → Rate K.p data wbar s p.1) (d : Multiset View) (j : ℕ) :
    pairE (fun u => potNF K data wbar Fail (withPair K.p data s p u) (addPair P p u) (addMsg Ms p.1) L d j) ≤
      potNF K data wbar Fail s P Ms L d (j + 1) := by
  unfold potNF potG
  by_cases hL : False ∨ signatureLimit < L.length
  · simp only [ite_eq_left hL, pairE_const, le_refl]
  · simp only [ite_eq_right hL]
    have h := coreG_newPair wbar 0 Fail witnessNear_props hw ENNReal.zero_ne_top hP hM hp0 L hrate d
      (signatureLimit - L.length) j
    rwa [add_zero] at h

theorem coinRiskF_newPair {s : State} {Ms : List Message} (hM : MInv K.p data s Ms) (L : QueryLog SigningSpec)
    (p : Pair) (hp0 : s.cache (pblk K.p data p firstCall) = none) (y : ℕ) :
    pairE (fun u => coinRiskF K data (withPair K.p data s p u) (addMsg Ms p.1) L y) ≤
      coinRiskF K data s Ms L (y + 1) := by
  unfold coinRiskF
  rw [pairE_add, pairE_const, ← offSum_addMsg hM L p.1]
  have h := offSum_newPair (parameter := K.p) (data := data) s p hp0 (live L (addMsg Ms p.1))
    (live_nodup L (addMsg_nodup hM.nodup _))
  calc _ ≤ ((live L (addMsg Ms p.1)).map fun m => offMass K.p data s m).sum + rateS + (y : ℝ≥0∞) * rateS :=
        add_le_add h le_rfl
    _ = _ := by push_cast; ring

/-- A new pair pays `2^-D dropK κ (budget - 1)` to the contact potential. -/
theorem psiF_newPair {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    NewPairPaysF K data Qtot model (fun budget => ν * dropK κ (budget - 1)) (psiF K data wbar κ Fail Lmax) := by
  intro budget s P Ms L d R hb hB p hp0
  have hw := hfair.le_one
  set ℓ := (livePairs L P).length with hℓ
  by_cases hcap : 1 ≤ lam Lmax ℓ budget
  · refine Or.inl (le_trans hcap ?_)
    unfold psiF psiCoreF
    exact le_add_self
  refine Or.inr ?_
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) budget)
  have hrate : MsgLive L p.1 → Rate K.p data wbar s p.1 := fun hlive =>
    rate_of_fair hfair s p.1 (by have := hB.count p.1; omega) (le_trans (landedCount_le hB.pinv L hlive) hlen)
  have hM := hB.minv
  obtain ⟨y, rfl⟩ : ∃ y, budget = y + 1 := ⟨budget - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hlam : pairE (fun u => lam Lmax (livePairs L (addPair P p u)).length y) ≤ lam Lmax ℓ (y + 1) := by
    by_cases hlive : MsgLive L p.1
    · have hl : ∀ u, lam Lmax (livePairs L (addPair P p u)).length y =
          if Landed (blockIndex (u firstCall)) then lam Lmax (ℓ + 1) y else lam Lmax ℓ y := by
        intro u
        unfold addPair livePairs
        split_ifs with hl
        · rw [List.filter_cons, ite_eq_left (by simpa using hlive), List.length_cons]
          rfl
        · rfl
      simp only [hl]
      exact le_of_eq (lam_newPair Lmax ℓ y)
    · have hl : ∀ u, lam Lmax (livePairs L (addPair P p u)).length y = lam Lmax ℓ y := by
        intro u
        unfold addPair livePairs
        split_ifs with hl
        · rw [List.filter_cons, ite_eq_right (by simpa using hlive)]
          rfl
        · rfl
      simp only [hl, pairE_const]
      exact lam_mono le_rfl (Nat.le_succ y)
  unfold psiF psiCoreF
  rw [pairE_add, add_right_comm]
  refine add_le_add ?_ hlam
  by_cases hL : signatureLimit < L.length
  · simp only [ite_eq_left hL, pairE_const, zero_add]
    exact zero_le
  simp only [ite_eq_right hL]
  have hfresh : ∀ call, s.cache (pblk K.p data p call) = none := hB.pinv.first p hp0
  have hi : ∀ call, K.initial (pblk K.p data p call) = none := fun call =>
    initial_none_of_fresh K.initial s hB.inv.prepared _ (hfresh call)
  have hnf : ∀ (call : DigestCall) (f : FIn), pblk K.p data p call ≠ f.input K.p := fun call f =>
    msg_ne_fleaf (msgInput_digestInput K.p data.root p.1 p.2 call)
  have hw' : ∀ (g : FIn → ℝ≥0∞) u, K.wsum g (withPair K.p data s p u) = K.wsum g s := fun g u =>
    K.wsum_storeAll_other g _ u s (pblk_call_injective K.p data p) hfresh hi hnf
  have hplw : ∀ u f, K.plw (withPair K.p data s p u) f = K.plw s f := by
    intro u f
    have hL : ∀ g, Later (withPair K.p data s p u) f g ↔ Later s f g := fun g => by
      unfold Later withPair
      rw [(storeAll_known _ _ _).2]
    rw [K.plw_eq_wsum, K.plw_eq_wsum, hw']
    simp only [hL]
  set Xu : (DigestCall → HashOutput) → ℝ≥0∞ := fun u => sigRiskF L +
    coinRiskF K data (withPair K.p data s p u) (addMsg Ms p.1) L y +
    potNF K data wbar Fail (withPair K.p data s p u) (addPair P p u) (addMsg Ms p.1) L d y +
    (y : ℝ≥0∞) * ν with hXu
  have hpt : ∀ u, K.wsum (fun f => gA R (coefP K data wbar Fail (withPair K.p data s p u) (addPair P p u)
        (addMsg Ms p.1) L d y f) f) (withPair K.p data s p u) =
      K.wsum (fun f => gA R (min 1 (Xu u + K.plw s f)) f) s := by
    intro u
    rw [hw']
    unfold coefP
    simp only [hplw u, hXu]
  simp only [hpt]
  rw [pairE_add, pairE_const_mul, pairE_sum_range]
  simp only [pairE_const_mul]
  have hX : pairE Xu ≤ sigRiskF L + coinRiskF K data s Ms L (y + 1) + potNF K data wbar Fail s P Ms L d (y + 1) +
      ((y + 1 : ℕ) : ℝ≥0∞) * ν := by
    rw [hXu, pairE_add, pairE_add, pairE_add, pairE_const, pairE_const]
    refine add_le_add (add_le_add (add_le_add le_rfl (coinRiskF_newPair K data hM L p hp0 y))
      (potNF_newPair K data wbar Fail hw hB.pinv hM hp0 L hrate d y)) ?_
    gcongr
    exact_mod_cast Nat.le_succ y
  have hcoef : pairE (fun u => K.wsum (fun f => gA R (min 1 (Xu u + K.plw s f)) f) s) ≤
      K.wsum (fun f => gA R (coefP K data wbar Fail s P Ms L d (y + 1) f) f) s := by
    refine le_trans (tsum_wsum_gA_le K _ R s fun u f => Xu u + K.plw s f)
      (wsum_mono_g K (fun f => gA_min_mono R ?_ f) s)
    show pairE (fun u => Xu u + K.plw s f) ≤ _
    rw [pairE_add, pairE_const]
    exact add_le_add hX le_rfl
  have hlev : ∀ j, pairE (fun u => levelF K data wbar Fail (withPair K.p data s p u) (addPair P p u)
      (addMsg Ms p.1) L d j) ≤ levelF K data wbar Fail s P Ms L d (j + 1) := by
    intro j
    unfold levelF
    refine le_trans (pairE_min_leF _) (min_le_min le_rfl ?_)
    rw [pairE_add, pairE_add, pairE_const]
    refine add_le_add (add_le_add (coinRiskF_newPair K data hM L p hp0 j)
      (potNF_newPair K data wbar Fail hw hB.pinv hM hp0 L hrate d j)) ?_
    gcongr
    exact_mod_cast Nat.le_succ j
  have hL1 : ∀ j, levelF K data wbar Fail s P Ms L d j ≤ 1 := fun j => min_le_left _ _
  have hstock : ∑ j ∈ Finset.range y, κ j * pairE (fun u => levelF K data wbar Fail (withPair K.p data s p u)
      (addPair P p u) (addMsg Ms p.1) L d j) ≤
      ∑ j ∈ Finset.range (y + 1), κ j * levelF K data wbar Fail s P Ms L d j + dropK κ y := by
    rw [Finset.sum_range_succ', dropK]
    calc ∑ j ∈ Finset.range y, κ j * pairE (fun u => levelF K data wbar Fail (withPair K.p data s p u)
          (addPair P p u) (addMsg Ms p.1) L d j)
        ≤ ∑ j ∈ Finset.range y, (κ (j + 1) * levelF K data wbar Fail s P Ms L d (j + 1) + (κ j - κ (j + 1))) :=
          Finset.sum_le_sum fun j _ => by
            calc κ j * pairE _ ≤ κ j * levelF K data wbar Fail s P Ms L d (j + 1) := by gcongr; exact hlev j
              _ ≤ (κ (j + 1) + (κ j - κ (j + 1))) * levelF K data wbar Fail s P Ms L d (j + 1) := by
                  gcongr; exact le_add_tsub
              _ = κ (j + 1) * levelF K data wbar Fail s P Ms L d (j + 1) +
                    (κ j - κ (j + 1)) * levelF K data wbar Fail s P Ms L d (j + 1) := add_mul _ _ _
              _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right' (hL1 _))
      _ = ∑ j ∈ Finset.range y, κ (j + 1) * levelF K data wbar Fail s P Ms L d (j + 1) +
            ∑ j ∈ Finset.range y, (κ j - κ (j + 1)) := Finset.sum_add_distrib
      _ ≤ _ := add_le_add le_self_add le_rfl
  calc _ ≤ K.wsum (fun f => gA R (coefP K data wbar Fail s P Ms L d (y + 1) f) f) s
        + ν * (∑ j ∈ Finset.range (y + 1), κ j * levelF K data wbar Fail s P Ms L d j + dropK κ y) :=
        add_le_add hcoef (mul_le_mul_right hstock _)
    _ = _ := by ring

end NewPair

section Ordinary

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- Any other ordinary query pays `wA4` to the contact potential, once `2^-D ≤ payB_y + κ_y 2^-D`. -/
theorem psiF_ordinary (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate) (hw : wbar ≤ 1) {payB : ℕ → ℝ≥0∞}
    (hκ : ∀ y, ν ≤ payB y + κ y * ν) (Lmax : ℕ) :
    OrdinaryPaysF K data Qtot model (wA4 K κ payB) (psiF K data wbar κ Fail Lmax) := by
  intro budget s P Ms L d R hb hB x hnew
  obtain ⟨y, rfl⟩ : ∃ y, budget = y + 1 := ⟨budget - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine le_trans ?_ (add_le_add le_rfl (show (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB y) *
    (if IsFleafIn K.p x then 1 else 0) ≤ wA4 K κ payB (.inl x) (y + 1) by
      unfold wA4
      simp only [Nat.add_sub_cancel]
      split_ifs <;> simp))
  have hmass : ∑' r, Pr{let x ← (ordinaryStep model x s.known s)}[x = r] = 1 := by simp
  unfold psiF psiCoreF
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
  rw [add_right_comm]
  refine add_le_add ?_ (lam_mono le_rfl (Nat.le_succ y))
  by_cases hL : signatureLimit < L.length
  · simp only [ite_eq_left hL, mul_zero, tsum_zero, zero_le]
  simp only [ite_eq_right hL]
  set C' := sigRiskF L + coinRiskF K data s Ms L y + potNF K data wbar Fail s P Ms L d y + (y : ℝ≥0∞) * ν
    with hC'
  set Cb := sigRiskF L + coinRiskF K data s Ms L (y + 1) + potNF K data wbar Fail s P Ms L d (y + 1) +
    ((y + 1 : ℕ) : ℝ≥0∞) * ν with hCb
  set V := levelF K data wbar Fail s P Ms L d y with hV
  set S := ∑ j ∈ Finset.range y, κ j * levelF K data wbar Fail s P Ms L d j with hS
  set f1 : ℝ≥0∞ := if IsFleafIn K.p x then 1 else 0 with hf1
  have hpt : ∀ r ∈ support (ordinaryStep model x s.known s),
      K.wsum (fun f => gA R (coefP K data wbar Fail r.2 P Ms L d y f) f) r.2 +
          ν * ∑ j ∈ Finset.range y, κ j * levelF K data wbar Fail r.2 P Ms L d j ≤
        wsumP K C' R r.2 + ν * S := by
    intro r hr
    have hext := ordinaryStep_extends model x s r hr
    have hblocks := same_blocks (parameter := K.p) (data := data) hext (ordinaryStep_cache_ne model x s r hr) hnew
    have hcalls : ∀ q : Pair, LandedIn K.p data s q → ∀ call,
        r.2.cache (pblk K.p data q call) = s.cache (pblk K.p data q call) := by
      intro q hq call
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hB.pinv.all q hq call)
      rw [hw]
      exact hext.1 _ w hw
    have hcoin : ∀ j, coinRiskF K data r.2 Ms L j = coinRiskF K data s Ms L j := fun j => by
      unfold coinRiskF
      simp only [offMass_blocks hblocks]
    have hgrow : ∀ j, potNF K data wbar Fail r.2 P Ms L d j ≤ potNF K data wbar Fail s P Ms L d j := fun j =>
      potG_grow wbar 0 Fail witnessNear_props (fun _ _ _ h => h) hw ENNReal.zero_ne_top hext hblocks
        hcalls (fun q hq => (hB.pinv.mem q).1 hq) Ms L d le_rfl
    refine add_le_add (wsum_mono_g K (fun f => gA_mono R ?_ f) r.2)
      (mul_le_mul_right (Finset.sum_le_sum fun j _ => mul_le_mul_right ?_ _) _)
    · rw [hC']; unfold coefP; rw [hcoin]
      gcongr
      exact hgrow y
    · unfold levelF; rw [hcoin]
      gcongr
      exact hgrow j
  have hCC : C' + ν ≤ Cb := by
    rw [hC', hCb]
    calc sigRiskF L + coinRiskF K data s Ms L y + potNF K data wbar Fail s P Ms L d y + (y : ℝ≥0∞) * ν + ν
        = sigRiskF L + coinRiskF K data s Ms L y + potNF K data wbar Fail s P Ms L d y +
            ((y + 1 : ℕ) : ℝ≥0∞) * ν := by
          push_cast
          ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl (coinRiskF_mono K data s Ms L (Nat.le_succ y)))
          (potNF_mono K data wbar Fail hw s P (fun q hq => (hB.pinv.mem q).1 hq) Ms L d (Nat.le_succ y))) le_rfl
  have hmean := wsumP_ordinary K model hMp hMi hB.inv hB.gc hB.rinv x hCC
  have hf1le : f1 ≤ 1 := by rw [hf1]; split_ifs <;> simp
  have hC0le : ν * min 1 C' * f1 ≤ (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB y) * f1 + κ y * ν * V := by
    have hsig : sigRiskF L ≤ (signatureLimit : ℝ≥0∞) * revRate := by
      unfold sigRiskF
      gcongr
      exact_mod_cast Nat.sub_le _ _
    have hC0V : min 1 C' ≤ sigRiskF L + V := by
      calc min 1 C' = min 1 (sigRiskF L + (coinRiskF K data s Ms L y + potNF K data wbar Fail s P Ms L d y +
            (y : ℝ≥0∞) * ν)) := by
            rw [hC']
            congr 1
            ring
        _ ≤ _ := min_one_add_le_addF _ _
    calc ν * min 1 C' * f1 ≤ (ν * sigRiskF L + ν * V) * f1 := by
          rw [← mul_add]
          gcongr
      _ ≤ (ν * ((signatureLimit : ℝ≥0∞) * revRate) + (payB y + κ y * ν * V)) * f1 := by
          gcongr
          rw [hV]
          unfold levelF
          exact capped_split1F (hκ y) _
      _ = (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB y) * f1 + κ y * ν * V * f1 := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right' hf1le)
  calc _ ≤ ∑' r, Pr{let x ← (ordinaryStep model x s.known s)}[x = r] * (wsumP K C' R r.2 + ν * S) := by
        refine tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ support (ordinaryStep model x s.known s)
        · exact mul_le_mul_right (hpt r hr) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
    _ = ∑' r, Pr{let x ← (ordinaryStep model x s.known s)}[x = r] * wsumP K C' R r.2 + ν * S := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
    _ ≤ (wsumP K Cb R s + ν * min 1 C' * f1) + ν * S := add_le_add hmean le_rfl
    _ ≤ wsumP K Cb R s + ((ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB y) * f1 + κ y * ν * V) +
          ν * S := by
        gcongr
    _ = wsumP K Cb R s + ν * (S + κ y * V) + (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB y) * f1 := by ring
    _ = K.wsum (fun f => gA R (coefP K data wbar Fail s P Ms L d (y + 1) f) f) s +
          ν * ∑ j ∈ Finset.range (y + 1), κ j * levelF K data wbar Fail s P Ms L d j +
          (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB y) * f1 := by
        rw [Finset.sum_range_succ]
        rfl

end Ordinary

section Start

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

theorem potNF_start (known : HiddenReveal.Knowledge Coordinate) (total : ℕ) :
    potNF K data wbar Fail (DebtState.start K.initial known) [] [] [] 0 total =
      total * (startNearF wbar total + failMass Fail) + signatureLimit * failMass Fail := by
  unfold potNF potG
  rw [ite_eq_right (by simp)]
  unfold coreG
  simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.sub_zero]
  rfl

/-- The contact potential at the start: the capped risks of the levels below the budget and the cap term. -/
theorem psiF_start (Lmax : ℕ) (known : HiddenReveal.Knowledge Coordinate) (total : ℕ) :
    psiF K data wbar κ Fail Lmax (DebtState.start K.initial known) [] [] [] 0 [] total =
      ν * ∑ j ∈ Finset.range total, κ j * min 1 ((j : ℝ≥0∞) * rateS +
        ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) + signatureLimit * failMass Fail) + (j : ℝ≥0∞) * ν) +
        lam Lmax 0 total := by
  unfold psiF psiCoreF
  rw [ite_eq_right (by simp)]
  have hw0 : ∀ g, K.wsum g (DebtState.start K.initial known) = 0 := fun g => by
    unfold Ctx.wsum
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [ite_eq_right]
    intro h
    cases h
  rw [hw0, zero_add]
  unfold levelF coinRiskF live
  simp only [potNF_start, List.filter_nil, List.map_nil, List.sum_nil, zero_add]
  rfl

end Start

end leanSphincs.Security.ForsPotential
