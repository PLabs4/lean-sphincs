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

end NewPair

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
