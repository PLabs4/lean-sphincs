module

public import Proof.SmallBudget.Contact.Bound
public import Proof.Own.Contact
public import Proof.Own.Verify

@[expose] public section

/-! The FORS contact potential (A4) at the adversary's own count: the potential `psiF` is read at a level `y`
that only paid queries lower (those of the adversary and of the final verification). A signing call keeps the
level: the signer queries no FORS leaf input, and the pairs it creates are of its own message, which is signed
afterwards. The contact bound `a4F_bound` (`a4F_bound_vh`) holds at every interpreter budget, with the payments `payAdv`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open HiddenReveal PotentialA
open leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### A new pair and any other paid query -/

section NewPair

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- A new pair, read by a paid query from the level `y + 1`, pays `2^-D dropK κ y` to the contact potential. The
fair rate is asked of a message whose signature was not requested, whose cached count is at most `Qtot`. -/
theorem psiF_newPair {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    NewPairPaysF K data Qtot model (fun budget => ν * dropK κ (budget - 1)) (psiF K data wbar κ Fail Lmax) := by
  intro y s P Ms L d R hB p hp0
  have hw := hfair.le_one
  set ℓ := (livePairs L P).length with hℓ
  by_cases hcap : 1 ≤ lam Lmax ℓ (y + 1)
  · refine Or.inl (le_trans hcap ?_)
    unfold psiF psiCoreF
    exact le_add_self
  refine Or.inr ?_
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) (y + 1))
  have hrate : MsgLive L p.1 → Rate K.p data wbar s p.1 := fun hlive =>
    rate_of_fair hfair s p.1 (by have := countInvOwn_live hB.count p.1 hlive; omega)
      (le_trans (landedCount_le hB.pinv L hlive) hlen)
  have hM := hB.minv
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

/-- Any other paid query, from the level `y + 1`, pays `wA4` to the contact potential, once
`2^-D ≤ payB_y + κ_y 2^-D`. -/
theorem psiF_ordinary (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
    (hMi : model.incoming = Address.inputCoordinate) (hw : wbar ≤ 1) {payB : ℕ → ℝ≥0∞}
    (hκ : ∀ y, ν ≤ payB y + κ y * ν) (Lmax : ℕ) :
    OrdinaryPaysF K data Qtot model (wA4 K κ payB) (psiF K data wbar κ Fail Lmax) := by
  intro y s P Ms L d R hB x hnew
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

/-! ### One contact through a signing call -/

section Contact

variable (K : Ctx) (data : PublicData) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)

variable {K data model}

include hMp hMi hMo in
/-- One contact through a signing call, at any interpreter budget, from the invariant of the pairs alone: the
mean of its weight times its capped coefficient after the call is at most their product before, with the reveal
rate and the mass off the identity of the message added to the coefficient. -/
theorem sign_contact {m : Message} {budget : ℕ} {s : State} {P : List Pair}
    {R : List Coordinate} (hP : PInv K.p data s P)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (f : FIn) (Cd : ℝ≥0∞) (Z : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞) (hZ : ∀ o, Z o ≤ 1) :
    ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] *
        (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (Cd + Z o1) f else 0) ≤
      K.cw s f * gA R (revRate + offMass K.p data s m + Cd +
        ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) budget s}[x = o1] *
          Z o1) f := by
  set run := interp K.tg K.initial model (signCostSource K.p data m) budget s with hrun
  set nm : ℝ≥0∞ := offMass K.p data s m with hnm
  have hfacts := fun o1 (ho1 : o1 ∈ support run) => sign_step_facts (R := R) hMp hMi hMo o1 ho1 f
  obtain ⟨hmean, hopen⟩ := sign_cw_mean (m := m) (R := R) hMp hMi hMo f
  have hmass : ∑' o1, Pr{let x ← run}[x = o1] = 1 := HiddenDebt.interp_mass _ _ _ _ _ _
  by_cases hS : Settled R f
  · unfold gA
    rw [ite_eq_left hS, mul_one]
    refine le_trans (tsum_le_tsum fun o1 => mul_le_mul_right ?_ _) hmean
    split_ifs with h1 h2
    · rw [mul_one]
    · exact absurd (settled_append hS _) h2
    · exact zero_le
  have hkind : ∀ p call, K.tg.kind (pblk K.p data p call) = .none := fun p call =>
    hmsg _ (msgInput_digestInput K.p data.root p.1 p.2 call)
  have hpi : PairInv K.p data m s := pairInv_of_pinv hP m
  have hPO : ∑' o1, Pr{let x ← run}[x = o1] * (if OpensF f o1.1.2.1 then 1 else 0) ≤ revRate + nm := by
    refine le_trans (le_of_eq (tsum_congr fun o1 => ?_)) (le_trans (reveal_le_all K.tg K.initial model K.p data m
      hparse hkind hpi budget f.index f.κ f.leaf)
      (add_le_add le_rfl (hitMass_le_offMass s m)))
    unfold OpensF
    congr 1
    split_ifs <;> rfl
  set PO := ∑' o1, Pr{let x ← run}[x = o1] * (if OpensF f o1.1.2.1 then 1 else 0) with hPOdef
  set PN := ∑' o1, Pr{let x ← run}[x = o1] * (if OpensF f o1.1.2.1 then 0 else 1) with hPNdef
  set EZ := ∑' o1, Pr{let x ← run}[x = o1] * Z o1 with hEZ
  have hsum1 : PO + PN = 1 := by
    rw [hPOdef, hPNdef, ← tsum_add, ← hmass]
    refine tsum_congr fun o1 => ?_
    split_ifs <;> simp
  have hpt : ∀ o1 ∈ support run,
      (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (Cd + Z o1) f else 0) ≤
        (1 + Cd) * ((if OpensF f o1.1.2.1 then 1 else 0) * K.cw o1.2 f) +
          K.cw s f * ((if OpensF f o1.1.2.1 then 0 else 1) * Cd + Z o1) := by
    intro o1 ho1
    obtain ⟨-, -, hsame, hset⟩ := hfacts o1 ho1
    split_ifs with hsome hO
    · -- an opening: the coefficient is at most `1 + Cd`
      refine le_add_right ?_
      rw [one_mul, mul_comm (1 + Cd)]
      refine mul_le_mul_right ?_ _
      unfold gA
      split_ifs
      · exact le_add_right le_rfl
      · rw [add_comm 1 Cd]
        exact add_le_add le_rfl (hZ o1)
    ·
      rw [zero_mul, mul_zero, zero_add, one_mul, hsame hO]
      unfold gA
      rw [ite_eq_right (fun h => hO (hset h hS))]
    · exact zero_le
    · exact zero_le
  have hE : ∑' o1, Pr{let x ← run}[x = o1] * (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (Cd + Z o1) f else 0) ≤
      (1 + Cd) * (K.cw s f * PO) + K.cw s f * (PN * Cd + EZ) := by
    calc _ ≤ ∑' o1, Pr{let x ← run}[x = o1] * ((1 + Cd) * ((if OpensF f o1.1.2.1 then 1 else 0) * K.cw o1.2 f) +
          K.cw s f * ((if OpensF f o1.1.2.1 then 0 else 1) * Cd + Z o1)) := by
          refine tsum_le_tsum fun o1 => ?_
          by_cases ho1 : o1 ∈ support run
          · exact mul_le_mul_right (hpt o1 ho1) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
      _ = ∑' o1, ((1 + Cd) * (Pr{let x ← run}[x = o1] * ((if OpensF f o1.1.2.1 then 1 else 0) * K.cw o1.2 f)) +
          K.cw s f * Cd * (Pr{let x ← run}[x = o1] * (if OpensF f o1.1.2.1 then 0 else 1)) +
          K.cw s f * (Pr{let x ← run}[x = o1] * Z o1)) := tsum_congr fun o1 => by ring
      _ = (1 + Cd) * ∑' o1, Pr{let x ← run}[x = o1] * ((if OpensF f o1.1.2.1 then 1 else 0) * K.cw o1.2 f) +
          K.cw s f * (PN * Cd + EZ) := by
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left, ← hPNdef, ← hEZ]
          ring
      _ ≤ (1 + Cd) * (K.cw s f * PO) + K.cw s f * (PN * Cd + EZ) := by gcongr
  refine le_trans hE ?_
  unfold gA
  rw [ite_eq_right hS]
  calc (1 + Cd) * (K.cw s f * PO) + K.cw s f * (PN * Cd + EZ)
      = K.cw s f * (PO + (PO + PN) * Cd + EZ) := by ring
    _ = K.cw s f * (PO + Cd + EZ) := by rw [hsum1, one_mul]
    _ ≤ K.cw s f * (revRate + nm + Cd + EZ) := by gcongr

end Contact

/-! ### The near potential after a signing call -/

section SignPoint

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) {W : View → Multiset View → ℝ≥0∞} (wbar b0 : ℝ≥0∞)
  (Fail : Finset (Fin (2 ^ subtreeHeight))) (m : Message)

/-- `sign_pointG_level` at any interpreter budget, with no hypothesis on the count of cached digests: the
potential after the call is read at any level `k' ≤ K`, which the signer's queries do not lower. -/
theorem sign_pointG_own (hW : WitnessProps W) {gate : State → Prop}
    (hgate : ∀ s s' : State, Extends s s' → gate s → gate s')
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : wbar ≤ 1) (hb0 : b0 ≠ ⊤) (budget : ℕ) (s : State) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate) (hprep : Prepared initial s)
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) (hD : DInv R d)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) {k' K : ℕ} (hk : k' ≤ K) :
    potG parameter data W wbar b0 Fail gate out.2 (newPairs parameter data m s out.2 ++ P) (addMsg Ms m)
        (L ++ [⟨m, r⟩]) (discAfter parameter data m s d out) k' ≤
      canonL parameter data W wbar b0 Fail m s P Ms L d gate K out :=
  sign_pointG_level tg initial model parameter data wbar b0 Fail (Fintype.card Randomness + budget) m hW hgate
    hparse hfail hw hb0 budget s P Ms L d R hprep hP hM hD (countInv_card parameter data s budget) out hout r hr hk

end SignPoint

/-! ### A signing call -/

section SignPays

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)

include hMp hMi hMo in
/-- A signing call on a fresh message is paid by the contact potential at a fixed level `y`, at any interpreter
budget: no query of the signer lowers the level. -/
theorem psiF_sign (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : wbar ≤ 1) (Lmax : ℕ) :
    SignPaysF K data Qtot model (psiF K data wbar κ Fail Lmax) := by
  intro budget y s P Ms L d R hB m hm
  have hkind : ∀ p call, K.tg.kind (pblk K.p data p call) = .none := fun p call =>
    hmsg _ (msgInput_digestInput K.p data.root p.1 p.2 call)
  have hM := hB.minv
  set run := interp K.tg K.initial model (signCostSource K.p data m) budget s with hrun
  set ℓ := (livePairs L P).length with hℓ
  have hmass : ∑' o1, Pr{let x ← (run)}[x = o1] = 1 := HiddenDebt.interp_mass _ _ _ _ _ _
  have hlam : ∀ (o1 : Run HashInput Coordinate (Option Signature) × State) (r : Option Signature),
      lam Lmax (livePairs (L ++ [⟨m, r⟩]) (newPairs K.p data m s o1.2 ++ P)).length
        y ≤ lam Lmax ℓ y := by
    intro o1 r
    refine lam_mono ?_ le_rfl
    unfold livePairs
    rw [List.filter_append]
    have hnew : (newPairs K.p data m s o1.2).filter
        (fun q => decide (MsgLive (L ++ [⟨m, r⟩]) q.1)) = [] := by
      refine List.filter_eq_nil_iff.2 fun q hq => ?_
      obtain ⟨hqm, _, _⟩ := (mem_newPairs K.p data m s).1 hq
      simp only [decide_eq_true_eq, msgLive_append, not_and, not_not]
      exact fun _ => hqm
    rw [hnew, List.nil_append]
    refine (List.Sublist.length_le ?_)
    refine List.monotone_filter_right _ fun q hq => ?_
    simp only [decide_eq_true_eq, msgLive_append] at hq ⊢
    exact hq.1
  set X : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 (fun r => psiCoreF K data wbar κ Fail o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m)
      (L ++ [⟨m, r⟩]) (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) with hX
  have hsplitX : ∀ o1, o1.1.1.elim 0 (fun r => psiF K data wbar κ Fail Lmax o1.2 (newPairs K.p data m s o1.2 ++ P)
      (addMsg Ms m) (L ++ [⟨m, r⟩]) (discAfter K.p data m s d o1) (R ++ o1.1.2.1) y) ≤
      X o1 + lam Lmax ℓ y := by
    intro o1
    cases hres : o1.1.1 with
    | none => simp only [Option.elim]; exact zero_le
    | some r =>
        simp only [hX, hres, Option.elim]
        unfold psiF
        exact add_le_add le_rfl (hlam o1 r)
  suffices hmain : ∑' o1, Pr{let x ← (run)}[x = o1] * X o1 ≤ psiCoreF K data wbar κ Fail s P Ms L d R y by
    calc _ ≤ ∑' o1, Pr{let x ← (run)}[x = o1] * (X o1 + lam Lmax ℓ y) :=
          tsum_le_tsum fun o1 => mul_le_mul_right (hsplitX o1) _
      _ = ∑' o1, Pr{let x ← (run)}[x = o1] * X o1 + lam Lmax ℓ y := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
      _ ≤ _ := by
          unfold psiF
          exact add_le_add hmain le_rfl
  by_cases hL : signatureLimit ≤ L.length
  · refine le_of_eq_of_le (tsum_eq_zero_iff.2 fun o1 => ?_) zero_le
    cases hres : o1.1.1 with
    | none => simp only [hX, hres, Option.elim, mul_zero]
    | some r =>
        simp only [hX, hres, Option.elim]
        unfold psiCoreF
        rw [ite_eq_left (by simp only [List.length_append, List.length_singleton]; omega), mul_zero]
  push Not at hL
  set nm : ℝ≥0∞ := offMass K.p data s m with hnm
  set restSum : ℝ≥0∞ := ((restMsgs m L Ms).map fun m' => offMass K.p data s m').sum with hrestSum
  set cl : ℕ → ℝ≥0∞ := fun j => restSum + (j : ℝ≥0∞) * rateS with hcl
  have hcoinsplit : ∀ j, coinRiskF K data s Ms L j = nm + cl j := fun j => by
    unfold coinRiskF
    rw [offSum_split hM hm, add_assoc]
  set Cd : ℝ≥0∞ := ((signatureLimit - (L.length + 1) : ℕ) : ℝ≥0∞) * revRate + cl y + (y : ℝ≥0∞) * ν
    with hCd
  set canon : ℕ → Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun k o1 =>
    canonL K.p data witnessNear wbar 0 Fail m s P Ms L d (fun _ => False) k o1 with hcanon
  set Z : FIn → Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun f o1 =>
    min 1 (canon y o1 + K.plw o1.2 f) with hZ
  have hZ1 : ∀ f o, Z f o ≤ 1 := fun _ _ => min_le_left _ _
  have hse : ∀ k, ∑' o1, Pr{let x ← (run)}[x = o1] * canon k o1 ≤ potNF K data wbar Fail s P Ms L d k := fun k =>
    sign_expectG_level K.tg K.initial model K.p data wbar 0 Fail m witnessNear_props (fun _ => False) hparse
      hkind ENNReal.zero_ne_top budget k s P Ms L hm d hM (pairInv_of_pinv hB.pinv m)
  have hpoint : ∀ o1 ∈ support run, ∀ r, o1.1.1 = some r → ∀ k' K', k' ≤ K' →
      potNF K data wbar Fail o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
          (discAfter K.p data m s d o1) k' ≤
        canon K' o1 := fun o1 ho1 r hr k' K' hk =>
    sign_pointG_own K.tg K.initial model K.p data wbar 0 Fail m witnessNear_props (fun _ _ _ h => h)
      hparse (hfail m) hw ENNReal.zero_ne_top budget s P Ms L d R hB.inv.prepared hB.pinv hM
      hB.dinv o1 ho1 r hr hk
  -- the call records no FORS leaf query and keeps the order of the recorded ones
  have hrecdAll : ∀ o1 ∈ support run, ∀ f, Ctx.Recd o1.2 f ↔ Ctx.Recd s f := fun o1 ho1 f =>
    ⟨interp_recd_avoid K model hMp hMi _ (avoids_source_fleaf K.p K.p data m) budget s o1
      ho1 f, fun h => (interp_extends K.tg K.initial model _ budget s o1 ho1).2.2 _ h⟩
  have hlater : ∀ o1 ∈ support run, ∀ f g, Later o1.2 f g ↔ Later s f g := by
    intro o1 ho1 f g
    obtain ⟨pre, hpre⟩ := interp_guesses_suffix K.tg K.initial model _ budget s o1 ho1
    exact later_of_suffix hpre (fun g h => (hrecdAll o1 ho1 g).1 h) f g
  have hpt : ∀ o1 ∈ support run,
      X o1 ≤
        (∑ f, if Ctx.Recd s f then
          (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (min 1 (Cd + Z f o1)) f else 0) else 0) +
        ν * ∑ j ∈ Finset.range y, κ j * min 1 (cl j + canon j o1 + (j : ℝ≥0∞) * ν) := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        simp only [hX, hres, Option.elim]
        exact zero_le
    | some r =>
        simp only [hX, hres, Option.elim]
        unfold psiCoreF
        rw [ite_eq_right (by simp only [List.length_append, List.length_singleton]; omega)]
        have hrecd := hrecdAll o1 ho1
        have hlen : signatureLimit - (L ++ [(⟨m, r⟩ : (_ : Message) × Option Signature)]).length =
            signatureLimit - (L.length + 1) := by simp
        have hcoin : ∀ j, coinRiskF K data o1.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) j = cl j := fun j => by
          unfold coinRiskF
          rw [offSum_after K.tg K.initial model m budget s Ms L o1 ho1 r]
        have hcoef : ∀ f, coefP K data wbar Fail o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m)
            (L ++ [⟨m, r⟩]) (discAfter K.p data m s d o1) y f ≤ min 1 (Cd + Z f o1) := by
          intro f
          unfold coefP sigRiskF
          rw [hlen, hcoin]
          refine le_trans (min_le_min le_rfl ?_) (min_one_add_min_leF Cd (canon y o1 + K.plw o1.2 f))
          rw [hCd]
          calc _ ≤ ((signatureLimit - (L.length + 1) : ℕ) : ℝ≥0∞) * revRate + cl y + canon y o1 +
                (y : ℝ≥0∞) * ν + K.plw o1.2 f :=
                add_le_add (add_le_add (add_le_add le_rfl (hpoint o1 ho1 r hres y y le_rfl)) le_rfl) le_rfl
            _ = _ := by ring
        refine add_le_add ?_ ?_
        · refine le_trans (wsum_mono_g K (fun f => gA_mono _ (hcoef f) f) o1.2) (le_of_eq ?_)
          unfold Ctx.wsum
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [Option.isSome_some, ite_true]
          by_cases hr : Ctx.Recd s f
          · rw [ite_eq_left ((hrecd f).2 hr), ite_eq_left hr, mul_comm]
          · rw [ite_eq_right (fun h => hr ((hrecd f).1 h)), ite_eq_right hr]
        · refine mul_le_mul_right ?_ _
          refine Finset.sum_le_sum fun j _ => ?_
          unfold levelF
          rw [hcoin]
          gcongr
          exact hpoint o1 ho1 r hres j j le_rfl
  have hplwE : ∀ f, ∑' o1, Pr{let x ← (run)}[x = o1] * K.plw o1.2 f ≤ K.plw s f := by
    intro f
    calc ∑' o1, Pr{let x ← (run)}[x = o1] * K.plw o1.2 f
        = ∑' o1, Pr{let x ← (run)}[x = o1] * ∑ g, (if f.Rel g ∧ Later s f g then K.cw o1.2 g else 0) := by
          refine tsum_congr fun o1 => ?_
          by_cases ho1 : o1 ∈ support run
          · congr 1
            unfold Ctx.plw
            refine Finset.sum_congr rfl fun g _ => ?_
            simp only [hlater o1 ho1 f g]
          · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
      _ = ∑ g, ∑' o1, Pr{let x ← (run)}[x = o1] * (if f.Rel g ∧ Later s f g then K.cw o1.2 g else 0) := by
          simp only [Finset.mul_sum]
          rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      _ ≤ K.plw s f := by
          unfold Ctx.plw
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · exact (sign_cw_mean (m := m) (R := R) hMp hMi hMo g).1
          · simp
  set EZ : FIn → ℝ≥0∞ := fun f => ∑' o1, Pr{let x ← (run)}[x = o1] * Z f o1 with hEZ
  have hEZle : ∀ f, EZ f ≤ min 1 (potNF K data wbar Fail s P Ms L d y + K.plw s f) := fun f =>
    le_trans (tsum_min_leF _ _) (min_le_min le_rfl (by
      calc ∑' o1, Pr{let x ← (run)}[x = o1] * (canon y o1 + K.plw o1.2 f)
          = ∑' o1, Pr{let x ← (run)}[x = o1] * canon y o1 +
              ∑' o1, Pr{let x ← (run)}[x = o1] * K.plw o1.2 f := by
            simp only [mul_add, tsum_add]
        _ ≤ _ := add_le_add (hse y) (hplwE f)))
  have hcontact : ∀ f, ∑' o1, Pr{let x ← (run)}[x = o1] *
      (if Ctx.Recd s f then
        (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (min 1 (Cd + Z f o1)) f else 0) else 0) ≤
      if Ctx.Recd s f then K.cw s f * gA R (min 1 (revRate + nm + Cd + EZ f)) f else 0 := by
    intro f
    by_cases hr : Ctx.Recd s f
    · simp only [ite_eq_left hr]
      have h1 : ∑' o1, Pr{let x ← (run)}[x = o1] *
          (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (min 1 (Cd + Z f o1)) f else 0) ≤
          K.cw s f * gA R (revRate + nm + Cd + EZ f) f :=
        le_trans (tsum_le_tsum fun o1 => mul_le_mul_right (by
            split_ifs
            · exact mul_le_mul_right (gA_mono _ (min_le_right _ _) f) _
            · exact le_rfl) _)
          (sign_contact hMp hMi hMo hB.pinv hparse hmsg f Cd (Z f) (hZ1 f))
      have h2 : ∑' o1, Pr{let x ← (run)}[x = o1] *
          (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (min 1 (Cd + Z f o1)) f else 0) ≤ K.cw s f :=
        le_trans (tsum_le_tsum fun o1 => mul_le_mul_right (by
            split_ifs
            · exact mul_le_of_le_one_right' (gA_le_one _ (min_le_left _ _) f)
            · exact zero_le) _)
          (sign_cw_mean (m := m) (R := R) hMp hMi hMo f).1
      exact le_gA_min h1 h2
    · simp only [ite_eq_right hr, mul_zero, tsum_zero, le_refl]
  have hlevel : ∀ j, ∑' o1, Pr{let x ← (run)}[x = o1] * min 1 (cl j + canon j o1 + (j : ℝ≥0∞) * ν) ≤
      levelF K data wbar Fail s P Ms L d j := by
    intro j
    refine le_trans (tsum_min_leF _ _) (min_le_min le_rfl ?_)
    rw [hcoinsplit j]
    calc ∑' o1, Pr{let x ← (run)}[x = o1] * (cl j + canon j o1 + (j : ℝ≥0∞) * ν) =
          cl j + ∑' o1, Pr{let x ← (run)}[x = o1] * canon j o1 + (j : ℝ≥0∞) * ν := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
      _ ≤ nm + cl j + potNF K data wbar Fail s P Ms L d j + (j : ℝ≥0∞) * ν :=
          add_le_add (add_le_add le_add_self (hse j)) le_rfl
  calc _ ≤ ∑' o1, Pr{let x ← (run)}[x = o1] *
        ((∑ f, if Ctx.Recd s f then
          (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (min 1 (Cd + Z f o1)) f else 0) else 0) +
          ν * ∑ j ∈ Finset.range y, κ j * min 1 (cl j + canon j o1 + (j : ℝ≥0∞) * ν)) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support run
        · exact mul_le_mul_right (hpt o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = (∑ f, ∑' o1, Pr{let x ← (run)}[x = o1] *
          (if Ctx.Recd s f then
            (if o1.1.1.isSome then K.cw o1.2 f * gA (R ++ o1.1.2.1) (min 1 (Cd + Z f o1)) f else 0) else 0)) +
          ν * ∑ j ∈ Finset.range y, κ j *
            ∑' o1, Pr{let x ← (run)}[x = o1] * min 1 (cl j + canon j o1 + (j : ℝ≥0∞) * ν) := by
        simp only [mul_add, tsum_add, Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
          Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun o1 => by ring
    _ ≤ (∑ f, if Ctx.Recd s f then K.cw s f * gA R (min 1 (revRate + nm + Cd + EZ f)) f else 0) +
          ν * ∑ j ∈ Finset.range y, κ j * levelF K data wbar Fail s P Ms L d j :=
        add_le_add (Finset.sum_le_sum fun f _ => hcontact f)
          (mul_le_mul_right (Finset.sum_le_sum fun j _ => mul_le_mul_right (hlevel j) _) _)
    _ ≤ psiCoreF K data wbar κ Fail s P Ms L d R y := by
        unfold psiCoreF
        rw [ite_eq_right (by omega)]
        have hXc : ∀ f, min 1 (revRate + nm + Cd + EZ f) ≤ coefP K data wbar Fail s P Ms L d y f := by
          intro f
          unfold coefP sigRiskF
          refine min_le_min le_rfl ?_
          rw [hcoinsplit, hCd]
          have hn : ((signatureLimit - L.length : ℕ) : ℝ≥0∞) =
              ((signatureLimit - (L.length + 1) : ℕ) : ℝ≥0∞) + 1 := by
            rw [show signatureLimit - L.length = (signatureLimit - (L.length + 1)) + 1 by omega, Nat.cast_add,
              Nat.cast_one]
          rw [hn]
          calc revRate + nm + (((signatureLimit - (L.length + 1) : ℕ) : ℝ≥0∞) * revRate + cl y +
                (y : ℝ≥0∞) * ν) + EZ f
              = (((signatureLimit - (L.length + 1) : ℕ) : ℝ≥0∞) + 1) * revRate + (nm + cl y) +
                  (y : ℝ≥0∞) * ν + EZ f := by ring
            _ ≤ (((signatureLimit - (L.length + 1) : ℕ) : ℝ≥0∞) + 1) * revRate + (nm + cl y) +
                  (y : ℝ≥0∞) * ν + (potNF K data wbar Fail s P Ms L d y + K.plw s f) :=
                add_le_add le_rfl (le_trans (hEZle f) (min_le_right _ _))
            _ = _ := by ring
        refine add_le_add ?_ le_rfl
        unfold Ctx.wsum
        refine Finset.sum_le_sum fun f _ => ?_
        split_ifs
        · rw [mul_comm]
          exact mul_le_mul_left (gA_mono R (hXc f) f) _
        · exact le_rfl

end SignPays

/-! ### The end of the game -/

section Final

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

theorem potNF_ge_of_near (hw : wbar ≤ 1) {y : ℕ} {s : State} {P : List Pair} {Ms : List Message}
    {d : Multiset View}
    {R : List Coordinate} (hP : PInv K.p data s P) (hD : DInv R d) {T : Coordinate → Digest}
    {forgery : SignedMessage} {L : QueryLog SigningSpec} {verified : Bool}
    (h : ForsNearRecorded s T K data.root (forgery, L, verified) R) :
    1 ≤ potNF K data wbar Fail s P Ms L d y := by
  obtain ⟨hvalid, digest, hdig, hland, hunsigned, κ, -, hcov⟩ := h
  set q : Pair := (forgery.message, forgery.signature.randomness) with hq
  have hpb : cachedDigest s.cache K.p data.root forgery.message forgery.signature.randomness =
      (pcache K.p data q.1 s q.2).map truncateMessageDigest := rfl
  rw [hpb] at hdig
  cases h0 : pcache K.p data q.1 s q.2 with
  | none =>
      rw [h0] at hdig
      cases hdig
  | some u =>
      rw [h0] at hdig
      have hdig' : truncateMessageDigest u = digest := by simpa using hdig
      subst hdig'
      have hlanded : LandedIn K.p data s q :=
        ⟨u firstCall, cached_of_pcache K.p data (p := q) h0 firstCall,
          by rwa [Concrete.digestIndex_truncate] at hland⟩
      have hqP := (hP.mem q).2 hlanded
      have hv : pview K.p data s q = Lifetime.localDigestView (truncateMessageDigest u) :=
        pview_of_pcache (q := q) h0
      unfold potNF potG
      rw [ite_eq_right (by
        rintro (h | h)
        · exact h
        · exact absurd hvalid (by simp [SigningTranscript.Valid]; omega))]
      unfold coreG
      refine le_trans ?_ (le_trans (List.le_sum_of_mem (List.mem_map_of_mem hqP)) (le_self_add.trans le_self_add))
      unfold candG
      rw [ite_eq_left (show Unsigned L q from hunsigned)]
      split_ifs
      · exact le_rfl
      · calc (1 : ℝ≥0∞) ≤ witnessNear (pview K.p data s q) d := by
              rw [hv]
              exact nearWitness_pos hD _ κ hcov
          _ ≤ _ := base_le_candValueG wbar witnessNear_props hw s Ms L d _ _ q

/-- The end of the game: the contact potential at any level pays the final value of A4. -/
theorem psiF_final (hw : wbar ≤ 1) (Lmax : ℕ) :
    FinalPaysF K data Qtot model (psiF K data wbar κ Fail Lmax) (finalA4 K data.root) := by
  intro y s P Ms L d R hB forgery verified
  simp only [finalA4, Option.elim]
  by_cases hL : signatureLimit < L.length
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => ?_) zero_le
    exact absurd h.1 (by simp [SigningTranscript.Valid]; omega)
  unfold psiF psiCoreF
  rw [ite_eq_right hL]
  refine le_trans ?_ (le_trans le_self_add le_self_add)
  set near : Prop := 1 ≤ potNF K data wbar Fail s P Ms L d y with hnear
  set Pair : FIn → (Coordinate → Digest) → Prop := fun f T =>
    ∃ g ∈ (Finset.univ : Finset FIn), (f.Rel g ∧ Later s f g) ∧ K.FCT T s g with hPair
  have hsub : ∀ T, SigningTranscript.Valid L ∧ A4ev K data.root T s (forgery, L, verified) R →
      ∃ f ∈ (Finset.univ : Finset FIn), K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near ∨ Pair f T) := by
    rintro T ⟨-, h | h | h⟩
    · obtain ⟨index, κ, leaf, hmem, v, hfct, hrec⟩ := h
      exact ⟨⟨index, κ, leaf, v⟩, Finset.mem_univ _, hfct, hrec, Or.inl hmem⟩
    · have hn : 1 ≤ potNF K data wbar Fail s P Ms L d y :=
        potNF_ge_of_near K data wbar Fail hw hB.pinv hB.dinv h
      obtain ⟨-, digest, -, -, -, κ, ⟨v, hfct, hrec⟩, -⟩ := h
      exact ⟨_, Finset.mem_univ _, hfct, hrec, Or.inr (Or.inl hn)⟩
    ·
      obtain ⟨f, g, hrel, hf, hrf, hg, hrg⟩ := h
      have hne : (f.inC, f.v) ≠ (g.inC, g.v) := fun e => hrel.2 (by rw [FIn.key_inj e])
      rcases older_total hne hrf hrg with h1 | h1
      · exact ⟨f, Finset.mem_univ _, hf, hrf, Or.inr (Or.inr ⟨g, Finset.mem_univ _, ⟨hrel, h1⟩, hg⟩)⟩
      · exact ⟨g, Finset.mem_univ _, hg, hrg,
          Or.inr (Or.inr ⟨f, Finset.mem_univ _, ⟨FIn.rel_symm hrel, h1⟩, hf⟩)⟩
  calc Pr{let T ← (completion s.known)}[SigningTranscript.Valid L ∧ A4ev K data.root T s (forgery, L, verified) R]
      ≤ Pr{let T ← (completion s.known)}[∃ f ∈ (Finset.univ : Finset FIn),
          K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near ∨ Pair f T)] :=
        prEvent_mono_of_support _ _ _ fun T _ h => hsub T h
    _ ≤ ∑ f ∈ (Finset.univ : Finset FIn),
          Pr{let T ← (completion s.known)}[K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near ∨ Pair f T)] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ K.wsum (fun f => gA R (coefP K data wbar Fail s P Ms L d y f) f) s := by
        unfold Ctx.wsum
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hr : Ctx.Recd s f
        · rw [ite_eq_left hr]
          dsimp only
          have hfct : Pr{let T ← (completion s.known)}[K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near ∨ Pair f T)]
              ≤ K.cw s f :=
            le_trans (prEvent_mono_of_support _ _ _ fun T _ h => h.1) (le_of_eq (K.prob_fct s f))
          by_cases hSN : Settled R f ∨ near
          · refine le_trans hfct (le_mul_of_one_le_left zero_le ?_)
            unfold gA
            split_ifs with hS
            · exact le_rfl
            · rcases hSN with h | h
              · exact absurd h hS
              · unfold coefP
                exact le_min le_rfl (le_trans h (le_trans le_add_self (le_trans le_self_add le_self_add)))
          ·
            have hS : ¬Settled R f := fun h => hSN (Or.inl h)
            have hpair : Pr{let T ← (completion s.known)}[K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near ∨ Pair f T)]
                ≤ K.cw s f * K.plw s f := by
              calc _ ≤ Pr{let T ← (completion s.known)}[∃ g ∈ (Finset.univ : Finset FIn),
                    K.FCT T s f ∧ (f.Rel g ∧ Later s f g) ∧ K.FCT T s g] :=
                    prEvent_mono_of_support _ _ _ fun T _ h => by
                      obtain ⟨g, hg, hc, hgT⟩ := (h.2.2.resolve_left hS).resolve_left fun hn => hSN (Or.inr hn)
                      exact ⟨g, hg, h.1, hc, hgT⟩
                _ ≤ ∑ g ∈ (Finset.univ : Finset FIn),
                      Pr{let T ← (completion s.known)}[K.FCT T s f ∧ (f.Rel g ∧ Later s f g) ∧ K.FCT T s g] :=
                    prEvent_exists_finset_le _ _ _
                _ ≤ ∑ g, K.cw s f * (if f.Rel g ∧ Later s f g then K.cw s g else 0) := by
                    refine Finset.sum_le_sum fun g _ => ?_
                    by_cases hc : f.Rel g ∧ Later s f g
                    · rw [ite_eq_left hc, ← K.prob_fct2 s f g (FIn.outC_ne_of_rel hc.1)]
                      exact prEvent_mono_of_support _ _ _ fun T _ h => ⟨h.1, h.2.2⟩
                    · rw [ite_eq_right hc, mul_zero,
                        prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => hc h.2.1]
                _ = K.cw s f * K.plw s f := by rw [← Finset.mul_sum]; rfl
            have hg : gA R (coefP K data wbar Fail s P Ms L d y f) f = coefP K data wbar Fail s P Ms L d y f :=
              ite_eq_right hS
            rw [hg]
            calc _ ≤ K.cw s f * min 1 (K.plw s f) := by
                  rcases le_total 1 (K.plw s f) with h | h
                  · rw [min_eq_left h, mul_one]
                    exact hfct
                  · rw [min_eq_right h]
                    exact hpair
              _ ≤ K.cw s f * coefP K data wbar Fail s P Ms L d y f := by
                  unfold coefP
                  gcongr
                  exact le_add_self
              _ = _ := mul_comm _ _
        · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => hr h.2.1, ite_eq_right hr]

end Final

/-! ### The bound -/

section Bound

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : model.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)

include hMp hMi hMo in
/-- The contact bound at the adversary's own count: in the lazy run, at any interpreter budget, of an adversary
that never repeats a message and itself makes at most `a` hash queries, the expected final value of A4 is at
most the start potential at a level `y` with `a + vh ≤ y` (`vh` bounding the hash queries of a verification)
plus the payments `wA4` of the paid queries: those of the adversary and of the final verification. -/
theorem a4F_bound_vh (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (y : ℕ) {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : y ≤ Cmax)
    {payB : ℕ → ℝ≥0∞} (hκ : ∀ y, ν ≤ payB y + κ y * ν)
    (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (hnr : NoRepeat M [])
    {a vh : ℕ} (hown : OwnBound M a)
    (hverify : ∀ forgery : SignedMessage,
      HashBound (Concrete.verify (⟨data.root, K.p⟩ : PublicKey) forgery.message forgery.signature) vh)
    (hy : a + vh ≤ y)
    (known : HiddenReveal.Knowledge Coordinate) (hinv : K.Inv (DebtState.start K.initial known)) (budget : ℕ) :
    ∑' out, Pr{let x ← interp K.tg K.initial model (advProg K.p data M []) budget (DebtState.start K.initial known)}[x = out] *
        finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      (ν * ∑ j ∈ Finset.range y, κ j * min 1 ((j : ℝ≥0∞) * rateS +
          ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) + signatureLimit * failMass Fail) + (j : ℝ≥0∞) * ν) +
        lam Lmax 0 y) +
        payAdv K.tg K.initial model (fun z _ x => wA4 K κ payB (.inl x) (z + 1)) K.p data
          (fun forgery => Concrete.verify ⟨data.root, K.p⟩ forgery.message forgery.signature) M y budget
          (DebtState.start K.initial known) := by
  rw [← psiF_start K data wbar κ Fail Lmax known y]
  exact final_le_startF K data model (wA4 K κ payB) (fun level => ν * dropK κ (level - 1)) hMp hMi hparse
    (fun p call y => wA4_newPair K data κ payB p call y) hmsg hclean y
    (fun _ _ => rfl) (finalA4_le_one K data.root) (finalA4_store K data.root)
    (psiF_newPair K data wbar κ Fail y model hfair hQ)
    (psiF_ordinary K data wbar κ Fail y model hMp hMi hfair.le_one hκ Lmax)
    (psiF_sign K data wbar κ Fail y model hMp hMi hMo hparse hmsg hfail hfair.le_one Lmax)
    (psiF_final K data wbar κ Fail y model hfair.le_one Lmax) M hnr hown hverify hy known hinv budget

include hMp hMi hMo in
/-- The contact bound at the adversary's own count, from a level `y` with `a + verifierHashCalls ≤ y`. -/
theorem a4F_bound (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (y : ℕ) {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : y + digestAttemptLimit ≤ Cmax)
    {payB : ℕ → ℝ≥0∞} (hκ : ∀ y, ν ≤ payB y + κ y * ν)
    (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (hnr : NoRepeat M [])
    (a : ℕ) (hown : OwnBound M a) (hy : a + verifierHashCalls ≤ y)
    (known : HiddenReveal.Knowledge Coordinate) (hinv : K.Inv (DebtState.start K.initial known)) (budget : ℕ) :
    ∑' out, Pr{let x ← interp K.tg K.initial model (advProg K.p data M []) budget (DebtState.start K.initial known)}[x = out] *
        finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      (ν * ∑ j ∈ Finset.range y, κ j * min 1 ((j : ℝ≥0∞) * rateS +
          ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) + signatureLimit * failMass Fail) + (j : ℝ≥0∞) * ν) +
        lam Lmax 0 y) +
        payAdv K.tg K.initial model (fun z _ x => wA4 K κ payB (.inl x) (z + 1)) K.p data
          (fun forgery => Concrete.verify ⟨data.root, K.p⟩ forgery.message forgery.signature) M y budget
          (DebtState.start K.initial known) :=
  a4F_bound_vh K data wbar κ Fail model hMp hMi hMo hparse hmsg hclean hfail y hfair
    (le_trans (Nat.le_add_right _ _) hQ) hκ M hnr hown (fun _ => verify_hashBound _ _ _) hy known hinv budget

end Bound

end leanSphincs.Security.ForsPotential
