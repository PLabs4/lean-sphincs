module

public import leanSphincs.Proof.SmallBudget.Contact.Signing

@[expose] public section

/-! **The end of the game for the contact potential, and the bound.** At the end, a recorded contact
at a revealed secret, a near cover with a recorded contact, or two related recorded contacts, against a
completed table, has probability at most the weighted recorded contacts with their coefficients: a
contact has the chance of its weight, settled contacts pay one, a near cover makes the capped
near potential one, and two related recorded contacts are charged to the earlier one, whose
coefficient carries the weights of its later partners. Through the whole game the event is paid by the
start potential and `2^-D (N rate) + payB` per FORS leaf query.

In the comments of this file `D` is `digestBits`, the bits of a hash value (144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open HiddenReveal PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


/-! ### The event -/

/-- Two recorded FORS contacts at different leaves of one index, against a completed table. -/
def RecordedPairA (K : Ctx) (T : Coordinate → Digest) (s : State) : Prop :=
  ∃ f g : FIn, f.Rel g ∧ K.FCT T s f ∧ Ctx.Recd s f ∧ K.FCT T s g ∧ Ctx.Recd s g

/-- **The event of A4** against a completed table: a recorded contact at a revealed secret, a
near cover with a recorded contact, or two related recorded contacts. -/
def A4ev (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State) (outcome : Outcome)
    (R : List Coordinate) : Prop :=
  (∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ R ∧ RecordedContactAt s T K index κ leaf) ∨
  ForsNearRecorded s T K root outcome R ∨
  RecordedPairA K T s

/-- The final value of A4: the chance of a valid transcript and the event over the completion. -/
noncomputable def finalA4 (K : Ctx) (root : Digest) : FinalF := fun o R s =>
  o.elim 0 fun outcome =>
    Pr{let T ← completion s.known}[SigningTranscript.Valid outcome.2.1 ∧ A4ev K root T s outcome R]

/-- The final value of A4 is at most one. -/
theorem finalA4_le_one (K : Ctx) (root : Digest) (o : Option HiddenBridge.Outcome) (R : List Coordinate)
    (s : State) : finalA4 K root o R s ≤ 1 := by
  unfold finalA4
  cases o with
  | none => exact zero_le_one
  | some outcome =>
      rw [Option.elim_some]
      exact prEvent_le_one _

/-! ### The event is monotone in the cache -/

/-- A cached digest stays cached when the run caches more. -/
theorem cachedDigest_mono {s s' : State} (hext : Extends s s') {parameter : PublicParameter}
    {root : Digest} {message : Message} {randomness : Randomness} {digest : MessageDigest}
    (h : cachedDigest s.cache parameter root message randomness = some digest) :
    cachedDigest s'.cache parameter root message randomness = some digest := by
  unfold cachedDigest at h ⊢
  cases h0 : Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
      s.cache (messageDigestInput parameter root message randomness) with
  | none =>
      rw [h0] at h
      cases h
  | some w =>
      rw [h0] at h
      rw [allSome_of_eq _ w fun call => hext.1 _ _ (allSome_some h0 call)]
      exact h

/-- **A fresh cache entry keeps the event of A4**: every part of it is monotone in the cache and in
the guesses. -/
theorem a4ev_store (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State) (outcome : Outcome)
    (R : List Coordinate) (x : HashInput) (u : HashOutput) (hx : s.cache x = none)
    (h : A4ev K root T s outcome R) : A4ev K root T (s.store x u) outcome R := by
  have hext := extends_store s x u hx
  have hrec : ∀ index κ leaf, RecordedContactAt s T K index κ leaf →
      RecordedContactAt (s.store x u) T K index κ leaf := by
    rintro index κ leaf ⟨v, ⟨w, ⟨hc, hi⟩, ht⟩, hr⟩
    exact ⟨v, ⟨w, ⟨hext.1 _ _ hc, hi⟩, ht⟩, hext.2.2 _ hr⟩
  have hfct : ∀ f, K.FCT T s f → K.FCT T (s.store x u) f := fun f ⟨w, ⟨hc, hi⟩, ht⟩ =>
    ⟨w, ⟨hext.1 _ _ hc, hi⟩, ht⟩
  rcases h with ⟨index, κ, leaf, hmem, hc⟩ | ⟨hvalid, digest, hdig, hland, hunsigned, κ, hc, hcov⟩ |
      ⟨f, g, hrel, hf, hrf, hg, hrg⟩
  · exact Or.inl ⟨index, κ, leaf, hmem, hrec _ _ _ hc⟩
  · exact Or.inr (Or.inl ⟨hvalid, digest, cachedDigest_mono hext hdig, hland, hunsigned, κ, hrec _ _ _ hc, hcov⟩)
  · exact Or.inr (Or.inr ⟨f, g, hrel, hfct f hf, hext.2.2 _ hrf, hfct g hg, hext.2.2 _ hrg⟩)

/-- The final value of A4 grows with a fresh cache entry. -/
theorem finalA4_store (K : Ctx) (root : Digest) (o : Option HiddenBridge.Outcome) (R : List Coordinate)
    (s : State) (x : HashInput) (u : HashOutput) (hx : s.cache x = none) :
    finalA4 K root o R s ≤ finalA4 K root o R (s.store x u) := by
  unfold finalA4
  cases o with
  | none => exact le_rfl
  | some outcome =>
      simp only [Option.elim]
      exact prEvent_mono_of_support _ _ _ fun T _ h => ⟨h.1, a4ev_store K root T s outcome R x u hx h.2⟩

/-! ### The end of the game -/

section Final

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- A near cover of a valid finished game makes the near potential at least one. -/
theorem potNF_ge_of_near (hw : wbar ≤ 1) {budget : ℕ} {s : State} {P : List Pair} {Ms : List Message}
    {d : Multiset View}
    {R : List Coordinate} (hB : BInvF K data Qtot model s P Ms d R budget) {T : Coordinate → Digest}
    {forgery : Forgery} {L : QueryLog SigningSpec} {verified : Bool}
    (h : ForsNearRecorded s T K data.root (forgery, L, verified) R) :
    1 ≤ potNF K data wbar Fail s P Ms L d budget := by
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
      have hqP := (hB.pinv.mem q).2 hlanded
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
              exact nearWitness_pos hB.dinv _ κ hcov
          _ ≤ _ := base_le_candValueG wbar witnessNear_props hw s Ms L d _ _ q

/-- **The end of the game.** -/
theorem psiF_final (hw : wbar ≤ 1) (Lmax : ℕ) :
    FinalPaysF K data Qtot model (psiF K data wbar κ Fail Lmax) (finalA4 K data.root) := by
  intro budget s P Ms L d R hB forgery verified
  simp only [finalA4, Option.elim]
  by_cases hL : signatureLimit < L.length
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => ?_) zero_le
    exact absurd h.1 (by simp [SigningTranscript.Valid]; omega)
  unfold psiF psiCoreF
  rw [ite_eq_right hL]
  refine le_trans ?_ (le_trans le_self_add le_self_add)
  set near : Prop := 1 ≤ potNF K data wbar Fail s P Ms L d budget with hnear
  set Pair : FIn → (Coordinate → Digest) → Prop := fun f T =>
    ∃ g ∈ (Finset.univ : Finset FIn), (f.Rel g ∧ Later s f g) ∧ K.FCT T s g with hPair
  have hsub : ∀ T, SigningTranscript.Valid L ∧ A4ev K data.root T s (forgery, L, verified) R →
      ∃ f ∈ (Finset.univ : Finset FIn), K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near ∨ Pair f T) := by
    rintro T ⟨-, h | h | h⟩
    · obtain ⟨index, κ, leaf, hmem, v, hfct, hrec⟩ := h
      exact ⟨⟨index, κ, leaf, v⟩, Finset.mem_univ _, hfct, hrec, Or.inl hmem⟩
    · have hn := potNF_ge_of_near K data wbar Fail Qtot model hw hB h
      obtain ⟨-, digest, -, -, -, κ, ⟨v, hfct, hrec⟩, -⟩ := h
      exact ⟨_, Finset.mem_univ _, hfct, hrec, Or.inr (Or.inl hn)⟩
    · -- two related recorded contacts: charged to the earlier one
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
    _ ≤ K.wsum (fun f => gA R (coefP K data wbar Fail s P Ms L d budget f) f) s := by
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
          · -- a later related contact: at most the weight times the weight of the later partners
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
            have hg : gA R (coefP K data wbar Fail s P Ms L d budget f) f = coefP K data wbar Fail s P Ms L d budget f :=
              ite_eq_right hS
            rw [hg]
            calc _ ≤ K.cw s f * min 1 (K.plw s f) := by
                  rcases le_total 1 (K.plw s f) with h | h
                  · rw [min_eq_left h, mul_one]
                    exact hfct
                  · rw [min_eq_right h]
                    exact hpair
              _ ≤ K.cw s f * coefP K data wbar Fail s P Ms L d budget f := by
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
/-- **The contact bound.** In the lazy run of the rest of the game of an adversary that never
repeats a message, a valid finished game with the event A4 has chance at most the start potential
(the coin risk `j (2 − landing)/2^D`, the near forecast and the future-pair risk `j 2^-D` of each level `j`,
together capped at one, and the cap term `lam Lmax 0 total`) plus `2^-D N rate + payB` per expected FORS leaf query, once
`2^-D ≤ payB + κ 2^-D`. -/
theorem a4F_bound (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (total : ℕ) {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : total ≤ Cmax)
    {payB : ℕ → ℝ≥0∞} (hκ : ∀ y, ν ≤ payB y + κ y * ν)
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (hnr : NoRepeat M [])
    (known : HiddenReveal.Knowledge Coordinate) (hinv : K.Inv (DebtState.start K.initial known)) :
    ∑' out, Pr{let x ← interp K.tg K.initial model (advProg K.p data M []) total (DebtState.start K.initial known)}[x = out] *
        finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      (ν * ∑ j ∈ Finset.range total, κ j * min 1 ((j : ℝ≥0∞) * rateS +
          ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) + signatureLimit * failMass Fail) + (j : ℝ≥0∞) * ν) +
        lam Lmax 0 total) +
        expW K model (wA4 K κ payB) (advProg K.p data M []) total (DebtState.start K.initial known) := by
  rw [← psiF_start K data wbar κ Fail Lmax known total]
  exact final_le_startF K data model (wA4 K κ payB) (fun budget => ν * dropK κ (budget - 1)) hMp hMi hparse
    (fun p call y => wA4_newPair K data κ payB p call y) hmsg hclean total
    (fun _ _ => rfl) (finalA4_le_one K data.root) (finalA4_store K data.root)
    (psiF_newPair K data wbar κ Fail total model hfair hQ)
    (psiF_ordinary K data wbar κ Fail total model hMp hMi hfair.le_one hκ Lmax)
    (psiF_sign K data wbar κ Fail total model hMp hMi hMo hparse hmsg hfail hfair.le_one Lmax)
    (psiF_final K data wbar κ Fail total model hfair.le_one Lmax) M hnr known hinv

end Bound

/-! ### Constant weights -/

theorem dropK_const (c : ℝ≥0∞) (y : ℕ) : dropK (fun _ => c) y = 0 := by
  simp [dropK]

/-- With constant level weights a message-digest query pays nothing, and the weight of a trace is the
payment of a FORS leaf query times their number. -/
theorem wlog_wA4_const (K : Ctx) (κ payB : ℝ≥0∞) :
    ∀ (y : ℕ) (log : List (Entry HashInput)),
      wlog (wA4 K (fun _ => κ) (fun _ => payB)) y log =
        (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * (fleafCount (IsFleafIn K.p) log : ℝ≥0∞)
  | _, [] => by simp [wlog, fleafCount]
  | y, .inl x :: log => by
      rw [wlog, wlog_wA4_const K κ payB, fleafCount_cons_inl]
      simp only [wA4, dropK_const, mul_zero, ite_self, add_zero]
      split_ifs <;> ring
  | y, .inr a :: log => by
      rw [wlog, wlog_wA4_const K κ payB, fleafCount_cons_inr]
      simp [wA4]

theorem expW_wA4_const (K : Ctx) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
    (κ payB : ℝ≥0∞) {α : Type} (prog : OracleComp CostSpec α) (budget : ℕ) (s : State) :
    expW K model (wA4 K (fun _ => κ) (fun _ => payB)) prog budget s =
      (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) *
        ∑' out, Pr{let x ← interp K.tg K.initial model prog budget s}[x = out] *
          (fleafCount (IsFleafIn K.p) out.1.2.2.1 : ℝ≥0∞) := by
  unfold expW
  simp only [wlog_wA4_const]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun out => by ring

end leanSphincs.Security.ForsPotential

