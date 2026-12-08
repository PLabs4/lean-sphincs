module

public import Proof.Reduction.NoRepeat
public import Proof.Own.OneCoin

@[expose] public section

/-! The one-coin FORS potential through an adversary that never repeats a message, at its own count: from the
level `y`, at least the hash queries of the adversary and of the verification, the game is paid by the
potential at `y` and the payments `payAdv` of its own queries and of the verification. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable


section Induction

variable (parameter : PublicParameter) (data : PublicData) (wbar b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The verification of at most `n` hash queries, from the level `y + n`. -/
theorem goodO_finish (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax)
    (rate : PayRate) (hrate : ∀ z s x, (pays tg initial s (.inl (.inr (.inl x))) : ℝ≥0∞) ≤ rate z s x)
    (hinv : RateInv tg rate) (L : QueryLog SigningSpec) (forgery : SignedMessage) (y n : ℕ)
    (hn : HashBound (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature :
      OracleComp HashSpec Bool) n) :
    GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L (finishGame parameter data L forgery) (y + n)
      (payHash model rate (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature)
        (fun _ _ _ _ => 0) (y + n)) := by
  unfold finishGame
  exact goodO_liftHash parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair hQ L
    rate hrate _ _ (fun _ _ _ _ => 0) (fun _ _ => payInv_zero tg) hinv y
    (fun v z _ => goodO_pure parameter data wbar b0 Fail Qtot Lmax tg initial model hfair.le_one L forgery v z) n hn

/-- The game of an adversary that never repeats a message is paid by the one-coin potential at the level `y`
and the payments of its own queries and of the verification, for a rate at least the baseline payment that
does not see a presampled answer. The verification makes at most `vh` hash queries. -/
theorem goodO_advProg_rate (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax)
    (rate : PayRate) (hrate : ∀ z s x, (pays tg initial s (.inl (.inr (.inl x))) : ℝ≥0∞) ≤ rate z s x)
    (hinv : RateInv tg rate) (vh : ℕ)
    (hverify : ∀ (pk : PublicKey) (message : Message) (signature : Signature),
      HashBound (Concrete.verify pk message signature : OracleComp HashSpec Bool) vh) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a y : ℕ),
      OwnBound M a → a + vh ≤ y → NoRepeat M (L.map Sigma.fst) →
        GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L (advProg parameter data M L) y
          (payAdv tg initial model rate parameter data
            (fun forgery => Concrete.verify ⟨data.root, parameter⟩ forgery.message forgery.signature) M y) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L a y _ hy _
      rw [advProg_pure, payAdv_pure]
      obtain ⟨y0, rfl⟩ : ∃ y0, y = y0 + vh := ⟨y - vh, by omega⟩
      exact goodO_finish parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair hQ
        rate hrate hinv L forgery y0 vh (hverify _ _ _)
  | query_bind input next ih =>
      intro L a y ha hy hnr
      rcases input with (draw | bytes) | message
      · rw [advProg_draw, payAdv_draw]
        exact goodO_draw parameter data wbar b0 Fail Qtot Lmax tg initial model L draw _ y _ fun v =>
          ih v L a y ((ownBound_draw draw next a).1 ha v) hy (hnr v)
      · rw [advProg_hash, payAdv_hash]
        obtain ⟨ha1, hrest⟩ := (ownBound_hash bytes next a).1 ha
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact goodO_ordinary parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair hQ L
          bytes _ y' (fun s => rate y' s bytes) (fun s => hrate y' s bytes) _
          (fun v => payInv_payAdv tg initial model rate hinv parameter data _ (next v) y')
          fun v => ih v L (a - 1) y' (hrest v) (by omega) (hnr v)
      · rw [advProg_sign, payAdv_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine goodO_sign tg initial model parameter data wbar b0 Fail Qtot message Lmax hparse hkind hfail
          hfair.le_one L hm _ y _ fun r => ih r _ a y ((ownBound_sign message next a).1 ha r) hy ?_
        rw [List.map_append]
        exact hrest r

/-- The game at the adversary's own count, each digest query of the adversary and of the verification paying
one baseline, whatever the state. -/
theorem goodO_advProg (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot + digestAttemptLimit ≤ Cmax) (vh : ℕ)
    (hverify : ∀ (pk : PublicKey) (message : Message) (signature : Signature),
      HashBound (Concrete.verify pk message signature : OracleComp HashSpec Bool) vh) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec) (a y : ℕ),
      OwnBound M a → a + vh ≤ y → NoRepeat M (L.map Sigma.fst) →
        GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L (advProg parameter data M L) y
          (payAdv tg initial model (fun _ _ x => if tg.digest x then (1 : ℝ≥0∞) else 0) parameter data
            (fun forgery => Concrete.verify ⟨data.root, parameter⟩ forgery.message forgery.signature) M y) :=
  goodO_advProg_rate parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfail hfair
    (Nat.le_of_add_right_le hQ) _ (fun _ s x => pays_le_digest tg initial s x)
    (rateInv_const tg fun _ x => if tg.digest x then (1 : ℝ≥0∞) else 0) vh hverify

end Induction

end leanSphincs.Security.ForsPotential
