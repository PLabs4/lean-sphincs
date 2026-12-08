module

public import Proof.CoverPotential.OneCoin
public import Proof.Own.SignCount
public import Proof.Own.PayInv

@[expose] public section

/-! The one-coin FORS potential at the adversary's own count. The potential and the count of cached digests
are read at a level `y`, the number of paid hash queries still allowed, not at the interpreter
budget: a paid query takes the level from `y + 1` to `y`, a signing call keeps it. The payments of the rest of
the run are a payment functional (`GoodO`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-! ### The baseline payment of a query -/

section Count

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)

/-- The baseline payment of a query is at most the digest indicator of its input. -/
theorem pays_le_digest (s : State) (x : HashInput) :
    (pays tg initial s (.inl (.inr (.inl x))) : ℝ≥0∞) ≤ if tg.digest x then 1 else 0 := by
  by_cases hd : tg.digest x <;> by_cases hr : Realized tg initial s <;> simp [pays, hd, hr]

end Count

/-! ### Paid programs -/

section GoodO

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A program whose final value is paid by the potential at the level `y` and the payments `E`. -/
def GoodO (L : QueryLog SigningSpec) (prog : OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E : PayFn) :
    Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    Prepared initial s → PInv parameter data s P → MInv parameter data s Ms → DInv R d →
      CountInvOwn parameter data Qtot L s y →
      ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] * finalValue parameter data tg initial R out ≤
        potO parameter data w b0 Fail tg initial Lmax s P Ms L d y + b0 * E budget s

theorem goodO_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E' : Fin (draw + 1) → PayFn)
    (h : ∀ v, GoodO parameter data w b0 Fail Qtot Lmax tg initial model L (next v) y (E' v)) :
    GoodO parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM (CostSpec.query (.inl (.inl draw))) >>= next) y (payDraw draw fun v => E' v) := by
  intro budget s P Ms d R hprep hP hM hD hC
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        (potO parameter data w b0 Fail tg initial Lmax s P Ms L d y + b0 * E' v budget s) :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R hprep hP hM hD hC) _
    _ ≤ _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
        refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) (le_of_eq ?_)
        unfold payDraw
        simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

/-- A new pair: one of its blocks is read fresh, and the others are presampled. The interpreter budget
`budget` is the one after the query; the level goes from `y + 1` to `y`. -/
theorem new_pair_boundO {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec)
    (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (E' : HashOutput → PayFn)
    (hE : ∀ v, PayInv tg (E' v))
    (h : ∀ v, GoodO parameter data w b0 Fail Qtot Lmax tg initial model L (next v) y (E' v))
    (budget : ℕ) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View)
    (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (hC : CountInvOwn parameter data Qtot L s (y + 1)) (p : Pair) (c : DigestCall)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        ∑' out, Pr{let x ← interp tg initial model (next v) budget (s.store (pblk parameter data p c) v)}[x = out] * finalValue parameter data tg initial R out ≤
      potO parameter data w b0 Fail tg initial Lmax s P Ms L d (y + 1) +
        b0 * ((if Realized tg initial s then 0 else 1) +
          ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
            E' v budget (s.store (pblk parameter data p c) v)) := by
  set n := signatureLimit - L.length with hn
  set ℓ := (livePairs L P).length with hℓ
  have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
  have hpairE : ∀ F : (DigestCall → HashOutput) → ℝ≥0∞,
      pairE F = ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ * ∑ u, F u := by
    intro F
    unfold pairE
    rw [tsum_uniform_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hFmono : ∀ (out : Run HashInput Coordinate HiddenBridge.Outcome × State) (i : DigestCall)
      (v : HashOutput), out.2.cache (pblk parameter data p i) = none →
      finalValue parameter data tg initial R out ≤
        finalValue parameter data tg initial R (out.1, out.2.store (pblk parameter data p i) v) := by
    intro out i v hc
    have hgrow := (extends_store out.2 (pblk parameter data p i) v hc).1
    unfold finalValue
    cases out.1.1 with
    | none => exact le_rfl
    | some outcome =>
        simp only [Option.elim]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨forsCover_mono parameter data.root outcome _ hgrow h1.1, fun hreal =>
            h1.2 ((realized_store_untargeted tg initial out.2 _ v (hkind p i)).1 hreal)⟩ h2
        · exact bot_le
        · exact le_rfl
  have hpre : ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        ∑' out, Pr{let x ← interp tg initial model (next v) budget (s.store (pblk parameter data p c) v)}[x = out] * finalValue parameter data tg initial R out ≤
      pairE (fun u => ∑' out, Pr{let x ← interp tg initial model (next (u c)) budget (withPair parameter data s p u)}[x = out] * finalValue parameter data tg initial R out) := by
    rw [hpairE]
    exact interp_presample_newF tg initial model (pblk parameter data p)
      (pblk_call_injective parameter data p) (hkind p) c next budget s hfresh _ hFmono
  have hcount : pairE (fun u => E' (u c) budget (withPair parameter data s p u)) =
      ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        E' v budget (s.store (pblk parameter data p c) v) :=
    payInv_newPair tg hkind E' hE budget s p c hfresh
  by_cases hcap : 1 ≤ lam Lmax ℓ (y + 1)
  · -- more landed pairs than the cap: the cap term pays everything
    calc _ ≤ ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] * 1 :=
          tsum_le_tsum fun v => mul_le_mul_right
            (final_le_one parameter data tg initial model (next v) budget _ R) _
      _ ≤ 1 := by simp only [mul_one]; exact OracleComp.tsum_prEvent_le_one _
      _ ≤ lam Lmax ℓ (y + 1) := hcap
      _ ≤ _ := le_trans le_add_self le_self_add
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) (y + 1))
  -- the rate is asked for a message whose signature was not requested: its count is under `Qtot`
  have hrate : MsgLive L p.1 → Rate parameter data w s p.1 := fun hlive =>
    rate_of_fair hfair s p.1 (by have := countInvOwn_live hC p.1 hlive; omega)
      (le_trans (landedCount_le hP L hlive) hlen)
  have hone : ∀ u, ∑' out, Pr{let x ← interp tg initial model (next (u c)) budget (withPair parameter data s p u)}[x = out] * finalValue parameter data tg initial R out ≤
      potO parameter data w b0 Fail tg initial Lmax (withPair parameter data s p u)
          (addPair P p u) (addMsg Ms p.1) L d y +
        b0 * E' (u c) budget (withPair parameter data s p u) := fun u =>
    h (u c) budget _ _ _ d R
      (fun x v hx => (extends_withPair hP hp0 u).1 x v (hprep x v hx)) (pinv_withPair hP hp0 u)
      (minv_withPair hM p u) hD (countInvOwn_withPair hC p u)
  have hlam : pairE (fun u => lam Lmax (livePairs L (addPair P p u)).length y) ≤
      lam Lmax ℓ (y + 1) := by
    by_cases hlive : MsgLive L p.1
    · have hl : ∀ u : DigestCall → HashOutput,
          lam Lmax (livePairs L (addPair P p u)).length y =
          if Landed (blockIndex (u firstCall)) then lam Lmax (ℓ + 1) y
          else lam Lmax ℓ y := by
        intro u
        unfold addPair livePairs
        split_ifs with hl
        · rw [List.filter_cons, ite_eq_left (by simpa using hlive), List.length_cons]
          rfl
        · rfl
      simp only [hl]
      exact le_of_eq (lam_newPair Lmax ℓ y)
    · have hl : ∀ u : DigestCall → HashOutput,
          lam Lmax (livePairs L (addPair P p u)).length y =
            lam Lmax ℓ y := by
        intro u
        unfold addPair livePairs
        split_ifs with hl
        · rw [List.filter_cons, ite_eq_right (by simpa using hlive)]
          rfl
        · rfl
      simp only [hl, pairE_const]
      exact lam_mono le_rfl (Nat.le_succ y)
  refine le_trans (le_trans hpre (pairE_mono hone)) ?_
  rw [pairE_add, pairE_const_mul, hcount, mul_add, ← add_assoc]
  refine add_le_add ?_ le_rfl
  unfold potO
  rw [pairE_add, add_right_comm]
  refine add_le_add ?_ hlam
  by_cases hr : Realized tg initial s ∨ signatureLimit < L.length
  · refine le_of_eq_of_le (b := 0) ?_ bot_le
    unfold pairE
    refine tsum_eq_zero_iff.2 fun u => ?_
    have hr' : Realized tg initial (withPair parameter data s p u) ∨ signatureLimit < L.length :=
      hr.imp (realized_of_extends tg initial (extends_withPair hP hp0 u)) id
    simp only [ite_eq_left hr', mul_zero]
  · have hreal : ¬Realized tg initial s := fun h' => hr (Or.inl h')
    rw [ite_eq_right hreal, mul_one, ite_eq_right hr]
    refine le_trans ?_ (coreO_newPair w b0 Fail hfair.le_one hP hM hp0 L hrate d n y)
    refine pairE_mono fun u => ?_
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- A paid ordinary query: the level goes from `y + 1` to `y`, the query pays `pay`, at least the baseline
payment. The payments of the rest do not see a presampled answer (`PayInv`). -/
theorem goodO_ordinary (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec) (x : HashInput)
    (next : HashOutput → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ) (pay : State → ℝ≥0∞)
    (hpay : ∀ s, (pays tg initial s (.inl (.inr (.inl x))) : ℝ≥0∞) ≤ pay s)
    (E' : HashOutput → PayFn) (hE : ∀ v, PayInv tg (E' v))
    (h : ∀ v, GoodO parameter data w b0 Fail Qtot Lmax tg initial model L (next v) y (E' v)) :
    GoodO parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM (CostSpec.query (.inl (.inr (.inl x)))) >>= next) (y + 1) (payQuery model pay x E') := by
  intro budget s P Ms d R hprep hP hM hD hC
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul, finalValue_abort]
    exact bot_le
  have hEq : payQuery model pay x E' budget s = pay s +
      ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] * E' r.1 (budget - 1) r.2 := by
    simp only [payQuery, ite_eq_left hb]
  rw [finalValue_ordinary tg initial model parameter data R x next budget hb s, hEq]
  by_cases hnew : ∃ (p : Pair) (call : DigestCall), x = pblk parameter data p call ∧
      s.cache (pblk parameter data p firstCall) = none
  · obtain ⟨p, c, rfl, hp0⟩ := hnew
    have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
    rw [ordinaryStep, hparse p c]
    simp only
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
    have hbase : (if Realized tg initial s then (0 : ℝ≥0∞) else 1) ≤ pay s := by
      refine le_trans (le_of_eq ?_) (hpay s)
      by_cases hr : Realized tg initial s <;> simp [pays, hdigest p c, hr]
    refine le_trans (new_pair_boundO parameter data w b0 Fail Qtot Lmax tg initial model hfair hQ L next y E' hE h
      (budget - 1) s P Ms d R hprep hP hM hD hC p c hkind hp0) ?_
    exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hbase le_rfl))
  · calc _ ≤ ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] *
          (potO parameter data w b0 Fail tg initial Lmax s P Ms L d (y + 1) +
            b0 * E' r.1 (budget - 1) r.2) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · refine mul_le_mul_right ?_ _
            have hext := ordinaryStep_extends model x s r hr
            have hblocks := same_blocks (parameter := parameter) (data := data) hext
              (ordinaryStep_cache_ne model x s r hr) hnew
            obtain ⟨hP', -⟩ := same_items parameter data hext (ordinaryStep_cache_ne model x s r hr) hnew hP
            have hland : ∀ q, LandedIn parameter data s q → ∀ call,
                r.2.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) :=
              fun q hq call => landed_blocks hext hP hq call
            have hcnt : CountInvOwn parameter data Qtot L r.2 y := countInvOwn_ordinary model x hC r hr
            refine le_trans (h r.1 (budget - 1) r.2 P Ms d R
              (fun i o hi => hext.1 i o (hprep i o hi)) hP' (minv_blocks hblocks hM) hD hcnt) (add_le_add ?_ le_rfl)
            exact potO_grow w b0 Fail tg initial hfair.le_one Lmax hext hblocks hland
              (fun q hq => (hP.mem q).1 hq) Ms L d (Nat.le_succ y)
          · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
      _ ≤ _ := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
          refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) ?_
          refine le_add_left (le_of_eq ?_)
          simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

theorem goodO_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : SignedMessage) (verified : Bool) (y : ℕ) :
    GoodO parameter data w b0 Fail Qtot Lmax tg initial model L (pure (forgery, L, verified)) y
      (fun _ _ => 0) := by
  intro budget s P Ms d R hprep hP hM hD hC
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  refine le_trans ?_ le_self_add
  unfold finalValue
  simp only [Option.elim, List.append_nil]
  split_ifs with hcov
  swap
  · exact bot_le
  obtain ⟨⟨hvalid, digest, hdig, hland, hunsigned, hcovered⟩, hreal⟩ := hcov
  set q : Pair := (forgery.message, forgery.signature.randomness) with hq
  unfold HiddenBridge.cachedDigest at hdig
  cases h0 : pcache parameter data q.1 s q.2 with
  | none =>
      have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
          s.cache (messageDigestInput parameter data.root forgery.message forgery.signature.randomness)) = none := h0
      rw [h0'] at hdig; cases hdig
  | some a =>
      have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
          s.cache (messageDigestInput parameter data.root forgery.message forgery.signature.randomness)) = some a := h0
      rw [h0'] at hdig
      have hdig' : truncateMessageDigest a = digest := by
        simpa using hdig
      subst hdig'
      have hlanded : LandedIn parameter data s q :=
        ⟨a firstCall, first_of_pcache parameter data h0,
          by rwa [digestIndex_truncate] at hland⟩
      have hqP := (hP.mem q).2 hlanded
      have hv : pview parameter data s q = Lifetime.localDigestView (truncateMessageDigest a) := by
        simp only [pview, h0, Option.elim, viewOf]
      unfold potO
      rw [ite_eq_right (by
        rintro (h | h)
        · exact hreal h
        · exact absurd hvalid (by simp [SigningTranscript.Valid]; omega))]
      refine le_trans ?_ le_self_add
      unfold coreO
      refine le_trans ?_ (le_trans (List.le_sum_of_mem (List.mem_map_of_mem hqP)) (le_self_add.trans le_self_add))
      unfold candO
      rw [ite_eq_left (show Unsigned L q from hunsigned)]
      split_ifs
      · exact le_rfl
      · unfold candValueO
        calc (1 : ℝ≥0∞) ≤ witnessFn (pview parameter data s q) d := by
              unfold witnessFn
              rw [hv]
              exact witness_pos_of_covered hD _ hcovered
          _ ≤ _ := base_le_termO hw (witness_props _) s Ms L _ d _ _

/-- A lifted hash computation of at most `n` queries, all paid: from the level `y + n`, with the payments of
`payHash`; the rest is good at every level from `y` on. -/
theorem goodO_liftHash (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec)
    (rate : PayRate) (hrate : ∀ z s x, (pays tg initial s (.inl (.inr (.inl x))) : ℝ≥0∞) ≤ rate z s x)
    {α : Type} (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpec HiddenBridge.Outcome)
    (E : α → ℕ → PayFn) (hE : ∀ a z, PayInv tg (E a z)) (hinv : RateInv tg rate) (y : ℕ)
    (h : ∀ a z, y ≤ z → GoodO parameter data w b0 Fail Qtot Lmax tg initial model L (next a) z (E a z)) :
    ∀ n, HashBound computation n →
      GoodO parameter data w b0 Fail Qtot Lmax tg initial model L
        ((liftM computation : OracleComp CostSpec α) >>= next) (y + n)
        (payHash model rate computation E (y + n)) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro n _
      rw [liftM_pure, pure_bind, payHash_pure]
      exact h value (y + n) (Nat.le_add_right y n)
  | query_bind x rest ih =>
      intro n hn
      obtain ⟨hn1, hrest⟩ := (hashBound_query_bind x rest n).1 hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hlev : y + (n' + 1) - 1 = y + n' := by omega
      rw [payHash_query_bind, hlev, liftM_bind, bind_assoc]
      exact goodO_ordinary parameter data w b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair hQ L x _
        (y + n') (fun s => rate (y + n') s x) (fun s => hrate (y + n') s x) _
        (fun v => payInv_payHash tg model rate hinv (rest v) E hE (y + n'))
        fun v => ih v n' (by have := hrest v; rwa [Nat.add_sub_cancel] at this)

end GoodO

/-! ### Signing a message for the first time -/

section SignState

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  {parameter : PublicParameter} {data : PublicData} (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  {m : Message}

/-- The invariants hold in the state after a signing call on a message whose signature was not requested:
the level `y` is kept, whatever the interpreter budget. -/
theorem sign_paramsS_own (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (budget y : ℕ) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate)
    (hprep : Prepared initial s) (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) (hD : DInv R d)
    (L : QueryLog SigningSpec) (hm : MsgLive L m) (hC : CountInvOwn parameter data Qtot L s y)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) :
    Prepared initial out.2 ∧ PInv parameter data out.2 (newPairs parameter data m s out.2 ++ P) ∧
      MInv parameter data out.2 (addMsg Ms m) ∧
      DInv (R ++ out.1.2.1) (discAfter parameter data m s d out) ∧
      CountInvOwn parameter data Qtot (L ++ [⟨m, r⟩]) out.2 y ∧
      (∀ q ∈ P, pview parameter data out.2 q = pview parameter data s q) := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := sign_paramsS tg initial model Fail (Fintype.card Randomness + budget)
    hparse hfail budget s P Ms d R hprep hP hM hD (countInv_card parameter data s budget) out hout r hr
  exact ⟨h1, h2, h3, h4, countInvOwn_sign tg initial model m hC hm budget out hout r, h6⟩

end SignState

section SignPointMainO

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot : ℕ) (m : Message)

/-- The potential after a signing call, read at any level `k' ≤ y`, for every interpreter budget. -/
theorem sign_pointO (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (budget y : ℕ) (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) {k' : ℕ} (hk : k' ≤ y) :
    (if Realized tg initial out.2 ∨ signatureLimit < (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length then 0
      else coreO parameter data w b0 Fail out.2 (newPairs parameter data m s out.2 ++ P) (addMsg Ms m)
        (L ++ [⟨m, r⟩]) (discAfter parameter data m s d out)
        (signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length) k') ≤
      if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
      else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) y out := by
  obtain ⟨_, hP', _, _, _, hview⟩ := sign_paramsS tg initial model Fail (Fintype.card Randomness + budget)
    hparse hfail budget s P Ms d R hprep hP hM hD (countInv_card parameter data s budget) out hout r hr
  have hext := interp_extends tg initial model _ budget s out hout
  have hpost := source_post tg initial model parameter data m (fun ρ call => hparse (m, ρ) call) Fail hfail
    budget s hprep out hout r hr
  have hshape := sign_shape parameter data Fail m hpost out rfl hr
  by_cases hcase : Realized tg initial out.2 ∨ signatureLimit < (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length
  · rw [ite_eq_left hcase]; exact bot_le
  rw [ite_eq_right hcase]
  have hreal : ¬Realized tg initial s := fun h => hcase (Or.inl (realized_of_extends tg initial hext h))
  have hlen : L.length < signatureLimit := by
    have := hcase
    simp only [List.length_append, List.length_singleton, not_or, not_lt] at this
    omega
  rw [ite_eq_right (by push Not; exact ⟨hreal, hlen⟩)]
  have hn : signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length = signatureLimit - (L.length + 1) := by simp
  rw [hn]
  set n := signatureLimit - (L.length + 1) with hndef
  unfold coreO canonO
  rw [List.map_append, List.sum_append]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  ·
    rcases hshape with ⟨hnew, _⟩ | ⟨ρ, u, hnew, _, h0, hl, hs0, _, hfl, hsig⟩ | ⟨_, _, _, hnew, _⟩
    · unfold newPairs; rw [hnew]; simp
    · have hv : pview parameter data out.2 (m, ρ) = viewOf u := pview_of_pcache (q := (m, ρ)) h0
      have hlist : newPairs parameter data m s out.2 = [(m, ρ)] := by
        unfold newPairs; rw [hnew, Finset.toList_singleton]; rfl
      rw [hlist]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      refine le_trans ?_ (freshNewWeight_ge hr hs0 h0 hl (fun v => if v.1 ∈ Fail then 1 else 0))
      unfold candO
      rw [hv]
      split_ifs with hu hF hF'
      · exact le_rfl
      · exfalso
        rcases r with _ | sig
        · exact hF (hfl rfl)
        · exact not_unsigned_signed (m := m) (L := L) (sig := sig) (by rw [hsig sig rfl]; exact hu)
      · exact bot_le
      · exact le_rfl
    · unfold newPairs; rw [hnew]; simp
  ·
    refine List.sum_le_sum fun q hq => ?_
    unfold candO
    by_cases hU' : Unsigned (L ++ [⟨m, r⟩] : QueryLog SigningSpec) q
    · have hU := unsigned_of_append hU'
      rw [ite_eq_left hU', ite_eq_left hU, hview q hq]
      split_ifs with hF
      · exact le_rfl
      · unfold candValueO
        rw [hview q hq]
        refine post_term_leO tg initial model parameter data w Fail m hw (witness_props _) hparse hfail budget s Ms L d
          hprep out hout r hr (· = q) (fun sig hsig _ heq => ?_) n hk
        subst hsig
        exact not_unsigned_signed (m := m) (L := L) (by rw [heq]; exact hU')
    · rw [ite_eq_right hU']
      exact bot_le
  ·
    refine mul_le_mul' (by exact_mod_cast hk) (add_le_add ?_ le_rfl)
    unfold hValueO
    exact post_term_leO tg initial model parameter data w Fail m hw (excess_props b0) hparse hfail budget s Ms L d
      hprep out hout r hr (fun _ => False) (fun _ _ _ h => h) n hk

/-- The signing step in expectation at the level `y`, for every interpreter budget. -/
theorem sign_expectO (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (budget y : ℕ) (s : State) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (hm : MsgLive L m) (d : Multiset View) (hM : MInv parameter data s Ms)
    (hinv : PairInv parameter data m s) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        (if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
          else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) y out) ≤
      if Realized tg initial s ∨ signatureLimit < L.length then 0
      else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) y := by
  by_cases hcase : Realized tg initial s ∨ signatureLimit ≤ L.length
  · simp only [ite_eq_left hcase, mul_zero, tsum_zero]
    exact bot_le
  simp only [ite_eq_right hcase]
  have hcase' : ¬Realized tg initial s ∧ L.length < signatureLimit := by push Not at hcase; exact hcase
  have hlen := hcase'.2
  rw [ite_eq_right (by rintro (h | h); exact hcase'.1 h; omega)]
  set n := signatureLimit - (L.length + 1) with hn
  have hn1 : signatureLimit - L.length = n + 1 := by omega
  rw [hn1]
  have hparse' : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none :=
    fun ρ call => hparse (m, ρ) call
  have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none :=
    fun ρ call => hkind (m, ρ) call
  have hmass : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] ≤ 1 :=
    OracleComp.tsum_prEvent_le_one _
  have hFN : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out ≤ failMass Fail :=
    fresh_expectO tg initial model hparse' hkind' hinv _ budget
  have hT : ∀ q ∈ P, ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1 else
        creations Finset.univ landing (fun J => upperO parameter data w m s n d (witnessFn (pview parameter data s q))
          (restMsgs m L Ms) (· = q) out J) y []) else 0) ≤
      candO parameter data w Fail s Ms L d (n + 1) y q := by
    intro q _
    unfold candO
    split_ifs
    · rw [ENNReal.tsum_mul_right, mul_one]; exact hmass
    · unfold candValueO
      rw [termO_eq_cons hm hM]
      exact term_expectO tg initial model hparse' hkind' hinv (witness_props _) _ _ budget y
    · simp
  have hH : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      creations Finset.univ landing (fun J => upperO parameter data w m s n d (excess b0)
        (restMsgs m L Ms) (fun _ => False) out J) y [] ≤ hValueO parameter data w b0 s Ms L d (n + 1) y := by
    unfold hValueO
    rw [termO_eq_cons hm hM]
    exact term_expectO tg initial model hparse' hkind' hinv (excess_props b0) _ _ budget y
  unfold canonO coreO
  simp only [mul_add, tsum_add]
  rw [tsum_list_sum]
  calc _ ≤ failMass Fail + (P.map (candO parameter data w Fail s Ms L d (n + 1) y)).sum +
        (y * hValueO parameter data w b0 s Ms L d (n + 1) y + y * failMass Fail) +
          n * failMass Fail := by
        refine add_le_add (add_le_add (add_le_add hFN (List.sum_le_sum hT)) (add_le_add ?_ ?_)) ?_
        · simp only [mul_left_comm _ (y : ℝ≥0∞), ENNReal.tsum_mul_left]
          exact mul_le_mul_right hH _
        · rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' hmass
        · rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' hmass
    _ = _ := by push_cast; ring

/-- A signing call on a message whose signature was not requested keeps the level; the signer pays nothing. -/
theorem goodO_sign (Lmax : ℕ) (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp CostSpec HiddenBridge.Outcome) (y : ℕ)
    (E' : Option Signature → PayFn)
    (h : ∀ r, GoodO parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r) y (E' r)) :
    GoodO parameter data w b0 Fail Qtot Lmax tg initial model L (signCostSource parameter data m >>= next) y
      (paySign tg initial model parameter data m E') := by
  intro budget s P Ms d R hprep hP hM hD hC
  set sign := signCostSource parameter data m with hsign
  set ℓ := (livePairs L P).length with hℓ
  set cont : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 fun r => E' r (budget - traceCost o1.1.2.2.1) o1.2 with hcont
  set canonR : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
    else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) y o1 with hcanonR
  have hpoint : ∀ o1 ∈ support (interp tg initial model sign budget s),
      ∑' out, Pr{let x ← interpThen tg initial model next budget o1}[x = out] * finalValue parameter data tg initial R out ≤
        canonR o1 + lam Lmax ℓ y + b0 * cont o1 := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        exact bot_le
    | some r =>
        rw [interpThen_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        obtain ⟨hprep', hP', hM', hD', hC', _⟩ := sign_paramsS_own tg initial model Fail Qtot hparse (hfail m)
          budget y s P Ms d R hprep hP hM hD L hm hC o1 ho1 r hres
        have hIH := h r (budget - traceCost o1.1.2.2.1) o1.2 _ _ _ _ hprep' hP' hM' hD' hC'
        have hpot := sign_pointO tg initial model parameter data w b0 Fail m hparse (hfail m) hw
          budget y s P Ms L d R hprep hP hM hD o1 ho1 r hres (le_refl y)
        have hlam : lam Lmax (livePairs (L ++ [⟨m, r⟩]) (newPairs parameter data m s o1.2 ++ P)).length y ≤
            lam Lmax ℓ y := by
          refine lam_mono ?_ le_rfl
          unfold livePairs
          rw [List.filter_append]
          have hnew : (newPairs parameter data m s o1.2).filter
              (fun q => decide (MsgLive (L ++ [⟨m, r⟩]) q.1)) = [] := by
            refine List.filter_eq_nil_iff.2 fun q hq => ?_
            obtain ⟨hqm, _, _⟩ := (mem_newPairs parameter data m s).1 hq
            simp only [decide_eq_true_eq, msgLive_append, not_and, not_not]
            exact fun _ => hqm
          rw [hnew, List.nil_append]
          refine (List.Sublist.length_le ?_)
          refine List.monotone_filter_right _ fun q hq => ?_
          simp only [decide_eq_true_eq, msgLive_append] at hq ⊢
          exact hq.1
        have heq : ∀ o2 : Run HashInput Coordinate HiddenBridge.Outcome × State,
            finalValue parameter data tg initial R
              ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1, o1.1.2.2.2 ++ o2.1.2.2.2), o2.2) =
            finalValue parameter data tg initial (R ++ o1.1.2.1) o2 := by
          intro o2
          unfold finalValue
          simp only [List.append_assoc]
        simp only [heq]
        refine le_trans hIH (add_le_add ?_ ?_)
        · unfold potO
          exact add_le_add hpot hlam
        · simp only [hcont, hres, Option.elim, le_refl]
  -- the payments of the signing call are those of the rest of the run: the signer pays nothing
  have hflag : ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * cont o1 =
      paySign tg initial model parameter data m E' budget s := rfl
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * (canonR o1 + lam Lmax ℓ y + b0 * cont o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp tg initial model sign budget s)
        · exact mul_le_mul_right (hpoint o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * canonR o1 +
          (∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1]) * lam Lmax ℓ y +
          b0 * ∑' o1, Pr{let x ← interp tg initial model sign budget s}[x = o1] * cont o1 := by
        simp only [mul_add, tsum_add, mul_left_comm _ b0, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ _ := by
        unfold potO
        refine add_le_add (add_le_add ?_ (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)))
          (le_of_eq (congrArg (fun z => b0 * z) hflag))
        exact sign_expectO tg initial model parameter data w b0 Fail m hparse hkind budget y s P Ms L hm d hM
          (pairInv_of_pinv hP m)

end SignPointMainO

end leanSphincs.Security.ForsPotential
