module

public import Proof.ScanSigner.ScanReveals
public import Proof.CoverBound.IndexFactor
public import Proof.CoverPotential.Groups

@[expose] public section

/-! One signing call opens a given FORS leaf rarely: a fresh landed digest selects a given leaf of a given tree
or its sibling (whose opening reveals the value of the leaf) at a given index with probability `2 · 2^-r · 2^-a`
(`r = subtreeHeight`), and the cached landed pairs of the signed message add the probability that the scan signs
with one of them (`hitMass`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open leanSphincs.LoopWalk
open leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-- A kept view selects leaf `leaf` of tree `κ` at the index of `index`. -/
noncomputable def opensOne (index : Index) (κ : FTree) (leaf : FLeaf) (v : View) : ℝ≥0∞ :=
  if v.1 = localIdx index ∧ v.2 κ = leaf then 1 else 0

/-- A kept view selects leaf `leaf` of tree `κ` or its sibling at the index of `index`: a signature with this
view reveals a coordinate of `leaf` (its secret and its value, or its value alone). -/
noncomputable def opensAt (index : Index) (κ : FTree) (leaf : FLeaf) (v : View) : ℝ≥0∞ :=
  if v.1 = localIdx index ∧ (v.2 κ = leaf ∨ v.2 κ = sib leaf) then 1 else 0

/-- The reveal rate `2 · 2^-r · 2^-a`: a signature reveals a coordinate of a leaf when its digest selects the
leaf or its sibling. -/
noncomputable def revRate : ℝ≥0∞ := 2 * ((2 ^ subtreeHeight * 2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹

theorem opensAt_le_one (index : Index) (κ : FTree) (leaf : FLeaf) (v : View) : opensAt index κ leaf v ≤ 1 := by
  unfold opensAt
  split_ifs <;> simp [-SampleableType.prEvent_uniformSample]

theorem freshAvg_opensOne (index : Index) (κ : FTree) (leaf : FLeaf) :
    freshAvg Finset.univ (opensOne index κ leaf) ≤ ((2 ^ subtreeHeight * 2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsplit : ∀ v : View, opensOne index κ leaf v =
      (if v.1 = localIdx index then 1 else 0) *
        ∏ κ', (fun κ' (t : FLeaf) => if κ' = κ then (if t = leaf then (1 : ℝ≥0∞) else 0) else 1) κ' (v.2 κ') := by
    intro v
    rw [Finset.prod_eq_single κ (fun κ' _ hκ' => by simp only [ite_eq_right hκ']) (fun h => absurd (Finset.mem_univ κ) h)]
    simp only [ite_true, opensOne]
    split_ifs <;> simp_all
  have hleaf : freshAvg (Finset.univ : Finset FLeaf) (fun t => if t = leaf then (1 : ℝ≥0∞) else 0) =
      ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold freshAvg
    rw [Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq' Finset.univ leaf, ite_eq_left (Finset.mem_univ _), mul_one]
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, H0Avg.freshAvg_prod]
  simp only [hsplit]
  have hmul : ∀ (C : ℝ≥0∞) (G : (FTree → FLeaf) → ℝ≥0∞),
      freshAvg (Finset.univ : Finset (FTree → FLeaf)) (fun τ => C * G τ) =
        C * freshAvg (Finset.univ : Finset (FTree → FLeaf)) G := by
    intro C G
    unfold freshAvg
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hinner : ∀ l : Fin (2 ^ subtreeHeight), (freshAvg (Finset.univ : Finset (FTree → FLeaf)) fun τ =>
      (if (l, τ).1 = localIdx index then (1 : ℝ≥0∞) else 0) *
        ∏ κ', (fun κ' (t : FLeaf) => if κ' = κ then (if t = leaf then (1 : ℝ≥0∞) else 0) else 1) κ' ((l, τ).2 κ')) =
      (if l = localIdx index then 1 else 0) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    intro l
    refine (hmul (if l = localIdx index then 1 else 0) (fun τ => ∏ κ', (fun κ' (t : FLeaf) =>
      if κ' = κ then (if t = leaf then (1 : ℝ≥0∞) else 0) else 1) κ' (τ κ'))).trans ?_
    rw [H0Avg.freshAvg_pi_prod (fun κ' (t : FLeaf) => if κ' = κ then (if t = leaf then (1 : ℝ≥0∞) else 0) else 1)]
    congr 1
    rw [Finset.prod_eq_single κ (fun κ' _ hκ' => by simp only [ite_eq_right hκ']; exact H0Avg.freshAvg_const' 1)
      (fun h => absurd (Finset.mem_univ κ) h)]
    simp only [ite_true]
    exact hleaf
  simp only [hinner]
  unfold freshAvg
  rw [Finset.card_univ, Fintype.card_fin]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (localIdx index), ite_eq_left (Finset.mem_univ _), Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]

theorem freshAvg_opensAt (index : Index) (κ : FTree) (leaf : FLeaf) :
    freshAvg Finset.univ (opensAt index κ leaf) ≤ revRate := by
  have hle : ∀ v ∈ (Finset.univ : Finset View), opensAt index κ leaf v ≤
      opensOne index κ leaf v + opensOne index κ (sib leaf) v := by
    intro v _
    unfold opensAt opensOne
    split_ifs <;> simp_all [-SampleableType.prEvent_uniformSample]
  calc freshAvg Finset.univ (opensAt index κ leaf)
      ≤ freshAvg Finset.univ (fun v => opensOne index κ leaf v + opensOne index κ (sib leaf) v) :=
        freshAvg_mono _ hle
    _ = freshAvg Finset.univ (opensOne index κ leaf) + freshAvg Finset.univ (opensOne index κ (sib leaf)) :=
        freshAvg_add _ _ _
    _ ≤ revRate := by
        unfold revRate
        rw [two_mul]
        exact add_le_add (freshAvg_opensOne index κ leaf) (freshAvg_opensOne index κ (sib leaf))

section Reveal

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate) (parameter : PublicParameter) (data : PublicData)
  (m : Message)

/-- The probability that the scan from a uniform start signs with a cached landed pair of the message. -/
noncomputable def hitMass (s : State) (m : Message) : ℝ≥0∞ :=
  (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
    ∑ ρ, walk nextRand landing (stOf parameter data m s) (fun _ => 1) 0 0 digestAttemptLimit ρ

theorem walk_hit_split (st : Randomness → St) (x : ℝ≥0∞) (attempts : ℕ) (ρ : Randomness) :
    walk nextRand landing st (fun _ => 1) x 0 attempts ρ ≤
      x + walk nextRand landing st (fun _ => 1) 0 0 attempts ρ := by
  have h := walk_add (σ := nextRand) (p := landing) st (fun _ => 0) (fun _ => 1) x 0 0 0 attempts ρ
  simp only [zero_add, add_zero] at h
  rw [h]
  exact add_le_add (walk_le landing_le_one st (fun _ => bot_le) le_rfl bot_le attempts ρ) le_rfl

theorem cached_reads_reveals {α : Type} : ∀ {n : ℕ} (x : Fin n → HashInput) (w : Fin n → HashOutput)
    (state : State), (∀ i, model.Plain (x i)) → (∀ i, state.cache (x i) = some (w i)) →
    ∀ (rest : (Fin n → HashOutput) → OracleComp CostSpec α) (budget : ℕ)
      (out : Run HashInput Coordinate α × State),
      out ∈ support (interp tg initial model (Concrete.sequenceFin (fun i =>
        (liftM (CostSpec.query (.inl (.inr (.inl (x i))))) : OracleComp CostSpec HashOutput)) >>= rest)
        budget state) →
      out.1.2.1 = [] ∨ ∃ b o, o ∈ support (interp tg initial model (rest w) b state) ∧
        out.1.2.1 = o.1.2.1
  | 0, _, w, state, _, _, rest, budget, out, hout => by
      rw [Concrete.sequenceFin, pure_bind] at hout
      refine Or.inr ⟨budget, out, ?_, rfl⟩
      rwa [show w = Fin.elim0 from funext fun i => i.elim0]
  | n + 1, x, w, state, hp, hc, rest, budget, out, hout => by
      have hstep : (Concrete.sequenceFin (fun i =>
          (liftM (CostSpec.query (.inl (.inr (.inl (x i))))) : OracleComp CostSpec HashOutput)) >>= rest) =
          liftM (CostSpec.query (.inl (.inr (.inl (x 0))))) >>= fun head =>
            (Concrete.sequenceFin fun i : Fin n =>
              (liftM (CostSpec.query (.inl (.inr (.inl (x i.succ))))) : OracleComp CostSpec HashOutput)) >>=
              fun values => rest (Fin.cons head values) := by
        rw [Concrete.sequenceFin]
        simp only [bind_assoc, pure_bind]
        rfl
      rw [hstep, interp_ordinary] at hout
      split_ifs at hout with hbudget
      · rw [ordinaryStep_plain _ _ _ _ (hp 0)] at hout
        rw [readOutside_cached _ state (w 0) (hc 0), pure_bind, support_map] at hout
        obtain ⟨o1, ho1, rfl⟩ := hout
        rcases cached_reads_reveals (Fin.tail x) (Fin.tail w) state (fun i => hp i.succ)
          (fun i => hc i.succ) (fun values => rest (Fin.cons (w 0) values)) (budget - 1) o1 ho1 with
          h | ⟨b, o, ho, heq⟩
        · exact Or.inl h
        · rw [Fin.cons_self_tail] at ho
          exact Or.inr ⟨b, o, ho, heq⟩
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact Or.inl rfl

theorem finish_reveals_ok (ρ : Randomness) (b : ℕ) (s' : State) (u : DigestCall → HashOutput)
    (hparse : ∀ call, model.Plain (pblk parameter data (m, ρ) call))
    (hc : ∀ call, s'.cache (pblk parameter data (m, ρ) call) = some (u call))
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s')) :
    ∀ c ∈ out.1.2.1, ForsOk (truncateMessageDigest u) c := by
  rw [finishCostSource_eq] at hout
  rcases cached_reads_reveals tg initial model (pblk parameter data (m, ρ)) u s' hparse hc _ b out hout with
    h | ⟨b', o, ho, heq⟩
  · intro c hcmem
    rw [h] at hcmem
    cases hcmem
  · intro c hcmem
    rw [heq] at hcmem
    exact interp_reveals tg initial model _ (revealsIn_finishRest parameter data m ρ _) b' s' o ho c hcmem

theorem reveal_scan_all (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {s : State} (hpi : PairInv parameter data m s) (attempts : ℕ) (hA : attempts ≤ 2 ^ digestBits) (budget : ℕ)
    (start : Randomness) (index : Index) (κ : FTree) (leaf : FLeaf) :
    ∑' o1, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data m attempts start) budget s}[x = o1] *
        (if ∃ q, Coordinate.fors index κ leaf q ∈ o1.1.2.1 then 1 else 0) ≤
      walk nextRand landing (stOf parameter data m s) (fun _ => 1) revRate 0 attempts start := by
  have hparse' : ∀ ρ call, model.Plain (pblk parameter data (m, ρ) call) := fun ρ => hparse (m, ρ)
  have hkind' : ∀ ρ call, tg.kind (pblk parameter data (m, ρ) call) = .none := fun ρ => hkind (m, ρ)
  set g : View → ℝ≥0∞ := opensAt index κ leaf with hgdef
  set gp : Randomness → View → ℝ≥0∞ := fun _ v => g v with hgp
  set V : List Coordinate → ℝ≥0∞ := fun L =>
    if ∃ q, Coordinate.fors index κ leaf q ∈ L then 1 else 0 with hV
  have hV0 : V [] = 0 := by
    simp only [hV]
    rw [ite_eq_right]
    rintro ⟨q, h⟩
    cases h
  have hVfin : ∀ (ρ : Randomness) (s' : State) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data m s s' ρ →
      (∀ call, s'.cache (pblk parameter data (m, ρ) call) = some (u call)) →
      Landed (blockIndex (u firstCall)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data m ρ) b s'),
        V out.1.2.1 ≤ pairWeight parameter data m s g gp ρ u := by
    intro ρ s' u b _ hc hl out hout
    simp only [hV]
    split_ifs with hrev
    swap
    · exact bot_le
    obtain ⟨q, hmem⟩ := hrev
    obtain ⟨hi, hleaf⟩ := finish_reveals_ok tg initial model parameter data m ρ b s' u (hparse' ρ) hc out
      hout _ hmem index κ leaf q rfl
    have hhit : opensAt index κ leaf (viewOf u) = 1 := by
      unfold opensAt viewOf
      rw [ite_eq_left]
      refine ⟨by rw [localDigestView_fst, hi], ?_⟩
      rw [localDigestView_snd]
      rcases hleaf with hleaf | ⟨-, hleaf⟩
      · exact Or.inl hleaf.symm
      · exact Or.inr (by rw [hleaf, sib_sib])
    unfold pairWeight
    split_ifs
    · rw [hgdef, hhit]
    · simp only [hgp, hgdef, hhit, le_refl]
  have hbound := loop_boundV tg initial model parameter data m hparse' hkind' s g gp V hV0 hVfin attempts hA
    budget s start (fun _ => Or.inl rfl) hpi (fun _ _ _ => rfl)
  have hpool : ∀ ρ, poolValue parameter data m s gp ρ ≤ 1 := by
    intro ρ
    unfold poolValue
    cases pcache parameter data m s ρ with
    | none => exact bot_le
    | some u =>
        simp only [Option.elim]
        split_ifs
        · exact opensAt_le_one index κ leaf _
        · exact bot_le
  exact le_trans hbound (walk_mono _ hpool (freshAvg_opensAt index κ leaf) le_rfl attempts start)

/-- A signing call, completed or not, reveals a given FORS leaf with probability at most `revRate + hitMass`. -/
theorem reveal_le_all (hparse : ∀ p call, model.Plain (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {s : State} (hpi : PairInv parameter data m s) (budget : ℕ)
    (index : Index) (κ : FTree) (leaf : FLeaf) :
    ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = o1] *
        (if ∃ q, Coordinate.fors index κ leaf q ∈ o1.1.2.1 then 1 else 0) ≤
      revRate + hitMass parameter data s m := by
  set cinv := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hc
  have hcard : cinv * (Fintype.card Randomness : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  unfold signCostSource
  rw [interp_liftProb_bind, OracleComp.tsum_prEvent_bind_mul]
  have hpr : ∀ ρ, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = ρ] = cinv := by
    intro ρ
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp only [hpr]
  rw [ENNReal.tsum_mul_left, tsum_fintype]
  calc _ ≤ cinv * ∑ start : Randomness, (revRate +
          walk nextRand landing (stOf parameter data m s) (fun _ => 1) 0 0 digestAttemptLimit start) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun start _ =>
          le_trans (reveal_scan_all tg initial model parameter data m hparse hkind hpi digestAttemptLimit
            digestAttemptLimit_le budget start index κ leaf)
            (walk_hit_split _ _ _ _))
    _ = revRate + hitMass parameter data s m := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, ← mul_assoc, hcard,
          one_mul]
        rfl

end Reveal

end leanSphincs.Security.ForsPotential
