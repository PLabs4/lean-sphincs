module

public import Proof.ShortSearches.Calculus
public import Proof.Correctness.Signer

@[expose] public section

/-!
# The signer's searches stay short, or leave a full short cell

The signer runs a randomizer search and one counter search for each layer, each to a limit of `2^32`
attempts (`Proof/Rpm/Cost.lean` charges them in full). A short cell is a block of `2 ^ ℓ` randomizers
of a message under a key, or the first `Te` counters of an encoding (the cells of
`Proof/Correctness/Signer.lean` with other sizes); it is full when every one of its inputs is cached
with an answer that the search rejects. A randomizer search that makes more than `2 ^ (ℓ + 1)`
queries leaves a full block, and a counter search that makes more than `Te` leaves its cell full. So
a signature makes at most `shortSignCost ℓ Te` hash queries, or leaves a full short cell
(`capped_sign`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.ShortSearches

open Model Transfer Rpm Rpm.Cost Signing Correctness

variable [Params]

/-! ### Short cells -/

/-- The points of a short cell: the block `hi` of `2 ^ ℓ` randomizers of a message under a key, or
the counters of an encoding. -/
def shortPoint (ℓ : ℕ) : Cell → ℕ → HashInput
  | .digest P root m hi, j =>
      messageDigestInput P root m (BitVec.ofNat digestBits (hi * 2 ^ ℓ + j))
  | .encoding P lay tree leaf msg, j => Completeness.encodeInput P lay tree leaf msg j

/-- The number of points of a short cell: `2 ^ ℓ` randomizers, or the first `Te` counters. -/
def shortSize (ℓ Te : ℕ) : Cell → ℕ
  | .digest _ _ _ hi => if hi < 2 ^ (digestBits - ℓ) then 2 ^ ℓ else 0
  | .encoding _ _ _ _ msg => if msg.length = hashBytes then Te else 0

variable {ℓ Te : ℕ}

theorem shortSize_digest (P : PublicParameter) (root : Digest) (m : Message) {hi : ℕ}
    (h : hi < 2 ^ (digestBits - ℓ)) : shortSize ℓ Te (.digest P root m hi) = 2 ^ ℓ :=
  ite_eq_left h

theorem shortSize_encoding (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {msg : HashInput} (h : msg.length = hashBytes) :
    shortSize ℓ Te (.encoding P lay tree leaf msg) = Te :=
  ite_eq_left h

theorem digest_lt_of_lt_shortSize {P : PublicParameter} {root : Digest} {m : Message} {hi j : ℕ}
    (hj : j < shortSize ℓ Te (.digest P root m hi)) : hi < 2 ^ (digestBits - ℓ) ∧ j < 2 ^ ℓ := by
  have hj' : j < if hi < 2 ^ (digestBits - ℓ) then 2 ^ ℓ else 0 := hj
  split_ifs at hj' with h
  · exact ⟨h, hj'⟩
  · exact absurd hj' (Nat.not_lt_zero _)

theorem encoding_lt_of_lt_shortSize {P : PublicParameter} {lay : Layer} {tree : TreeIndex}
    {leaf : LeafIndex} {msg : HashInput} {j : ℕ}
    (hj : j < shortSize ℓ Te (.encoding P lay tree leaf msg)) : msg.length = hashBytes ∧ j < Te := by
  have hj' : j < if msg.length = hashBytes then Te else 0 := hj
  split_ifs at hj' with h
  · exact ⟨h, hj'⟩
  · exact absurd hj' (Nat.not_lt_zero _)

/-- The point of a block is below `2 ^ w`. -/
theorem block_point_lt {w hi j : ℕ} (hℓ : ℓ ≤ w) (hhi : hi < 2 ^ (w - ℓ)) (hj : j < 2 ^ ℓ) :
    hi * 2 ^ ℓ + j < 2 ^ w := by
  have hpow : (2 : ℕ) ^ w = 2 ^ (w - ℓ) * 2 ^ ℓ := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : (hi + 1) * 2 ^ ℓ ≤ 2 ^ (w - ℓ) * 2 ^ ℓ := Nat.mul_le_mul_right _ hhi
  rw [hpow]
  have h2 : (hi + 1) * 2 ^ ℓ = hi * 2 ^ ℓ + 2 ^ ℓ := by ring
  rw [h2] at h1
  exact lt_of_lt_of_le (Nat.add_lt_add_left hj _) h1

/-- A number is in one block at one place. -/
theorem block_inj {p hi hi' j j' : ℕ} (hj : j < p) (hj' : j' < p)
    (h : hi * p + j = hi' * p + j') : hi = hi' ∧ j = j' := by
  have hp : 0 < p := Nat.zero_lt_of_lt hj
  have h1 : (hi * p + j) / p = hi := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (hi' * p + j') / p = hi' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj', Nat.zero_add]
  have hhi : hi = hi' := by rw [← h1, ← h2, h]
  subst hhi
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- The points of the short cells are distinct. -/
theorem shortPoint_inj (hℓ : ℓ ≤ digestBits) (hTe : Te ≤ 2 ^ 32) (k k' : Cell) (j j' : ℕ)
    (hj : j < shortSize ℓ Te k) (hj' : j' < shortSize ℓ Te k')
    (h : shortPoint ℓ k j = shortPoint ℓ k' j') : k = k' ∧ j = j' := by
  have hb := hashBytes_eq
  rcases k with ⟨P, root, m, hi⟩ | ⟨P, lay, tree, leaf, msg⟩ <;>
    rcases k' with ⟨P', root', m', hi'⟩ | ⟨P', lay', tree', leaf', msg'⟩
  · obtain ⟨hhi, hj2⟩ := digest_lt_of_lt_shortSize hj
    obtain ⟨hhi', hj2'⟩ := digest_lt_of_lt_shortSize hj'
    obtain ⟨rfl, rfl, rfl, hR⟩ := Security.messageDigestInput_injective h
    have hnat := ofNat_inj_of_lt (block_point_lt hℓ hhi hj2) (block_point_lt hℓ hhi' hj2') hR
    obtain ⟨rfl, rfl⟩ := block_inj hj2 hj2' hnat
    exact ⟨rfl, rfl⟩
  · obtain ⟨hmsg', -⟩ := encoding_lt_of_lt_shortSize hj'
    have h1 := Security.messageDigestInput_length' P root m
      (BitVec.ofNat digestBits (hi * 2 ^ ℓ + j))
    have h2 := length_of_mem_encodingClass (encodeInput_mem P' lay' tree' leaf' msg' hmsg' j')
    have h3 : (messageDigestInput P root m (BitVec.ofNat digestBits (hi * 2 ^ ℓ + j))).length =
        (Completeness.encodeInput P' lay' tree' leaf' msg' j').length := congrArg List.length h
    omega
  · obtain ⟨hmsg, -⟩ := encoding_lt_of_lt_shortSize hj
    have h1 := Security.messageDigestInput_length' P' root' m'
      (BitVec.ofNat digestBits (hi' * 2 ^ ℓ + j'))
    have h2 := length_of_mem_encodingClass (encodeInput_mem P lay tree leaf msg hmsg j)
    have h3 : (Completeness.encodeInput P lay tree leaf msg j).length =
        (messageDigestInput P' root' m' (BitVec.ofNat digestBits (hi' * 2 ^ ℓ + j'))).length :=
      congrArg List.length h
    omega
  · obtain ⟨hmsg, hj2⟩ := encoding_lt_of_lt_shortSize hj
    obtain ⟨hmsg', hj2'⟩ := encoding_lt_of_lt_shortSize hj'
    have h' : tweakableHashInput P (.encoding lay tree leaf)
        (msg ++ bytesBE 4 (BitVec.ofNat counterBits j)) =
        tweakableHashInput P' (.encoding lay' tree' leaf')
          (msg' ++ bytesBE 4 (BitVec.ofNat counterBits j')) := h
    obtain ⟨hf, rfl, hpay⟩ := Security.tweakableInput_injective h'
    obtain ⟨rfl, hcc⟩ := List.append_inj hpay (by rw [hmsg, hmsg'])
    have hjj := Completeness.counter_bytes_inj (lt_of_lt_of_le hj2 hTe) (lt_of_lt_of_le hj2' hTe) hcc
    obtain ⟨rfl, rfl, hleaf, -, -⟩ := Security.treeFields_inj hf
    obtain rfl := leaf_ofNat_injective hleaf
    exact ⟨rfl, hjj⟩

/-- A short cell of the cache is full. -/
def HasShortCell (ℓ Te : ℕ) (c : Cache) : Prop :=
  ∃ k, Full (R₂ := ShakeOutput) (shortPoint ℓ) (shortSize ℓ Te) cellGain c k

/-- A cache that holds more keeps its full short cell. -/
theorem HasShortCell.mono (c c' : Cache) (hle : c ≤ c') (h : HasShortCell ℓ Te c) :
    HasShortCell ℓ Te c' := by
  obtain ⟨k, hpos, hall⟩ := h
  refine ⟨k, hpos, fun j hj ↦ ?_⟩
  obtain ⟨hne, hg⟩ := hall j hj
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
  rw [hu] at hg
  rw [hle hu]
  exact ⟨Option.some_ne_none u, hg⟩

/-! ### Computations of the scheme -/

/-- With the two random oracles, `oa` makes at most `B` hash queries or leaves a full short cell. -/
def Capped (ℓ Te : ℕ) {α : Type} (oa : OracleComp TwoHash α) (B : ℕ) : Prop :=
  CountOrBad (HasShortCell ℓ Te) B (simulateQ (hashW shakePrefix) oa)

theorem Capped.of_cost {α : Type} {oa : OracleComp TwoHash α} {B : ℕ} (h : CostAtMost oa B) :
    Capped ℓ Te oa B :=
  CountOrBad.of_twoHash (Bad := HasShortCell ℓ Te) shakePrefix ShakeRead.bytes h

theorem Capped.pure {α : Type} (a : α) (B : ℕ) :
    Capped ℓ Te (pure a : OracleComp TwoHash α) B := by
  unfold Capped
  rw [simulateQ_pure]
  exact CountOrBad.pure a B

theorem Capped.mono {α : Type} {oa : OracleComp TwoHash α} {B B' : ℕ} (h : Capped ℓ Te oa B)
    (hB : B ≤ B') : Capped ℓ Te oa B' :=
  CountOrBad.mono h hB

theorem Capped.bind {α β : Type} {oa : OracleComp TwoHash α} {f : α → OracleComp TwoHash β}
    {B₁ B₂ B : ℕ} (h₁ : Capped ℓ Te oa B₁) (h₂ : ∀ a, Capped ℓ Te (f a) B₂) (hB : B₁ + B₂ ≤ B) :
    Capped ℓ Te (oa >>= f) B := by
  unfold Capped
  rw [simulateQ_bind]
  exact (CountOrBad.bind HasShortCell.mono h₁ h₂).mono hB

/-! ### A search -/

/-- The cache holds an answer at `x` that the search rejects. -/
def Rejected {β : Type} (decode : HashOutput → Option β) (c : Cache) (x : HashInput) : Prop :=
  ∃ u, c (Sum.inl x) = some u ∧ decode u = none

/-- A search after `r` rejected answers in a row, from `t₀` on: when `T` rejected answers in a row
mark the cache, it makes at most `T - r` more queries and those of `success`, or the cache is
marked. -/
theorem search_count_or_bad {β γ : Type} (Bad : Cache → Prop)
    (hBad : ∀ c c' : Cache, c ≤ c' → Bad c → Bad c') (inputs : ℕ → HashInput)
    (decode : HashOutput → Option β) (success : ℕ → β → OracleComp TwoHash γ) (T Bs t₀ : ℕ)
    (hfull : ∀ c : Cache, (∀ i < T, Rejected decode c (inputs (t₀ + i))) → Bad c)
    (hsucc : ∀ t v, CountOrBad Bad Bs (simulateQ (hashW shakePrefix) (success t v))) :
    ∀ (n r : ℕ) (c : Cache), r ≤ T → (∀ i < r, Rejected decode c (inputs (t₀ + i))) →
      ∀ o ∈ support (crun (simulateQ (hashW shakePrefix)
        (search inputs decode success n (t₀ + r))) c), o.1.2 ≤ (T - r) + Bs ∨ Bad o.2 := by
  intro n
  induction n with
  | zero =>
    intro r c _ _ o ho
    have h0 : search inputs decode success 0 (t₀ + r) = pure none := rfl
    rw [h0, simulateQ_pure, crun_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact Or.inl (Nat.zero_le _)
  | succ n ih =>
    intro r c hr hrej o ho
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · exact Or.inr (hBad _ _ (crun_le _ _ ho) (hfull c hrej))
    · have hsucc' : search inputs decode success (n + 1) (t₀ + r) =
          liftM (TwoHash.query (.inl (inputs (t₀ + r)))) >>= fun u ↦
            match decode u with
            | some v => some <$> success (t₀ + r) v
            | none => search inputs decode success n (t₀ + r + 1) := rfl
      rw [hsucc', simulateQ_bind, simulateQ_spec_query] at ho
      have hq : (hashW shakePrefix (Sum.inl (inputs (t₀ + r))) :
          OracleComp (World HashOutput ShakeOutput) HashOutput) =
          liftM ((World HashOutput ShakeOutput).query (Sum.inr (Sum.inl (inputs (t₀ + r))))) := rfl
      rw [hq, crun_query_bind, mem_support_bind_iff] at ho
      obtain ⟨w, hw, ho⟩ := ho
      rw [romImpl_inr_run] at hw
      obtain ⟨hle, hcached⟩ := le_of_mem_support_roStep _ c hw
      rw [support_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      have hone : hashWeight (hs := RoSpec HashOutput ShakeOutput)
          (.inr (.inl (inputs (t₀ + r)))) = 1 := by simp [hashWeight, IsHash]
      show hashWeight (hs := RoSpec HashOutput ShakeOutput) (.inr (.inl (inputs (t₀ + r)))) +
        o'.1.2 ≤ (T - r) + Bs ∨ Bad o'.2
      rw [hone]
      cases hd : decode w.1 with
      | some v =>
        simp only [hd] at ho'
        rw [simulateQ_map] at ho'
        rcases CountOrBad.map _ (hsucc (t₀ + r) v) w.2 o' ho' with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
      | none =>
        simp only [hd] at ho'
        have hrej' : ∀ i < r + 1, Rejected decode w.2 (inputs (t₀ + i)) := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · obtain ⟨u, hu, hdu⟩ := hrej i hi'
            exact ⟨u, hle hu, hdu⟩
          · exact ⟨w.1, hcached, hd⟩
        rcases ih (r + 1) w.2 hlt hrej' o' ho' with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h

/-- A search from `t₀`: at most `T` queries and those of `success`, or the cache is marked. -/
theorem countOrBad_search {β γ : Type} (Bad : Cache → Prop)
    (hBad : ∀ c c' : Cache, c ≤ c' → Bad c → Bad c') (inputs : ℕ → HashInput)
    (decode : HashOutput → Option β) (success : ℕ → β → OracleComp TwoHash γ) (T Bs t₀ n : ℕ)
    (hfull : ∀ c : Cache, (∀ i < T, Rejected decode c (inputs (t₀ + i))) → Bad c)
    (hsucc : ∀ t v, CountOrBad Bad Bs (simulateQ (hashW shakePrefix) (success t v))) :
    CountOrBad Bad (T + Bs)
      (simulateQ (hashW shakePrefix) (search inputs decode success n t₀)) := by
  intro c o ho
  have h := search_count_or_bad Bad hBad inputs decode success T Bs t₀ hfull hsucc n 0 c
    (Nat.zero_le _) (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) o ho
  rwa [Nat.sub_zero] at h

/-! ### The signer -/

/-- The block of `2 ^ ℓ` randomizers after that of `R` lies in the `2 ^ (ℓ + 1)` randomizers from
`R` on. -/
theorem exists_offset_block {w : ℕ} (hℓ : ℓ ≤ w) (R : BitVec w) (j : ℕ) (hj : j < 2 ^ ℓ) :
    ∃ t < 2 ^ (ℓ + 1), R + BitVec.ofNat w t =
      BitVec.ofNat w (((R.toNat / 2 ^ ℓ + 1) % 2 ^ (w - ℓ)) * 2 ^ ℓ + j) := by
  have hw : (2 : ℕ) ^ w = 2 ^ (w - ℓ) * 2 ^ ℓ := by
    rw [← pow_add]
    congr 1
    omega
  have hp0 : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  have hmod := Nat.mod_lt R.toNat hp0
  refine ⟨2 ^ ℓ - R.toNat % 2 ^ ℓ + j, ?_, ?_⟩
  · have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    have h1 : R.toNat + (2 ^ ℓ - R.toNat % 2 ^ ℓ + j) = (R.toNat / 2 ^ ℓ + 1) * 2 ^ ℓ + j := by
      have hdm := Nat.div_add_mod R.toNat (2 ^ ℓ)
      have h3 : (R.toNat / 2 ^ ℓ + 1) * 2 ^ ℓ = 2 ^ ℓ * (R.toNat / 2 ^ ℓ) + 2 ^ ℓ := by ring
      omega
    have h2 : (R.toNat / 2 ^ ℓ + 1) * 2 ^ ℓ + j =
        ((R.toNat / 2 ^ ℓ + 1) % 2 ^ (w - ℓ)) * 2 ^ ℓ + j +
          2 ^ (w - ℓ) * 2 ^ ℓ * ((R.toNat / 2 ^ ℓ + 1) / 2 ^ (w - ℓ)) := by
      have hdm := Nat.div_add_mod (R.toNat / 2 ^ ℓ + 1) (2 ^ (w - ℓ))
      calc (R.toNat / 2 ^ ℓ + 1) * 2 ^ ℓ + j
          = (2 ^ (w - ℓ) * ((R.toNat / 2 ^ ℓ + 1) / 2 ^ (w - ℓ)) +
              (R.toNat / 2 ^ ℓ + 1) % 2 ^ (w - ℓ)) * 2 ^ ℓ + j := by rw [hdm]
        _ = _ := by ring
    rw [h1, h2, hw, Nat.add_mul_mod_self_left]

/-- The randomizer search: at most `2 ^ (ℓ + 1)` queries, or a full block of randomizers. -/
theorem capped_signDigestLoop (hℓ : ℓ ≤ digestBits) (sk : Seeded.SecretKey) (m : Message)
    (base : Randomness) :
    Capped ℓ Te (Seeded.signDigestLoop sk m digestAttemptLimit base :
      OracleComp TwoHash (Option (Randomness × Index))) (2 ^ (ℓ + 1)) := by
  classical
  unfold Capped
  rw [signDigestLoop_eq_search]
  refine countOrBad_search (HasShortCell ℓ Te) HasShortCell.mono (digestInputs sk m base) landDecode
    (fun t index ↦ pure (base + BitVec.ofNat digestBits t, index)) (2 ^ (ℓ + 1)) 0 0
    digestAttemptLimit (fun c hall ↦ ?_) fun t v ↦ ?_
  · have hpos : (0 : ℕ) < 2 ^ (digestBits - ℓ) := Nat.two_pow_pos _
    have hhi : (base.toNat / 2 ^ ℓ + 1) % 2 ^ (digestBits - ℓ) < 2 ^ (digestBits - ℓ) :=
      Nat.mod_lt _ hpos
    refine ⟨.digest sk.parameter sk.root m ((base.toNat / 2 ^ ℓ + 1) % 2 ^ (digestBits - ℓ)),
      by rw [shortSize_digest _ _ _ hhi]; exact Nat.two_pow_pos ℓ, fun j hj ↦ ?_⟩
    obtain ⟨-, hj2⟩ := digest_lt_of_lt_shortSize hj
    obtain ⟨t, ht, hEq⟩ := exists_offset_block hℓ base j hj2
    obtain ⟨u, hu, hdec⟩ := hall t ht
    have hpt : shortPoint ℓ (.digest sk.parameter sk.root m
        ((base.toNat / 2 ^ ℓ + 1) % 2 ^ (digestBits - ℓ))) j = digestInputs sk m base (0 + t) := by
      simp only [shortPoint, digestInputs, zero_add, hEq]
    rw [hpt, hu, cellGain_digest_of_none _ _ _ _ hdec]
    exact ⟨Option.some_ne_none u, le_rfl⟩
  · rw [simulateQ_pure]
    exact CountOrBad.pure _ 0

/-- The counter search of an encoding: at most `Te` queries and the chains, or the first `Te`
counters all rejected. -/
theorem capped_otsSignFrom (hTe : 0 < Te) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (msg : HashInput) (hmsg : msg.length = hashBytes) :
    Capped ℓ Te (Seeded.otsSignFrom P lay tree leaf seed msg encodingAttemptLimit 0 :
      OracleComp TwoHash (Option (Counter × (ChainIndex → Digest)))) (Te + otsKeyCost) := by
  classical
  unfold Capped
  rw [otsSignFrom_eq_search]
  refine countOrBad_search (HasShortCell ℓ Te) HasShortCell.mono
    (Completeness.encodeInput P lay tree leaf msg) (fun u ↦ TargetSum.decodeOutput u)
    (otsOpen P lay tree leaf seed) Te otsKeyCost 0 encodingAttemptLimit
    (fun c hall ↦ ?_) fun t v ↦ Capped.of_cost (costAtMost_otsOpen P lay tree leaf seed t v)
  have hsize : shortSize ℓ Te (.encoding P lay tree leaf msg) = Te :=
    shortSize_encoding _ _ _ _ hmsg
  refine ⟨.encoding P lay tree leaf msg, by rw [hsize]; exact hTe, fun j hj ↦ ?_⟩
  rw [hsize] at hj
  obtain ⟨u, hu, hdec⟩ := hall j hj
  have hpt : shortPoint ℓ (.encoding P lay tree leaf msg) j =
      Completeness.encodeInput P lay tree leaf msg (0 + j) := by
    simp only [shortPoint, zero_add]
  rw [hpt, hu, cellGain_encoding_of_none _ _ _ _ _ hdec]
  exact ⟨Option.some_ne_none u, le_rfl⟩

/-- One layer: its message, its counter search, its path. -/
theorem capped_signLayer (hTe : 0 < Te) (sk : Seeded.SecretKey) (index : Index) (lay : Layer) :
    Capped ℓ Te (Seeded.signLayer sk index lay : OracleComp TwoHash (Option (LayerSignature lay)))
      (keyMessageCost lay + (Te + otsKeyCost) + layerPathCost lay) := by
  unfold Seeded.signLayer Seeded.layerMessage Seeded.otsSign
  dsimp only
  generalize Concrete.treeIndexAt index lay = tree
  generalize Concrete.leafIndexAt index lay = leaf
  rw [keyMessage_bind_fixLength]
  refine (Capped.of_cost (costAtMost_keyMessage _ _ _ _ _)).bind
    (B₂ := (Te + otsKeyCost) + layerPathCost lay) (fun message ↦ ?_) (by omega)
  refine (capped_otsSignFrom hTe _ lay tree leaf _ _ (fixLength_length message)).bind
    (fun result ↦ ?_) le_rfl
  rcases result with _ | ⟨counter, values⟩
  · exact Capped.pure _ _
  · exact (Capped.of_cost (CostAtMost.layerPath _ _ _ _)).bind (fun _ ↦ Capped.pure _ 0) le_rfl

theorem capped_sequenceDep : ∀ {n : ℕ} {α : Fin n → Type}
    (comp : (i : Fin n) → OracleComp TwoHash (Option (α i))) (b : Fin n → ℕ),
    (∀ i, Capped ℓ Te (comp i) (b i)) → Capped ℓ Te (Concrete.sequenceDep comp) (∑ i, b i)
  | 0, _, _, _, _ => by
      unfold Concrete.sequenceDep
      exact Capped.pure _ _
  | n + 1, α, comp, b, h => by
      unfold Concrete.sequenceDep
      rw [Fin.sum_univ_succ]
      refine (h 0).bind (fun head ↦ ?_) le_rfl
      rcases head with _ | head
      · exact Capped.pure _ _
      · refine (capped_sequenceDep (α := fun i ↦ α i.succ) (fun i ↦ comp i.succ)
          (fun i ↦ b i.succ) fun i ↦ h i.succ).bind (fun tail ↦ ?_) (Nat.add_zero _).le
        rcases tail with _ | tail <;> exact Capped.pure _ _

/-- The hash queries of a signature whose searches stay short: the signer's cost outside its
searches, `2 ^ (ℓ + 1)` randomizers and `Te` counters for each layer. -/
def shortSignCost (ℓ Te : ℕ) : ℕ :=
  randomizerCost + 2 ^ (ℓ + 1) + digestCalls * digestCallCost + forsTrees * treeOpenCost +
    ∑ lay : Layer, (keyMessageCost lay + (Te + otsKeyCost) + layerPathCost lay)

/-- A signature makes at most `shortSignCost ℓ Te` hash queries, or leaves a full short cell. -/
theorem capped_sign (hℓ : ℓ ≤ digestBits) (hTe : 0 < Te) (sk : Seeded.SecretKey)
    (message : Message) :
    Capped ℓ Te (Seeded.sign sk message : OracleComp TwoHash (Option Signature))
      (shortSignCost ℓ Te) := by
  have hbase : CostAtMost (leanSphincs.deriveRandomizer sk.prf sk.parameter message :
      OracleComp TwoHash Randomness) randomizerCost := by
    unfold leanSphincs.deriveRandomizer
    refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
    rw [Security.randomizerHashInput_length]
    simp [randomizerCost]
  unfold Seeded.sign Concrete.sequenceLayers
  refine (Capped.of_cost hbase).bind (B₂ := 2 ^ (ℓ + 1) + (digestCalls * digestCallCost +
      (forsTrees * treeOpenCost +
        ∑ lay : Layer, (keyMessageCost lay + (Te + otsKeyCost) + layerPathCost lay))))
    (fun base ↦ (capped_signDigestLoop hℓ sk message base).bind (fun found ↦ ?_) le_rfl)
    (by simp only [shortSignCost]; omega)
  rcases found with _ | ⟨randomness, idx⟩
  · exact Capped.pure _ _
  · refine (Capped.of_cost (CostAtMost.messageDigest _ _ _ _)).bind
      (B₂ := forsTrees * treeOpenCost +
        ∑ lay : Layer, (keyMessageCost lay + (Te + otsKeyCost) + layerPathCost lay))
      (fun digest ↦ (Capped.of_cost (CostAtMost.forsOpen _ _ _ _)).bind
        (B₂ := ∑ lay : Layer, (keyMessageCost lay + (Te + otsKeyCost) + layerPathCost lay))
        (fun _ ↦ (capped_sequenceDep _
          (fun lay : Layer ↦ keyMessageCost lay + (Te + otsKeyCost) + layerPathCost lay)
          fun lay ↦ capped_signLayer hTe sk _ lay).bind (B₂ := 0) (fun layers ↦ ?_)
          (Nat.add_zero _).le) le_rfl) le_rfl
    rcases layers with _ | layers <;> exact Capped.pure _ _

end leanSphincs.ShortSearches

end
