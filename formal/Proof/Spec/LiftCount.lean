module

public import Proof.Spec.Counted
public import Proof.Signing.Costed

@[expose] public section

/-! The scheme of `Scheme/Spec.lean` under a fixed permutation, with its permutation calls counted:
each algorithm returns the value and the count of the twin at the counted sponges. -/

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Model Signing

/-- The computation `x` of the model, its calls of `π` answered by `σ` and counted, returns the
value and the count of `y`. -/
def LiftsC (σ : Equiv.Perm KeccakState) {α : Type} (x : Perm α) (y : Counted α) : Prop :=
  simulateQ (permutationImpl σ) (withQueryCost permutationCallCost x) = pure y.run

section LiftsC

variable {σ : Equiv.Perm KeccakState} {α β γ : Type}

/-- A value lifts to itself, with no call. -/
theorem LiftsC.of_pure (a : α) : LiftsC σ (Pure.pure a) (Pure.pure a) := by
  simp only [LiftsC, withQueryCost_pure, simulateQ_pure]
  rfl

/-- A lifted computation, its value and count rewritten. -/
theorem LiftsC.of_eq {x : Perm α} {y y' : Counted α} (h : LiftsC σ x y) (e : y = y') :
    LiftsC σ x y' := e ▸ h

/-- A sequence lifts when its two parts do: the counts add. -/
theorem LiftsC.bind {x : Perm α} {y : Counted α} {f : α → Perm β} {g : α → Counted β}
    (hx : LiftsC σ x y) (hf : ∀ a, LiftsC σ (f a) (g a)) : LiftsC σ (x >>= f) (y >>= g) := by
  unfold LiftsC at *
  rw [withQueryCost_bind, simulateQ_bind, hx, pure_bind, simulateQ_bind, hf, pure_bind,
    simulateQ_pure]
  rfl

/-- The image of a lifted computation by a function. -/
theorem LiftsC.map {x : Perm α} {y : Counted α} (hx : LiftsC σ x y) (f : α → β) :
    LiftsC σ (f <$> x) (f <$> y) := by
  unfold LiftsC at *
  rw [withQueryCost_map, simulateQ_map, hx, map_pure]
  rfl

/-- A conditional lifts when its two branches do. -/
theorem LiftsC.ite {c : Prop} {_ : Decidable c} {x x' : Perm α} {y y' : Counted α}
    (h : LiftsC σ x y) (h' : LiftsC σ x' y') :
    LiftsC σ (if c then x else x') (if c then y else y') := by
  split <;> assumption

/-- `List.mapM` of a function whose every value lifts. -/
theorem LiftsC.mapM {f : γ → Perm β} {g : γ → Counted β} (h : ∀ a, LiftsC σ (f a) (g a))
    (l : List γ) : LiftsC σ (l.mapM f) (l.mapM g) := by
  induction l with
  | nil =>
    simp only [List.mapM_nil]
    exact LiftsC.of_pure _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact (h a).bind fun _ ↦ ih.bind fun _ ↦ LiftsC.of_pure _

/-- `List.foldlM` of a step whose every value lifts. -/
theorem LiftsC.foldlM {f : β → γ → Perm β} {g : β → γ → Counted β}
    (h : ∀ s a, LiftsC σ (f s a) (g s a)) (l : List γ) (s : β) :
    LiftsC σ (l.foldlM f s) (l.foldlM g s) := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldlM_nil]
    exact LiftsC.of_pure _
  | cons a l ih =>
    simp only [List.foldlM_cons]
    exact (h s a).bind fun b ↦ ih b

/-! ### The sponges -/

/-- A call `π x` returns `σ x` and counts for one. -/
theorem LiftsC.queryPermutation (x : KeccakState) :
    LiftsC σ (queryPermutation x) ((σ x, 1) : KeccakState × ℕ) := by
  unfold LiftsC
  rw [← bind_pure (Model.queryPermutation x), Model.queryPermutation, withQueryCost_query_bind]
  simp only [withQueryCost_pure, pure_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
  rfl

/-- Absorbing `n` whole blocks and the last one: `n + 1` calls. -/
theorem LiftsC.absorbWith (first : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
    LiftsC σ (Keccak.absorbWith Model.queryPermutation first n s d)
      ((Id.run (Keccak.absorbWith (fun x ↦ pure (σ x)) first n s d), n + 1) : KeccakState × ℕ)
  | 0, _, _ => LiftsC.queryPermutation _
  | n + 1, _, d => by
    refine LiftsC.of_eq ((LiftsC.queryPermutation _).bind fun a ↦
      LiftsC.absorbWith first n a (d.drop Keccak.rate)) ?_
    exact Prod.ext rfl (Nat.add_comm 1 (n + 1))

/-- Squeezing `more` further blocks: `more` calls. -/
theorem LiftsC.squeezeWith : ∀ (more : ℕ) (s : KeccakState),
    LiftsC σ (Keccak.squeezeWith Model.queryPermutation more s)
      ((Id.run (Keccak.squeezeWith (fun x ↦ pure (σ x)) more s), more) :
        List (Vector UInt8 136) × ℕ)
  | 0, _ => LiftsC.of_pure _
  | more + 1, _ => by
    refine LiftsC.of_eq ((LiftsC.queryPermutation _).bind fun a ↦
      (LiftsC.squeezeWith more a).bind fun _ ↦ LiftsC.of_pure _) ?_
    exact Prod.ext rfl (Nat.add_comm 1 more)

end LiftsC

section Scheme

variable (σ : Equiv.Perm KeccakState)

/-- Keccak-256 over `π` returns Keccak-256 over `σ`, in `⌊n / 136⌋ + 1` calls. -/
theorem liftsC_keccak256 (data : Bytes) :
    LiftsC σ (keccak256 data) ((counted (hashesOf σ)).keccak256 data) :=
  ((LiftsC.absorbWith _ _ _ _).bind fun _ ↦ LiftsC.of_pure _).map Keccak.digestBytes

/-- SHAKE256 over `π` returns SHAKE256 over `σ`, in `⌊n / 136⌋ + 1 + ⌊(L - 1) / 136⌋` calls. -/
theorem liftsC_shake256 (data : Bytes) (length : ℕ) :
    LiftsC σ (shake256 data length) ((counted (hashesOf σ)).shake256 data length) :=
  ((LiftsC.absorbWith _ _ _ _).bind fun _ ↦
    (LiftsC.squeezeWith _ _).bind fun _ ↦ LiftsC.of_pure _).map Vector.toList

/-! ### The scheme, function by function: each returns the value and the count of its twin over
`counted (hashesOf σ)` -/

theorem liftsC_th (P address x : Bytes) :
    LiftsC σ (th P address x) (Gen.th (counted (hashesOf σ)) P address x) :=
  (liftsC_keccak256 σ _).map _

theorem liftsC_secrets (P S : Bytes) (count : ℕ) (address : Bytes) :
    LiftsC σ (secrets P S count address) (Gen.secrets (counted (hashesOf σ)) P S count address) :=
  (liftsC_shake256 σ _ _).map _

/-- `merkle` over a node function whose every value lifts. -/
theorem liftsC_merkle {node : ℕ → ℕ → Bytes → Perm Bytes} {node' : ℕ → ℕ → Bytes → Counted Bytes}
    (h : ∀ z i x, LiftsC σ (node z i x) (node' z i x)) : ∀ (height : ℕ) (leaves : List Bytes),
      LiftsC σ (merkle node height leaves) (Gen.merkle node' height leaves)
  | 0, _ => LiftsC.of_pure _
  | height + 1, leaves => by
    rw [merkle, Gen.merkle]
    exact (liftsC_merkle h height leaves).bind fun _ ↦
      (LiftsC.mapM (fun _ ↦ h _ _ _) _).bind fun _ ↦ LiftsC.of_pure _

/-- `climb` over a node function whose every value lifts. -/
theorem liftsC_climb {node : ℕ → ℕ → Bytes → Perm Bytes} {node' : ℕ → ℕ → Bytes → Counted Bytes}
    (h : ∀ z i x, LiftsC σ (node z i x) (node' z i x)) (value : Bytes) (index : ℕ)
    (path : List Bytes) :
    LiftsC σ (climb node value index path) (Gen.climb node' value index path) :=
  LiftsC.foldlM (fun _ ⟨_, _⟩ ↦ h _ _ _) _ _

theorem liftsC_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    LiftsC σ (chain P layer tree leaf i value start stop)
      (Gen.chain (counted (hashesOf σ)) P layer tree leaf i value start stop) :=
  LiftsC.foldlM (fun _ _ ↦ liftsC_th σ _ _ _) _ _

theorem liftsC_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    LiftsC σ (digits P layer tree leaf M counter)
      (Gen.digits (counted (hashesOf σ)) P layer tree leaf M counter) :=
  ((liftsC_keccak256 σ _).map _).bind fun _ ↦ LiftsC.of_pure _

theorem liftsC_wotsSecrets (P S : Bytes) (layer tree leaf : ℕ) :
    LiftsC σ (wotsSecrets P S layer tree leaf)
      (Gen.wotsSecrets (counted (hashesOf σ)) P S layer tree leaf) :=
  liftsC_secrets σ _ _ _ _

theorem liftsC_wotsPk (P S : Bytes) (layer tree leaf : ℕ) :
    LiftsC σ (wotsPk P S layer tree leaf) (Gen.wotsPk (counted (hashesOf σ)) P S layer tree leaf) :=
  (liftsC_wotsSecrets σ _ _ _ _ _).bind fun _ ↦
    (LiftsC.mapM (fun ⟨_, _⟩ ↦ liftsC_chain σ _ _ _ _ _ _ _ _) _).bind fun _ ↦ liftsC_th σ _ _ _

theorem liftsC_wotsCounter (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) : ∀ attempts c : ℕ,
    LiftsC σ (wotsCounter P layer tree leaf M attempts c)
      (Gen.wotsCounter (counted (hashesOf σ)) P layer tree leaf M attempts c)
  | 0, _ => LiftsC.of_pure _
  | attempts + 1, c => by
    rw [wotsCounter, Gen.wotsCounter]
    exact (liftsC_digits σ _ _ _ _ _ _).bind fun _ ↦
      LiftsC.ite (LiftsC.of_pure _) (liftsC_wotsCounter P layer tree leaf M attempts (c + 1))

theorem liftsC_wotsSign (P S : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    LiftsC σ (wotsSign P S layer tree leaf M)
      (Gen.wotsSign (counted (hashesOf σ)) P S layer tree leaf M) := by
  unfold wotsSign Gen.wotsSign
  exact (liftsC_wotsCounter σ _ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => LiftsC.of_pure _
    | some (_, _) => (liftsC_wotsSecrets σ _ _ _ _ _).bind fun _ ↦
        (LiftsC.mapM (fun ⟨_, _⟩ ↦ liftsC_chain σ _ _ _ _ _ _ _ _) _).bind fun _ ↦ LiftsC.of_pure _

theorem liftsC_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) :
    LiftsC σ (wotsPkFromSig P layer tree leaf M sig)
      (Gen.wotsPkFromSig (counted (hashesOf σ)) P layer tree leaf M sig) :=
  (liftsC_digits σ _ _ _ _ _ _).bind fun _ ↦
    LiftsC.ite (LiftsC.of_pure _)
      ((LiftsC.mapM (fun ⟨_, _⟩ ↦ liftsC_chain σ _ _ _ _ _ _ _ _) _).bind fun _ ↦
        (liftsC_th σ _ _ _).map _)

theorem liftsC_treeNode (P : Bytes) (layer tree z i : ℕ) (x : Bytes) :
    LiftsC σ (treeNode P layer tree z i x)
      (Gen.treeNode (counted (hashesOf σ)) P layer tree z i x) :=
  liftsC_th σ _ _ _

theorem liftsC_forsNode (P : Bytes) (tree leaf c z i : ℕ) (x : Bytes) :
    LiftsC σ (forsNode P tree leaf c z i x)
      (Gen.forsNode (counted (hashesOf σ)) P tree leaf c z i x) :=
  liftsC_th σ _ _ _

theorem liftsC_forsSign (P S : Bytes) (tree leaf : ℕ) (indices : List ℕ) :
    LiftsC σ (forsSign P S tree leaf indices)
      (Gen.forsSign (counted (hashesOf σ)) P S tree leaf indices) :=
  (LiftsC.foldlM (fun ⟨_, _⟩ ⟨_, c⟩ ↦
    (liftsC_secrets σ _ _ _ _).bind fun _ ↦
      (LiftsC.mapM (fun ⟨_, _⟩ ↦ liftsC_forsNode σ P tree leaf c _ _ _) _).bind fun _ ↦
        (liftsC_merkle σ (liftsC_forsNode σ P tree leaf c) _ _).bind fun _ ↦ LiftsC.of_pure _)
    _ _).bind fun ⟨_, _⟩ ↦ (liftsC_th σ _ _ _).bind fun _ ↦ LiftsC.of_pure _

theorem liftsC_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) :
    LiftsC σ (forsPkFromSig P tree leaf indices sig)
      (Gen.forsPkFromSig (counted (hashesOf σ)) P tree leaf indices sig) :=
  (LiftsC.mapM (fun ⟨⟨_, _⟩, c⟩ ↦
    (liftsC_forsNode σ P tree leaf c _ _ _).bind fun _ ↦
      liftsC_climb σ (liftsC_forsNode σ P tree leaf c) _ _ _) _).bind fun _ ↦ liftsC_th σ _ _ _

theorem liftsC_digest (R P root m : Bytes) :
    LiftsC σ (digest R P root m) (Gen.digest (counted (hashesOf σ)) R P root m) :=
  (liftsC_keccak256 σ _).bind fun _ ↦ LiftsC.of_pure _

theorem liftsC_keygen (S : Bytes) (b : ℕ) :
    LiftsC σ (keygen S b) (Gen.keygen (counted (hashesOf σ)) S b) := by
  unfold keygen Gen.keygen
  refine (liftsC_shake256 σ _ _).bind fun _ ↦
    (LiftsC.mapM (fun _ ↦ liftsC_wotsPk σ _ _ _ _ _) _).bind fun _ ↦
      (liftsC_merkle σ (liftsC_treeNode σ _ _ _) _ _).bind fun _ ↦
        LiftsC.ite ((liftsC_secrets σ _ _ _ _).bind fun _ ↦ ?_) ((LiftsC.of_pure _).bind fun _ ↦ ?_)
  all_goals
    exact (LiftsC.foldlM (fun _ ⟨_, _⟩ ↦ liftsC_treeNode σ _ _ _ _ _ _) _ _).bind fun _ ↦
      LiftsC.of_pure _

theorem liftsC_randomizer (sk : SecretKey) (m : Bytes) : ∀ attempts R : ℕ,
    LiftsC σ (randomizer sk m attempts R) (Gen.randomizer (counted (hashesOf σ)) sk m attempts R)
  | 0, _ => LiftsC.of_pure _
  | attempts + 1, R => by
    rw [randomizer, Gen.randomizer]
    exact (liftsC_digest σ _ _ _ _).bind fun ⟨_, _⟩ ↦
      LiftsC.ite (LiftsC.of_pure _) (liftsC_randomizer sk m attempts _)

theorem liftsC_signLayer (sk : SecretKey) (index layer : ℕ) (M : Bytes) :
    LiftsC σ (signLayer sk index layer M)
      (Gen.signLayer (counted (hashesOf σ)) sk index layer M) := by
  unfold signLayer Gen.signLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (liftsC_wotsSign σ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => LiftsC.of_pure _
    | some _ => LiftsC.ite
        ((LiftsC.mapM (fun _ ↦ liftsC_wotsPk σ _ _ _ _ _) _).bind fun _ ↦
          (liftsC_merkle σ (liftsC_treeNode σ _ _ _) _ _).bind fun _ ↦ LiftsC.of_pure _)
        (LiftsC.of_pure _)

/-- No `dsimp` before the FORS step: the kernel would compare the counted twin by evaluating it. -/
theorem liftsC_sign (sk : SecretKey) (m : Bytes) :
    LiftsC σ (sign sk m) (Gen.sign (counted (hashesOf σ)) sk m) := by
  unfold sign Gen.sign
  refine LiftsC.ite (LiftsC.of_pure _) ((liftsC_keccak256 σ _).bind fun _ ↦
    (liftsC_randomizer σ _ _ _ _).bind fun r ↦ ?_)
  rcases r with _ | ⟨R, index, indices⟩
  · exact LiftsC.of_pure _
  · exact (liftsC_forsSign σ _ _ _ _ _).bind fun ⟨_, _⟩ ↦
      (liftsC_signLayer σ _ _ _ _).bind fun r0 ↦
        match r0 with
        | none => LiftsC.of_pure _
        | some (_, _) => (liftsC_signLayer σ _ _ _ _).bind fun r1 ↦
            match r1 with
            | none => LiftsC.of_pure _
            | some (_, _) => (liftsC_signLayer σ _ _ _ _).bind fun r2 ↦
                match r2 with
                | none => LiftsC.of_pure _
                | some (_, _) => LiftsC.of_pure _

theorem liftsC_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) :
    LiftsC σ (verifyLayer P index layer M sig)
      (Gen.verifyLayer (counted (hashesOf σ)) P index layer M sig) := by
  unfold verifyLayer Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (liftsC_wotsPkFromSig σ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => LiftsC.of_pure _
    | some _ => (liftsC_climb σ (liftsC_treeNode σ _ _ _) _ _ _).map _

theorem liftsC_verify (pk m sig : Bytes) :
    LiftsC σ (verify pk m sig) (Gen.verify (counted (hashesOf σ)) pk m sig) := by
  unfold verify Gen.verify
  refine LiftsC.ite (LiftsC.of_pure _) ((liftsC_digest σ _ _ _ _).bind fun ⟨index, indices⟩ ↦ ?_)
  dsimp only
  rcases position index 0 with ⟨tree, leaf⟩
  exact (liftsC_forsPkFromSig σ _ _ _ _ _).bind fun _ ↦
    (liftsC_verifyLayer σ _ _ _ _ _).bind fun r0 ↦
      match r0 with
      | none => LiftsC.of_pure _
      | some _ => (liftsC_verifyLayer σ _ _ _ _ _).bind fun r1 ↦
          match r1 with
          | none => LiftsC.of_pure _
          | some _ => (liftsC_verifyLayer σ _ _ _ _ _).bind fun r2 ↦
              match r2 with
              | none => LiftsC.of_pure _
              | some _ => LiftsC.of_pure _

end Scheme

/-! ### The three algorithms -/

theorem simulateQ_keygen_cost (σ : Equiv.Perm KeccakState) (S : Bytes) (b : ℕ) :
    simulateQ (permutationImpl σ) (withQueryCost permutationCallCost (keygen S b)) =
      pure (Gen.keygen (counted (hashesOf σ)) S b).run :=
  liftsC_keygen σ S b

theorem simulateQ_sign_cost (σ : Equiv.Perm KeccakState) (sk : SecretKey) (m : Bytes) :
    simulateQ (permutationImpl σ) (withQueryCost permutationCallCost (sign sk m)) =
      pure (Gen.sign (counted (hashesOf σ)) sk m).run :=
  liftsC_sign σ sk m

theorem simulateQ_verify_cost (σ : Equiv.Perm KeccakState) (pk m sig : Bytes) :
    simulateQ (permutationImpl σ) (withQueryCost permutationCallCost (verify pk m sig)) =
      pure (Gen.verify (counted (hashesOf σ)) pk m sig).run :=
  liftsC_verify σ pk m sig

end leanSphincs.Spec
