module

public import leanSphincs.Proof.Transfer.Signature
public import leanSphincs.Model.TwoHashes
public import leanSphincs.Proof.Transfer.CostCombinators

@[expose] public section

/-!
# The statement's model: `π` and `π⁻¹`, nothing else

The statement's model has coins, `π` and `π⁻¹` (`RandomPermutationOracles`); every party hashes
with Keccak-256 or SHAKE256 over `π` (`keccak256OverPermutation`, `shake256OverPermutation`). The
proofs reason in the model with a hash oracle (`KSpecH`, `Common.HashOracle`). A game of that model
with each hash call expanded into its permutation calls (`expand`) is a game of the statement's
model:

* `runK_expand`: with the same distribution against the lazily sampled permutation;
* `isWeightBound_expand_iff`: with the same number of permutation calls on every path (a hash of
  `n` bytes is `⌊n / 136⌋ + 1` calls of `π` on every path, and its 126 bytes can be any);
* `simulateQ_expand_embed`: an adversary of the statement's model, read in the model with the
  hash oracle (`embed`), is itself once expanded.

Changed from leanVM's `formal/common/Common/PiOnly.lean`: the hash oracle is the sponge of the two
functions read to 126 bytes (`wideOverPermutation`) instead of Keccak-256 with its 32-byte digest,
and the scheme's two hashes over `π` are read off it (`SufCma.simulateQ_expand_hashKH`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open LeanVM.Protocol

/-- The statement's Keccak state, `25` lanes (`Common.KState` is the bytes'). -/
local notation "LState" => LeanVM.Semantics.KeccakState

/-! ## The hash over `π`, through a simulation and in permutation calls -/

section Absorb

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Absorbing commutes with a simulation. -/
theorem simulateQ_absorbWith (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (first : UInt8) :
    ∀ (n : ℕ) (s : LState) (d : List UInt8),
      simulateQ impl (KeccakHash.absorbWith π first n s d) =
        KeccakHash.absorbWith (fun x ↦ simulateQ impl (π x)) first n s d
  | 0, s, d => rfl
  | n + 1, s, d => by
    simp only [KeccakHash.absorbWith, simulateQ_bind]
    congr 1
    funext s'
    exact simulateQ_absorbWith impl π first n s' _

/-- **The hash over `π`, read to 126 bytes, commutes with a simulation.** -/
theorem simulateQ_wideHashWith (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (msg : HashInput) :
    simulateQ impl (wideHashWith π msg) = wideHashWith (fun x ↦ simulateQ impl (π x)) msg := by
  simp only [wideHashWith, simulateQ_bind, simulateQ_pure, simulateQ_absorbWith]

end Absorb

/-- **The hash in the model**, read to 126 bytes: Keccak-256's sponge over `π` on `.inl msg` (its
digest the first 32 bytes) and SHAKE256's on `.inr msg`, one call of `π` per block of the padded
message. -/
def wideOverPermutation (msg : HashInput) : OracleComp RandomPermutationOracles WideBytes :=
  wideHashWith queryPermutation msg

/-- A state whose first 126 bytes are given: the hash's output can be any. -/
def wideState (d : WideBytes) : LState := Vector.ofFn fun i ↦ KeccakHash.littleEndianLane
    d.toList i

theorem squeeze126_wideState (d : WideBytes) : KeccakHash.squeeze126 (wideState d) = d := by
  refine Vector.ext fun j hj ↦ ?_
  have h1 : j / 8 < 25 := by omega
  have h2 : j % 8 < 8 := by omega
  have h3 : 8 * (j / 8) + j % 8 = j := by omega
  have hl : (wideState d)[j / 8]'h1 = KeccakHash.littleEndianLane d.toList (j / 8) := by
    rw [wideState, Vector.getElem_ofFn]
  rw [KeccakHash.squeeze126, Vector.getElem_ofFn]
  change (KeccakHash.wordBytes (LeanVM.Semantics.Keccak.lane (wideState d) (j / 8))).getD
    (j % 8) 0 = d[j]
  rw [LeanVM.Rpm.lane_eq_getElem _ _ h1, hl, LeanVM.Rpm.wordBytes_leLane_getD _ _ _ h2, h3,
    List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj), Vector.getElem_toList]

/-- The cost of the hash over `π` on `msg`: one call per block of the padded message. -/
theorem wideOverPermutation_bind {β : Type} (msg : HashInput)
    (f : WideBytes → OracleComp RandomPermutationOracles β) :
    wideOverPermutation msg >>= f =
      KeccakHash.absorbWith queryPermutation msg.first (msg.bytes.length / KeccakHash.rate)
        (Vector.replicate 25 0) msg.bytes >>= fun s ↦ f (KeccakHash.squeeze126 s) := by
  simp [wideOverPermutation, wideHashWith]

/-- **The hash over `π` makes `⌊n / 136⌋ + 1` permutation calls.** -/
theorem isWeightBound_wideOverPermutation_bind {β : Type} (msg : HashInput)
    {f : WideBytes → OracleComp RandomPermutationOracles β} {Q' : ℕ}
    (hf : ∀ d, QueryCostAtMost (f d) permutationCallCost Q') :
    QueryCostAtMost (wideOverPermutation msg >>= f) permutationCallCost
      (Q' + (msg.bytes.length / 136 + 1)) := by
  rw [wideOverPermutation_bind]
  exact isWeightBound_absorbWith _ (fun s ↦ hf _) _ _ _

/-- **The hash over `π` makes `⌊n / 136⌋ + 1` permutation calls on every path**, and its
126 bytes can be any. -/
theorem isWeightBound_wideOverPermutation_bind_inv {β : Type} (msg : HashInput)
    {f : WideBytes → OracleComp RandomPermutationOracles β} {Q : ℕ}
    (h : QueryCostAtMost (wideOverPermutation msg >>= f) permutationCallCost Q) :
    msg.bytes.length / 136 + 1 ≤ Q ∧
      ∀ d, QueryCostAtMost (f d) permutationCallCost (Q - (msg.bytes.length / 136 + 1)) := by
  rw [wideOverPermutation_bind] at h
  obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv _ _ _ _ _ h
  refine ⟨h1, fun d ↦ ?_⟩
  have := h2 (wideState d)
  rwa [squeeze126_wideState] at this

/-! ## Expanding the hash oracle -/

/-- **Each hash call expanded into its permutation calls**: coins, `π` and `π⁻¹` as they are,
the hash over `π` for the hash oracle. -/
def expand : QueryImpl KSpecH (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.inl m) => wideOverPermutation m
  | .inr (.inr q) => liftM (RandomPermutationOracles.query (.inr q))

/-- The statement's oracles among those with the hash oracle. -/
def embed : QueryImpl RandomPermutationOracles (OracleComp KSpecH)
  | .inl n => liftM (KSpecH.query (.inl n))
  | .inr q => liftM (KSpecH.query (.inr (.inr q)))

/-- The statement's answers to an expanded query are the answers with the hash oracle. -/
theorem kImpl_compose_expand : lazyRandomPermutationOracles ∘ₛ expand = kImplH := by
  funext t
  rcases t with n | m | q
  · simp only [QueryImpl.apply_compose, expand, simulateQ_spec_query]
    rfl
  · change simulateQ lazyRandomPermutationOracles (wideHashWith queryPermutation m) =
      wideHashWith (fun x ↦ lazyRandomPermutation (.forward x)) m
    rw [simulateQ_wideHashWith]
    simp only [queryPermutation, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.apply_compose, expand, simulateQ_spec_query]
    rfl

/-- **An expanded game has the game's distribution.** -/
theorem runK_expand {α : Type} (G : OracleComp KSpecH α) :
    runWithRandomPermutation (simulateQ expand G) = runKH G := by
  rw [runWithRandomPermutation, runKH, ← QueryImpl.simulateQ_compose, kImpl_compose_expand]

/-- **An adversary of the statement's model, embedded then expanded, is itself.** -/
theorem simulateQ_expand_embed {α : Type} (A : OracleComp RandomPermutationOracles α) :
    simulateQ expand (simulateQ embed A) = A := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' A]
  congr 1
  funext t
  rcases t with n | q
  · simp [embed, expand]
  · simp [embed, expand]

/-- **An expanded game makes the game's permutation calls.** -/
theorem isWeightBound_expand {α : Type} {G : OracleComp KSpecH α} {Q : ℕ}
    (h : QueryCostAtMost G permCallsH Q) :
    QueryCostAtMost (simulateQ expand G) permutationCallCost Q := by
  induction G using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [simulateQ_query_bind]
    rcases t with n | m | q
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨Nat.zero_le _, fun u ↦ ih u (h.2 u)⟩
    · change QueryCostAtMost (wideOverPermutation m >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q
      have h1 : m.bytes.length / 136 + 1 ≤ Q := h.1
      have := isWeightBound_wideOverPermutation_bind m (fun d ↦ ih d (h.2 d))
      rwa [show Q - permCallsH (.inr (.inl m)) + (m.bytes.length / 136 + 1) = Q by
        simp only [permCallsH]; omega] at this
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr q)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- **An expanded game's permutation calls bound the game's.** -/
theorem isWeightBound_expand_iff {α : Type} (G : OracleComp KSpecH α) (Q : ℕ) :
    QueryCostAtMost (simulateQ expand G) permutationCallCost Q ↔
      QueryCostAtMost G permCallsH Q := by
  refine ⟨fun h ↦ ?_, isWeightBound_expand⟩
  induction G using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [simulateQ_query_bind] at h
    rw [isWeightBound_query_bind_iff]
    rcases t with n | m | q
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q at h
      rw [isWeightBound_query_bind_iff] at h
      exact ⟨Nat.zero_le _, fun u ↦ ih u _ (h.2 u)⟩
    · change QueryCostAtMost (wideOverPermutation m >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q at h
      obtain ⟨h1, h2⟩ := isWeightBound_wideOverPermutation_bind_inv m h
      exact ⟨h1, fun d ↦ ih d _ (h2 d)⟩
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr q)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q at h
      rw [isWeightBound_query_bind_iff] at h
      exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩

/-! ## The SUF-CMA game -/

namespace SufCma

variable {R₁ R₂ Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (e₂ : WideBytes ≃ R₂)

/-- The adversary's oracles with the hash oracle: its queries of the model embedded, its signing
requests as they are. -/
def embedS : QueryImpl (RandomPermutationOracles + (Req →ₒ Resp))
    (OracleComp (KSpecH + (Req →ₒ Resp)))
  | .inl t => simulateQ (fun u ↦ liftM ((KSpecH + (Req →ₒ Resp)).query (.inl u)) :
      QueryImpl KSpecH (OracleComp (KSpecH + (Req →ₒ Resp)))) (embed t)
  | .inr r => liftM ((KSpecH + (Req →ₒ Resp)).query (.inr r))

/-- The adversary's oracles expanded: its hash calls into permutation calls, its signing requests
as they are. -/
def expandS : QueryImpl (KSpecH + (Req →ₒ Resp))
    (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))
  | .inl t => simulateQ (fun u ↦
      liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl u)) :
      QueryImpl RandomPermutationOracles
        (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))) (expand t)
  | .inr r => liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr r))

theorem simulateQ_expandS_embedS {α : Type}
    (A : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    simulateQ expandS (simulateQ embedS A) = A := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' A]
  congr 1
  funext t
  rcases t with (n | q) | r
  · simp [embedS, expandS, embed, expand]
  · simp [embedS, expandS, embed, expand]
  · simp [embedS, expandS]

/-- **The two hashes with the hash oracle, expanded, are the statement's hashes**: Keccak-256 over
`π` is the first 32 bytes of the 126 read on a Keccak-256 input, and SHAKE256 over `π` the 126
bytes read on a SHAKE256 input. -/
theorem simulateQ_expand_hashKH {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂) β) :
    simulateQ expand (simulateQ (hashKH e₁ e₂) X) =
      simulateQ (twoHashOverPermutation e₁ e₂) X := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with m | m
  · simp only [QueryImpl.apply_compose, hashKH, twoHashOverPermutation, expand, simulateQ_map,
      simulateQ_spec_query, wideOverPermutation, keccak256OverPermutation,
      LeanVM.Rpm.keccak256With_eq_wide, Functor.map_map, LeanVM.Rpm.toBytes_ofRpm]
  · simp only [QueryImpl.apply_compose, hashKH, twoHashOverPermutation, expand, simulateQ_map,
      simulateQ_spec_query, wideOverPermutation, shake256OverPermutation,
      LeanVM.Rpm.shake256With_eq_wide]

/-- **The statement's RPM game is the game with the hash oracle, expanded**, against the
adversary embedded. -/
theorem rpmGame_eq_expand (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    forgeryGameWithHash e₁ e₂ S main =
      simulateQ expand (rpmGameH e₁ e₂ S fun pk ↦ simulateQ embedS (main pk)) := by
  have hmid : ∀ (sk : SK) {α : Type} (oa : OracleComp (KSpecH + (Req →ₒ Resp)) α),
      simulateQ expand ((simulateQ (QueryImpl.ofLift KSpecH
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) + signingOracleKH e₁ e₂ S sk)
          oa).run) =
      (simulateQ (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          loggedSigningOracleWithHash e₁ e₂ S sk) (simulateQ expandS oa)).run := by
    intro sk α oa
    refine simulateQ_writer_run_comm _ _ _ _ (fun t ↦ ?_) oa
    rcases t with t | r
    · have h2 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH e₁ e₂ S sk) (.inl t)).run =
            (·, ∅) <$> (liftM (KSpecH.query t) : OracleComp KSpecH _) := rfl
      have h5 : (QueryImpl.ofLift RandomPermutationOracles
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
            loggedSigningOracleWithHash e₁ e₂ S sk) ∘ₛ
              (fun u ↦ liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl u)) :
                QueryImpl RandomPermutationOracles
                  (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))) =
          QueryImpl.ofLift RandomPermutationOracles
            (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) := by
        funext u
        simp only [QueryImpl.apply_compose, simulateQ_spec_query]
        rfl
      rw [h2, simulateQ_map, simulateQ_spec_query, expandS, ← QueryImpl.simulateQ_compose, h5,
        run_simulateQ_ofLift_writer]
      rfl
    · have h3 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH e₁ e₂ S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ (hashKH e₁ e₂) (S.sign sk r) := by
        simp [signingOracleKH]
      have h3' : ((QueryImpl.ofLift RandomPermutationOracles
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
            loggedSigningOracleWithHash e₁ e₂ S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
              simulateQ (twoHashOverPermutation e₁ e₂) (S.sign sk r) := by
        simp [loggedSigningOracleWithHash]
      rw [h3, simulateQ_map, simulateQ_expand_hashKH, expandS, simulateQ_spec_query, h3']
  simp only [forgeryGameWithHash, rpmGameH, simulateQ_bind, simulateQ_pure,
    simulateQ_expand_hashKH, hmid, simulateQ_expandS_embedS]
  rw [simulateQ_liftM_of_coins _ (fun n ↦ rfl)]

end SufCma

end Common
