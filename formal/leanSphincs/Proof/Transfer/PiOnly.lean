module

public import leanSphincs.Proof.Transfer.Signature
public import leanSphincs.Scheme.TwoHashes
public import leanSphincs.Proof.Transfer.GameWithHash
public import leanSphincs.Proof.Transfer.CostCombinators

@[expose] public section

/-!
# The statement's model: `π` and `π⁻¹`, nothing else

The statement's model has coins, `π` and `π⁻¹` (`RandomPermutationOracles`); every party hashes
with Keccak-256 or SHAKE256 over `π` (`keccak256OverPermutation`, `shake256OverPermutation`). The
proofs reason in the model with a hash oracle (`KSpecH`, `Proof/Transfer/HashOracle.lean`). A game of that model
with each hash call expanded into its permutation calls (`expand`) is a game of the statement's
model:

* `runK_expand`: with the same distribution against the lazily sampled permutation;
* `isWeightBound_expand_iff`: with the same number of permutation calls on every path (a hash of
  `n` bytes is `⌊n / 136⌋ + 1` calls of `π` on every path, SHAKE256 read to `i + 1` blocks `i`
  more, and its blocks can be any);
* `simulateQ_expand_embed`: an adversary of the statement's model, read in the model with the
  hash oracle (`embed`), is itself once expanded.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

open leanSphincs.Keccak

/-- The statement's Keccak state, `25` lanes (`Transfer.KState` is the bytes'). -/
local notation "LState" => Model.KeccakState

/-! ## The hash over `π`, through a simulation and in permutation calls -/

section Absorb

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Absorbing commutes with a simulation. -/
theorem simulateQ_absorbWith (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (first : UInt8) :
    ∀ (n : ℕ) (s : LState) (d : List UInt8),
      simulateQ impl (Keccak.absorbWith π first n s d) =
        Keccak.absorbWith (fun x ↦ simulateQ impl (π x)) first n s d
  | 0, s, d => rfl
  | n + 1, s, d => by
    simp only [Keccak.absorbWith, simulateQ_bind]
    congr 1
    funext s'
    exact simulateQ_absorbWith impl π first n s' _

/-- The squeezing phase commutes with a simulation. -/
theorem simulateQ_squeezeV (impl : QueryImpl spec m) (π : LState → OracleComp spec LState) :
    ∀ (i : ℕ) (s : LState),
      simulateQ impl (squeezeV π i s) = squeezeV (fun x ↦ simulateQ impl (π x)) i s
  | 0, s => rfl
  | i + 1, s => by
    simp only [squeezeV, simulateQ_bind, simulateQ_pure]
    congr 1
    funext s'
    rw [simulateQ_squeezeV impl π i s']

/-- **The hash over `π`, read block by block, commutes with a simulation.** -/
theorem simulateQ_xofHashLanes (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (msg : XofInput) :
    simulateQ impl (xofHashLanes π msg) = xofHashLanes (fun x ↦ simulateQ impl (π x)) msg := by
  rcases msg with msg | ⟨msg, i⟩
  · simp only [xofHashLanes, simulateQ_bind, simulateQ_pure, simulateQ_absorbWith]
  · simp only [xofHashLanes, simulateQ_bind, simulateQ_absorbWith, simulateQ_squeezeV]

end Absorb

/-- **The hash in the model**, read block by block: Keccak-256's sponge over `π` on `.inl msg` (its
digest the first 32 bytes of the block) and SHAKE256's on `.inr (msg, i)`, read to `i + 1` blocks:
one call of `π` per block of the padded message, and `i` more. -/
def xofOverPermutation (msg : XofInput) : OracleComp RandomPermutationOracles (XofAnswer msg) :=
  xofHashLanes queryPermutation msg

/-- A state whose rate is given: a block of the hash can be any. -/
def rateState (d : RateBytes) : LState := Vector.ofFn fun i ↦ Keccak.littleEndianLane
    d.toList i

theorem rateBytes_rateState (d : RateBytes) : Keccak.rateBytes (rateState d) = d := by
  refine Vector.ext fun j hj ↦ ?_
  have h1 : j / 8 < 25 := by omega
  have h2 : j % 8 < 8 := by omega
  have h3 : 8 * (j / 8) + j % 8 = j := by omega
  have hl : (rateState d)[j / 8]'h1 = Keccak.littleEndianLane d.toList (j / 8) := by
    rw [rateState, Vector.getElem_ofFn]
  rw [Keccak.rateBytes, Vector.getElem_ofFn]
  change (Keccak.wordBytes (Keccak.lane (rateState d) (j / 8))).getD
    (j % 8) 0 = d[j]
  rw [Lanes.lane_eq_getElem _ _ h1, hl, Lanes.wordBytes_leLane_getD _ _ _ h2, h3,
    List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj), Vector.getElem_toList]

/-- The squeezing phase over `π`, then `f`: within `Q' + i` permutation calls when `f` is within
`Q'` on every blocks. -/
theorem isWeightBound_squeezeV_bind {β : Type} :
    ∀ (i : ℕ) {f : (Fin (i + 1) → RateBytes) → OracleComp RandomPermutationOracles β} {Q' : ℕ}
      (_ : ∀ v, QueryCostAtMost (f v) permutationCallCost Q') (s : LState),
      QueryCostAtMost (squeezeV queryPermutation i s >>= f) permutationCallCost (Q' + i)
  | 0, f, Q', hf, s => by
    simpa [squeezeV] using hf _
  | i + 1, f, Q', hf, s => by
    simp only [squeezeV, bind_assoc, pure_bind]
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      squeezeV queryPermutation i s' >>= fun rest ↦ f (Fin.cons _ rest))
      permutationCallCost (Q' + (i + 1))
    rw [isWeightBound_query_bind_iff]
    refine ⟨by simp only [permutationCallCost]; omega, fun u ↦ ?_⟩
    have h := isWeightBound_squeezeV_bind i
      (f := fun rest ↦ f (Fin.cons (Keccak.rateBytes s) rest)) (fun rest ↦ hf _) u
    simpa [permutationCallCost, show Q' + (i + 1) - 1 = Q' + i by omega] using h

/-- The squeezing phase over `π`, then `f`, within `Q` permutation calls: `i ≤ Q`, and `f` is
within the rest on every blocks whose first is the rate of the state (each call of `π` can answer
any state). -/
theorem isWeightBound_squeezeV_bind_inv {β : Type} :
    ∀ (i : ℕ) {f : (Fin (i + 1) → RateBytes) → OracleComp RandomPermutationOracles β} (s : LState)
      (Q : ℕ), QueryCostAtMost (squeezeV queryPermutation i s >>= f) permutationCallCost Q →
        i ≤ Q ∧ ∀ v : Fin (i + 1) → RateBytes, v 0 = Keccak.rateBytes s →
          QueryCostAtMost (f v) permutationCallCost (Q - i)
  | 0, f, s, Q, h => by
    refine ⟨Nat.zero_le _, fun v hv ↦ ?_⟩
    have e : v = fun _ ↦ Keccak.rateBytes s := by
      funext j
      rw [Fin.eq_zero j, hv]
    simpa [squeezeV, e] using h
  | i + 1, f, s, Q, h => by
    simp only [squeezeV, bind_assoc, pure_bind] at h
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      squeezeV queryPermutation i s' >>= fun rest ↦ f (Fin.cons _ rest)) permutationCallCost Q at h
    rw [isWeightBound_query_bind_iff] at h
    have h1 : 1 ≤ Q := by simpa [permutationCallCost] using h.1
    refine ⟨?_, fun v hv ↦ ?_⟩
    · obtain ⟨hi, -⟩ := isWeightBound_squeezeV_bind_inv i s _ (h.2 s)
      simp only [permutationCallCost] at hi
      omega
    · obtain ⟨-, h2⟩ := isWeightBound_squeezeV_bind_inv i (rateState (v 1)) _
        (h.2 (rateState (v 1)))
      have := h2 (Fin.tail v) (by rw [rateBytes_rateState]; rfl)
      rw [← hv, Fin.cons_self_tail] at this
      simpa [permutationCallCost, show Q - 1 - i = Q - (i + 1) by omega] using this

/-- **The hash over `π` makes its permutation calls**: `⌊n / 136⌋ + 1`, and for SHAKE256 one more
per block read after the first. -/
theorem isWeightBound_xofOverPermutation_bind {β : Type} (msg : XofInput)
    {f : XofAnswer msg → OracleComp RandomPermutationOracles β} {Q' : ℕ}
    (hf : ∀ d, QueryCostAtMost (f d) permutationCallCost Q') :
    QueryCostAtMost (xofOverPermutation msg >>= f) permutationCallCost (Q' + msg.calls) := by
  rcases msg with msg | ⟨msg, i⟩
  · simp only [xofOverPermutation, xofHashLanes, bind_assoc, pure_bind]
    exact isWeightBound_absorbWith _ (fun s ↦ hf _) _ _ _
  · simp only [xofOverPermutation, xofHashLanes, bind_assoc]
    have h := isWeightBound_absorbWith Keccak.shakePadFirst
      (g := fun s ↦ squeezeV queryPermutation i s >>= f) (Q' := Q' + i)
      (fun s ↦ isWeightBound_squeezeV_bind i hf s) (msg.length / Keccak.rate)
      (Vector.replicate 25 0) msg
    rwa [show Q' + i + (msg.length / Keccak.rate + 1) =
      Q' + XofInput.calls (.inr (msg, i)) by simp only [XofInput.calls, Keccak.rate]; omega]
      at h

/-- **The hash over `π` makes its permutation calls on every path**, and its blocks can be any. -/
theorem isWeightBound_xofOverPermutation_bind_inv {β : Type} (msg : XofInput)
    {f : XofAnswer msg → OracleComp RandomPermutationOracles β} {Q : ℕ}
    (h : QueryCostAtMost (xofOverPermutation msg >>= f) permutationCallCost Q) :
    msg.calls ≤ Q ∧ ∀ d, QueryCostAtMost (f d) permutationCallCost (Q - msg.calls) := by
  rcases msg with msg | ⟨msg, i⟩
  · simp only [xofOverPermutation, xofHashLanes, bind_assoc, pure_bind] at h
    obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv _ _ _ _ _ h
    refine ⟨h1, fun d ↦ ?_⟩
    have := h2 (rateState d)
    rwa [rateBytes_rateState] at this
  · simp only [xofOverPermutation, xofHashLanes, bind_assoc] at h
    obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv _ _ _ _ _ h
    have hi : ∀ d : Fin (i + 1) → RateBytes, i ≤ Q - (msg.length / Keccak.rate + 1) ∧
        QueryCostAtMost (f d) permutationCallCost (Q - (msg.length / Keccak.rate + 1) - i) := by
      intro d
      obtain ⟨h3, h4⟩ := isWeightBound_squeezeV_bind_inv i (rateState (d 0)) _
        (h2 (rateState (d 0)))
      exact ⟨h3, h4 d (rateBytes_rateState _).symm⟩
    have hc : XofInput.calls (.inr (msg, i)) = msg.length / Keccak.rate + 1 + i := by
      simp only [XofInput.calls, Keccak.rate]
    refine ⟨?_, fun d ↦ ?_⟩
    · have := (hi fun _ ↦ Vector.replicate 136 0).1
      omega
    · have := (hi d).2
      rwa [show Q - (msg.length / Keccak.rate + 1) - i = Q - XofInput.calls (.inr (msg, i)) by
        omega] at this

/-! ## Expanding the hash oracle -/

/-- **Each hash call expanded into its permutation calls**: coins, `π` and `π⁻¹` as they are,
the hash over `π` for the hash oracle. -/
def expand : QueryImpl KSpecH (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.inl m) => xofOverPermutation m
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
  · change simulateQ lazyRandomPermutationOracles (xofHashLanes queryPermutation m) =
      xofHashLanes (fun x ↦ lazyRandomPermutation (.forward x)) m
    rw [simulateQ_xofHashLanes]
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
    · change QueryCostAtMost (xofOverPermutation m >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q
      have h1 : m.calls ≤ Q := h.1
      have := isWeightBound_xofOverPermutation_bind m (fun d ↦ ih d (h.2 d))
      rwa [show Q - permCallsH (.inr (.inl m)) + m.calls = Q by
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
    · change QueryCostAtMost (xofOverPermutation m >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q at h
      obtain ⟨h1, h2⟩ := isWeightBound_xofOverPermutation_bind_inv m h
      exact ⟨h1, fun d ↦ ih d _ (h2 d)⟩
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr q)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q at h
      rw [isWeightBound_query_bind_iff] at h
      exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩

/-! ## The SUF-CMA game -/

section SufCma

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (len : K → ℕ)
  (rd : K → List UInt8 → R₂)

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
`π` is the first 32 bytes of the block read on a Keccak-256 input, and SHAKE256 over `π` read to
`L` bytes the first `L` bytes of the blocks read on a SHAKE256 input. -/
theorem simulateQ_expand_hashKH {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂ K) β) :
    simulateQ expand (simulateQ (hashKH e₁ len rd) X) =
      simulateQ (twoHashOverPermutation e₁ len rd) X := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with m | ⟨m, k⟩
  · simp only [QueryImpl.apply_compose, hashKH, twoHashOverPermutation, expand, simulateQ_map,
      simulateQ_spec_query, xofOverPermutation, keccak256OverPermutation,
      Lanes.keccak256With_eq_xof, Functor.map_map, Lanes.toBytes_ofRpm]
  · simp only [QueryImpl.apply_compose, hashKH, twoHashOverPermutation, expand, simulateQ_map,
      simulateQ_spec_query, xofOverPermutation, shake256OverPermutation,
      Lanes.shake256With_eq_xof, Functor.map_map]

/-- **The statement's RPM game is the game with the hash oracle, expanded**, against the
adversary embedded. -/
theorem rpmGame_eq_expand (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    forgeryGameWithHash e₁ len rd S main =
      simulateQ expand (rpmGameH e₁ len rd S fun pk ↦ simulateQ embedS (main pk)) := by
  have hmid : ∀ (sk : SK) {α : Type} (oa : OracleComp (KSpecH + (Req →ₒ Resp)) α),
      simulateQ expand ((simulateQ (QueryImpl.ofLift KSpecH
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) + signingOracleKH e₁ len rd S sk)
          oa).run) =
      (simulateQ (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          loggedSigningOracleWithHash e₁ len rd S sk) (simulateQ expandS oa)).run := by
    intro sk α oa
    refine simulateQ_writer_run_comm _ _ _ _ (fun t ↦ ?_) oa
    rcases t with t | r
    · have h2 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH e₁ len rd S sk) (.inl t)).run =
            (·, ∅) <$> (liftM (KSpecH.query t) : OracleComp KSpecH _) := rfl
      have h5 : (QueryImpl.ofLift RandomPermutationOracles
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
            loggedSigningOracleWithHash e₁ len rd S sk) ∘ₛ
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
          signingOracleKH e₁ len rd S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ (hashKH e₁ len rd) (S.sign sk r) := by
        simp [signingOracleKH]
      have h3' : ((QueryImpl.ofLift RandomPermutationOracles
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
            loggedSigningOracleWithHash e₁ len rd S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
              simulateQ (twoHashOverPermutation e₁ len rd) (S.sign sk r) := by
        simp [loggedSigningOracleWithHash]
      rw [h3, simulateQ_map, simulateQ_expand_hashKH, expandS, simulateQ_spec_query, h3']
  simp only [forgeryGameWithHash, rpmGameH, simulateQ_bind, simulateQ_pure,
    simulateQ_expand_hashKH, hmid, simulateQ_expandS_embedS]
  rw [simulateQ_liftM_of_coins _ (fun n ↦ rfl)]

end SufCma

end leanSphincs.Transfer
