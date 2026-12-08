module

public import Proof.Signing.Costed

@[expose] public section

/-! From the two random oracles to the random permutation: a bound on a slow or failed signature in
the random-oracle model holds over the permutation with `Q² / 2^509` more, `Q` the worst-case calls
of key generation and one signature. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

/-- The two hashes of the scheme over the permutation. -/
noncomputable abbrev overPi : QueryImpl TwoHash (OracleComp RandomPermutationOracles) :=
  twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)

open scoped Classical in
/-- The flag of a failed signature or of one that costs more than `X`. -/
noncomputable def slowFlag (X : ℕ) (out : Option Signature × ℕ) : Bool :=
  decide (out.1 = none ∨ X < out.2)

theorem slowFlag_eq_true (X : ℕ) (out : Option Signature × ℕ) :
    slowFlag X out = true ↔ (out.1 = none ∨ X < out.2) := by
  simp [slowFlag]

/-- Key generation from a seed, then one signature with the weights of its hash calls. -/
noncomputable def keygenSign (message : Message) (seed : MasterSeed) :
    OracleComp TwoHash (Option Signature × ℕ) := do
  let keys ← (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey))
  withQueryCost weight (Seeded.sign keys.2 message : OracleComp TwoHash (Option Signature))

/-- A two-hash scheme whose key generation is key generation and one signature of the real scheme, and
whose public key is the flag of a slow or failed signature; its verifier returns the flag. -/
noncomputable def slowScheme (X : ℕ) (message : Message) :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead MasterSeed Bool Unit Unit Unit Unit where
  sample := sampleMasterSeed
  keygen seed := (fun out ↦ (slowFlag X out, ())) <$> keygenSign message seed
  sign := fun _ _ ↦ pure ()
  verify pk _ := pure pk
  win := fun _ _ ↦ true

omit [Params] in
/-- A comparison of events of the continuations, from every state of the permutation, survives a
common prefix. -/
theorem prEvent_run_bind_mono {γ β β' : Type} (pre : OracleComp RandomPermutationOracles γ)
    (f : γ → OracleComp RandomPermutationOracles β) (g : γ → OracleComp RandomPermutationOracles β')
    (p : β → Prop) (q : β' → Prop)
    (h : ∀ c E, Pr{let o ← (simulateQ lazyRandomPermutationOracles (f c)).run E}[p o.1] ≤
      Pr{let o ← (simulateQ lazyRandomPermutationOracles (g c)).run E}[q o.1])
    (E : PermutationEdges KeccakState) :
    Pr{let o ← (simulateQ lazyRandomPermutationOracles (pre >>= f)).run E}[p o.1] ≤
      Pr{let o ← (simulateQ lazyRandomPermutationOracles (pre >>= g)).run E}[q o.1] := by
  simp only [simulateQ_bind, StateT.run_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x ↦ h x.1 x.2

omit [Params] in
/-- An event of a value fixed by the prefix is no likelier after a continuation. -/
theorem prEvent_bind_bind_pure_le {α β γ : Type} (A : ProbComp α) (B : α → ProbComp β) (f : α → γ)
    (p : γ → Prop) :
    Pr{let c ← A >>= fun a ↦ B a >>= fun _ ↦ pure (f a)}[p c] ≤ Pr{let a ← A}[p (f a)] := by
  refine prEvent_bind_le_prEvent_of_forall_eq_zero A _ (fun a ↦ p (f a)) p fun a ha ↦ ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun c hc ↦ ?_
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hc
  obtain ⟨_, _, rfl⟩ := hc
  exact ha

/-- The game of `slowScheme` against the adversary that does nothing. -/
theorem forgeryGame_slowScheme (X : ℕ) (message : Message) :
    forgeryGameWithWin ((slowScheme X message).overPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (fun _ ↦ pure ()) =
      (liftM sampleMasterSeed : OracleComp RandomPermutationOracles MasterSeed) >>= fun seed ↦
        simulateQ overPi (Seeded.keygenFromSeed seed :
          OracleComp TwoHash (PublicKey × Seeded.SecretKey)) >>= fun keys ↦
        slowFlag X <$> simulateQ overPi (withQueryCost weight
          (Seeded.sign keys.2 message : OracleComp TwoHash (Option Signature))) := by
  simp [forgeryGameWithWin, SchemeWithTwoHashes.overPermutation, slowScheme, keygenSign, overPi]

/-- The signer's event over the permutation is the win of the game of `slowScheme`, at most. -/
theorem prEvent_signing_le_game (X : ℕ) (message : Message) :
    Pr{let out ← runWithRandomPermutation (do
        let seed ← liftM rpmScheme.sampleSeed
        let (_, secretKey) ← rpmScheme.generateKeys seed
        withQueryCost permutationCallCost (rpmScheme.sign secretKey message))}[
      out.1 = none ∨ X < out.2] ≤
    Pr{let b ← runWithRandomPermutation (forgeryGameWithWin ((slowScheme X message).overPermutation
      keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) (fun _ ↦ pure ()))}[b = true] := by
  have hL : (do
        let seed ← liftM rpmScheme.sampleSeed
        let (_, secretKey) ← rpmScheme.generateKeys seed
        withQueryCost permutationCallCost (rpmScheme.sign secretKey message)) =
      ((liftM sampleMasterSeed : OracleComp RandomPermutationOracles MasterSeed) >>= fun seed ↦
        simulateQ overPi (Seeded.keygenFromSeed seed :
          OracleComp TwoHash (PublicKey × Seeded.SecretKey)) >>= fun keys ↦
        withQueryCost permutationCallCost (simulateQ overPi
          (Seeded.sign keys.2 message : OracleComp TwoHash (Option Signature)))) := by
    rw [rpmScheme_generateKeys_eq, rpmScheme_sign_eq]
    rfl
  rw [hL, forgeryGame_slowScheme]
  simp only [runWithRandomPermutation, StateT.run'_eq, Functor.map_map]
  refine prEvent_run_bind_mono _ _ _ (fun out : Option Signature × ℕ ↦ out.1 = none ∨ X < out.2)
    (fun b : Bool ↦ b = true) (fun seed E ↦ ?_) []
  refine prEvent_run_bind_mono _ _ _ (fun out : Option Signature × ℕ ↦ out.1 = none ∨ X < out.2)
    (fun b : Bool ↦ b = true) (fun keys E ↦ ?_) E
  refine (prEvent_withQueryCost_simulateQ_le overPi weight (twoHashOverPermutation_cost _ _ _)
    (Seeded.sign keys.2 message : OracleComp TwoHash (Option Signature))
    (fun r n ↦ r = none ∨ X < n) (fun a n n' hn h ↦ h.imp_right fun h ↦ h.trans_le hn) E).trans
    (le_of_eq ?_)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, slowFlag_eq_true]

/-- The game of `slowScheme` makes at most the calls of key generation and one signature. -/
theorem forgeryGame_slowScheme_cost (X : ℕ) (message : Message) :
    QueryCostAtMost (forgeryGameWithWin ((slowScheme X message).overPermutation keccakReading
      ShakeRead.bytes (fun _ ↦ shakeReading)) (fun _ ↦ pure ())) permutationCallCost
      (keygenCost + signCost) := by
  have hK : ∀ seed, QueryCostAtMost (((slowScheme X message).overPermutation keccakReading
      ShakeRead.bytes (fun _ ↦ shakeReading)).generateKeys seed) permutationCallCost
      (keygenCost + signCost) := fun seed ↦
    simulateQ_twoHashOverPermutation_cost _ _ _ (isWeightBound_map _
      (QueryCostAtMost.bind (CostAtMost.keygenFromSeed seed) fun keys ↦
        queryCostAtMost_withQueryCost weight weight (CostAtMost.sign keys.2 message)))
  have := forgeryGameWithWin_cost _ (fun _ ↦ pure ()) (K := keygenCost + signCost) (s := 0) (V := 0)
    (q := 0) (n := 0) hK
    (fun _ _ ↦ simulateQ_twoHashOverPermutation_cost _ _ _ (isWeightBound_pure _ _ 0))
    (fun _ _ ↦ simulateQ_twoHashOverPermutation_cost _ _ _ (isWeightBound_pure _ _ 0))
    (fun _ ↦ isWeightBound_pure _ _ 0) (fun _ ↦ isWeightBound_pure _ _ 0)
  exact this.mono (by omega)

omit [Params] in
/-- A run with the random oracles of a computation that starts with coins. -/
theorem run'_romImpl_liftM_bind {ι : Type} {hs : OracleSpec.{0, 0} ι} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] {α β : Type} (p : ProbComp α)
    (F : α → OracleComp (unifSpec + hs) β) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (liftM p >>= F)).run' c =
      p >>= fun a ↦ (simulateQ hs.romImpl (F a)).run' c := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, simulateQ_romImpl_liftM_run,
    bind_map_left, map_bind]

/-- With the two random oracles, the game of `slowScheme` is won at most as often as the signer is
slow or fails. -/
theorem prEvent_romGame_slowScheme_le (X : ℕ) (message : Message)
    (main : Bool → OracleComp (World HashOutput ShakeOutput + (Unit →ₒ Unit)) Unit) :
    Pr{let b ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
        (romGame shakeXofReading.cut (slowScheme X message) main)).run' ∅}[b = true] ≤
      Pr{let out ← romSigning message}[out.1 = none ∨ X < out.2] := by
  have hG : romGame shakeXofReading.cut (slowScheme X message) main =
      (liftM sampleMasterSeed : OracleComp (World HashOutput ShakeOutput) MasterSeed) >>= fun seed ↦
        simulateQ (hashW shakeXofReading.cut) (keygenSign message seed) >>= fun out ↦
          (simulateQ (QueryImpl.ofLift (World HashOutput ShakeOutput)
            (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp (World HashOutput ShakeOutput))) +
            signingOracle shakeXofReading.cut (slowScheme X message) ())
            (main (slowFlag X out))).run >>= fun _ ↦ pure (slowFlag X out) := by
    simp [romGame, slowScheme]
  rw [hG, run'_romImpl_liftM_bind]
  unfold romSigning
  refine prEvent_bind_mono_of_forall_le sampleMasterSeed _ _ (fun b : Bool ↦ b = true)
    (fun out : Option Signature × ℕ ↦ out.1 = none ∨ X < out.2) fun seed ↦ ?_
  refine le_trans (le_of_eq ?_) ((prEvent_bind_bind_pure_le (roRun (keygenSign message seed) ∅)
    (fun x ↦ (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      ((simulateQ (QueryImpl.ofLift (World HashOutput ShakeOutput)
        (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp (World HashOutput ShakeOutput))) +
        signingOracle shakeXofReading.cut (slowScheme X message) ())
        (main (slowFlag X x.1))).run)).run x.2)
    (fun x ↦ slowFlag X x.1) (· = true)).trans (le_of_eq ?_))
  · simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      map_bind, map_pure]
    rfl
  · simp only [slowFlag_eq_true, bind_pure_comp, Functor.map_map]
    rfl

theorem signsWithin_of_rom (X : ℕ) (ε : ℝ≥0∞)
    (h : ∀ message : Message, Pr{let out ← romSigning message}[out.1 = none ∨ X < out.2] ≤ ε) :
    SignsWithin rpmScheme X (ε + ((keygenCost + signCost : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) := by
  intro message
  refine (prEvent_signing_le_game X message).trans ?_
  have hrom : ∀ (q : ℕ) (main : Bool → OracleComp (World HashOutput ShakeOutput + (Unit →ₒ Unit)) Unit),
      (∀ r ∈ support (romExperiment shakeXofReading.cut (slowScheme X message) main), r.2 ≤ q) →
        Pr{let r ← romExperiment shakeXofReading.cut (slowScheme X message) main}[r.1 = true] ≤ ε := by
    intro q main _
    rw [prob_romExperiment]
    exact (prEvent_romGame_slowScheme_le X message main).trans (h message)
  have hQ := forgeryGame_slowScheme_cost X message
  have key := rpm_bound keccakReading shakeXofReading (slowScheme X message) (fun _ ↦ ε) hrom
    (fun _ ↦ pure ()) (keygenCost + signCost) hQ
  exact key

end leanSphincs.Signing
