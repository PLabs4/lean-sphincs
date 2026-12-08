module

public import Proof.Signing.Sign
public import Proof.Signing.Transfer
public import Proof.Signing.Numbers

@[expose] public section

/-! The search queries of one signature over the random permutation: a key with a certificate for
`T` search queries signs with at most `T` of them, except with probability `2^-144`. The route is
that of the permutation calls: Markov's inequality on the potential, then the transfer. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

/-- The proofs' signer over the permutation with its search queries counted. -/
noncomputable def signSearches (sk : Seeded.SecretKey) (message : Message) :
    OracleComp RandomPermutationOracles (Option Signature × ℕ) :=
  simulateQ overPi (withQueryCost searchWeight
    (Seeded.sign sk message : OracleComp TwoHash (Option Signature)))

/-- Markov's inequality: a failed run, or one of more than `t` search queries. -/
theorem Pot.markov_searches {σ : Type} {z V M : ℝ≥0∞} {C C' : Set HashInput}
    {oa : OracleComp TwoHash (Option σ)} {B : ℕ} (h : Pot z (pen V) C C' oa B M) (hz : 1 ≤ z)
    (hzt : z ≠ ⊤) (t : ℕ) (hV : V = z ^ (t + 1)) (c : Cache) (hc : KeysIn C c) :
    Pr{let o ← roRun (withQueryCost searchWeight oa) c}[o.1.1 = none ∨ t < o.1.2] ≤
      M / V := by
  obtain ⟨-, h2⟩ := h c hc
  have hV1 : 1 ≤ V := hV ▸ one_le_pow₀ hz
  have hV0 : V ≠ 0 := fun h0 ↦ by simp [h0] at hV1
  have hVt : V ≠ ⊤ := hV ▸ ENNReal.pow_ne_top hzt
  have hrun : roRun (withQueryCost searchWeight oa) c =
      (fun o : ((Option σ × ℕ) × ℕ) × Cache ↦ (o.1.1, o.2)) <$> run oa c := by
    unfold run
    rw [← roRun_map Prod.fst, fst_map_withQueryCost]
  rw [hrun, prEvent_map]
  calc Pr{let o ← run oa c}[o.1.1.1 = none ∨ t < o.1.1.2]
      ≤ ∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * pen V o.1.1.1 / V) := by
        refine prEvent_le_tsum_prEvent_mul_cost _ _ _ fun o hev ↦ ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt), one_mul]
        rcases hev with hev | hev
        · rw [hev]
          exact le_mul_of_one_le_left' (one_le_pow₀ hz)
        · calc V = z ^ (t + 1) * 1 := by rw [hV, mul_one]
            _ ≤ z ^ o.1.1.2 * pen V o.1.1.1 :=
              mul_le_mul' (pow_le_pow_right₀ hz hev) (one_le_pen hV1 _)
    _ = (∑' o, Pr{let y ← run oa c}[y = o] * (z ^ o.1.1.2 * pen V o.1.1.1)) / V := by
        simp only [div_eq_mul_inv, ← mul_assoc]
        rw [ENNReal.tsum_mul_right]
    _ ≤ M / V := ENNReal.div_le_div_right h2 V

/-- Key generation from a seed, then one signature with its search queries counted. -/
noncomputable def keygenSearch (message : Message) (seed : MasterSeed) :
    OracleComp TwoHash (Option Signature × ℕ) := do
  let keys ← (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey))
  withQueryCost searchWeight (Seeded.sign keys.2 message : OracleComp TwoHash (Option Signature))

/-- Key generation from a uniform seed, then one signature with its search queries counted. -/
noncomputable def romSearches (message : Message) : ProbComp (Option Signature × ℕ) := do
  let seed ← sampleMasterSeed
  let out ← roRun (do
    let keys ← (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey))
    withQueryCost searchWeight
      (Seeded.sign keys.2 message : OracleComp TwoHash (Option Signature))) ∅
  return out.1

theorem romSearches_le (z Mg Mc : ℝ≥0∞) (t : ℕ) (hz : 1 ≤ z) (hzt : z ≠ ⊤)
    (hg : (1 - landFail) * z + landFail * z * Mg ≤ Mg) (hg1 : z ≤ Mg)
    (hc : (1 - encodeFail) * z + encodeFail * z * Mc ≤ Mc) (hc1 : z ≤ Mc) (message : Message) :
    Pr{let out ← romSearches message}[out.1 = none ∨ t < out.2] ≤
      (Mg + z ^ (t + 1) * (landFail * z) ^ digestAttemptLimit) *
        z ^ (digestCalls * digestCallCost) *
        (Mc + z ^ (t + 1) * (encodeFail * z) ^ encodingAttemptLimit) ^ numLayers /
        z ^ (t + 1) := by
  unfold romSearches
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun seed _ ↦ ?_
  rw [roRun_bind]
  simp only [bind_assoc]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun o ho ↦ ?_
  have hkeys : KeysIn baseClass o.2 :=
    keysIn_of_allIn (AllIn.keygenFromSeed seed) Set.subset_union_left ∅
      (fun x hx ↦ absurd rfl hx) o ho
  have h := Pot.markov_searches (pot_sign (z ^ (t + 1)) hz hg hg1 hc hc1 o.1.2 message) hz hzt t
    rfl o.2 hkeys
  rw [bind_pure_comp, prEvent_map]
  exact h

/-- As `slowScheme`, the flag that of a failed signature or of more than `T` search queries. -/
noncomputable def searchScheme (T : ℕ) (message : Message) :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead MasterSeed Bool Unit Unit Unit Unit where
  sample := sampleMasterSeed
  keygen seed := (fun out ↦ (slowFlag T out, ())) <$> keygenSearch message seed
  sign := fun _ _ ↦ pure ()
  verify pk _ := pure pk
  win := fun _ _ ↦ true

/-- The game of `searchScheme` against the adversary that does nothing. -/
theorem forgeryGame_searchScheme (T : ℕ) (message : Message) :
    forgeryGameWithWin ((searchScheme T message).overPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (fun _ ↦ pure ()) =
      (liftM sampleMasterSeed : OracleComp RandomPermutationOracles MasterSeed) >>= fun seed ↦
        simulateQ overPi (Seeded.keygenFromSeed seed :
          OracleComp TwoHash (PublicKey × Seeded.SecretKey)) >>= fun keys ↦
        slowFlag T <$> signSearches keys.2 message := by
  simp [forgeryGameWithWin, SchemeWithTwoHashes.overPermutation, searchScheme, keygenSearch, signSearches,
    overPi]

/-- The signer's event over the permutation is the win of the game of `searchScheme`. -/
theorem prEvent_searches_eq_game (T : ℕ) (message : Message) :
    Pr{let out ← runWithRandomPermutation (do
        let seed ← liftM rpmScheme.sampleSeed
        let keys ← rpmScheme.generateKeys seed
        signSearches keys.2 message)}[out.1 = none ∨ T < out.2] =
    Pr{let b ← runWithRandomPermutation (forgeryGameWithWin ((searchScheme T message).overPermutation
      keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) (fun _ ↦ pure ()))}[b = true] := by
  have hL : (do
        let seed ← liftM rpmScheme.sampleSeed
        let keys ← rpmScheme.generateKeys seed
        signSearches keys.2 message) =
      ((liftM sampleMasterSeed : OracleComp RandomPermutationOracles MasterSeed) >>= fun seed ↦
        simulateQ overPi (Seeded.keygenFromSeed seed :
          OracleComp TwoHash (PublicKey × Seeded.SecretKey)) >>= fun keys ↦
        signSearches keys.2 message) := by
    rw [rpmScheme_generateKeys_eq]
    rfl
  have hG : forgeryGameWithWin ((searchScheme T message).overPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (fun _ ↦ pure ()) =
      slowFlag T <$> ((liftM sampleMasterSeed : OracleComp RandomPermutationOracles MasterSeed) >>=
        fun seed ↦ simulateQ overPi (Seeded.keygenFromSeed seed :
          OracleComp TwoHash (PublicKey × Seeded.SecretKey)) >>= fun keys ↦
        signSearches keys.2 message) := by
    rw [forgeryGame_searchScheme]
    simp only [map_bind]
  rw [hL, hG]
  simp only [runWithRandomPermutation, StateT.run'_eq, simulateQ_map, StateT.run_map,
    Functor.map_map, slowFlag_eq_true]

/-- The game of `searchScheme` makes at most the calls of key generation and one signature. -/
theorem forgeryGame_searchScheme_cost (T : ℕ) (message : Message) :
    QueryCostAtMost (forgeryGameWithWin ((searchScheme T message).overPermutation keccakReading
      ShakeRead.bytes (fun _ ↦ shakeReading)) (fun _ ↦ pure ())) permutationCallCost
      (keygenCost + signCost) := by
  have hK : ∀ seed, QueryCostAtMost (((searchScheme T message).overPermutation keccakReading
      ShakeRead.bytes (fun _ ↦ shakeReading)).generateKeys seed) permutationCallCost
      (keygenCost + signCost) := fun seed ↦
    simulateQ_twoHashOverPermutation_cost _ _ _ (isWeightBound_map _
      (QueryCostAtMost.bind (CostAtMost.keygenFromSeed seed) fun keys ↦
        queryCostAtMost_withQueryCost searchWeight weight (CostAtMost.sign keys.2 message)))
  have := forgeryGameWithWin_cost _ (fun _ ↦ pure ()) (K := keygenCost + signCost) (s := 0) (V := 0)
    (q := 0) (n := 0) hK
    (fun _ _ ↦ simulateQ_twoHashOverPermutation_cost _ _ _ (isWeightBound_pure _ _ 0))
    (fun _ _ ↦ simulateQ_twoHashOverPermutation_cost _ _ _ (isWeightBound_pure _ _ 0))
    (fun _ ↦ isWeightBound_pure _ _ 0) (fun _ ↦ isWeightBound_pure _ _ 0)
  exact this.mono (by omega)

/-- With the two random oracles, the game of `searchScheme` is won at most as often as the flag. -/
theorem prEvent_romGame_searchScheme_le (T : ℕ) (message : Message)
    (main : Bool → OracleComp (World HashOutput ShakeOutput + (Unit →ₒ Unit)) Unit) :
    Pr{let b ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
        (romGame shakeXofReading.cut (searchScheme T message) main)).run' ∅}[b = true] ≤
      Pr{let out ← romSearches message}[out.1 = none ∨ T < out.2] := by
  have hG : romGame shakeXofReading.cut (searchScheme T message) main =
      (liftM sampleMasterSeed : OracleComp (World HashOutput ShakeOutput) MasterSeed) >>=
        fun seed ↦ simulateQ (hashW shakeXofReading.cut) (keygenSearch message seed) >>= fun out ↦
          (simulateQ (QueryImpl.ofLift (World HashOutput ShakeOutput)
            (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp (World HashOutput ShakeOutput))) +
            signingOracle shakeXofReading.cut (searchScheme T message) ())
            (main (slowFlag T out))).run >>= fun _ ↦ pure (slowFlag T out) := by
    simp [romGame, searchScheme]
  rw [hG, run'_romImpl_liftM_bind]
  unfold romSearches
  refine prEvent_bind_mono_of_forall_le sampleMasterSeed _ _ (fun b : Bool ↦ b = true)
    (fun out : Option Signature × ℕ ↦ out.1 = none ∨ T < out.2) fun seed ↦ ?_
  refine le_trans (le_of_eq ?_) ((prEvent_bind_bind_pure_le (roRun (keygenSearch message seed) ∅)
    (fun x ↦ (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      ((simulateQ (QueryImpl.ofLift (World HashOutput ShakeOutput)
        (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp (World HashOutput ShakeOutput))) +
        signingOracle shakeXofReading.cut (searchScheme T message) ())
        (main (slowFlag T x.1))).run)).run x.2)
    (fun x ↦ slowFlag T x.1) (· = true)).trans (le_of_eq ?_))
  · simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      map_bind, map_pure]
    rfl
  · simp only [slowFlag_eq_true, bind_pure_comp, Functor.map_map]
    rfl

/-- A bound in the random-oracle model holds over the permutation with `Q² / 2^509` more. -/
theorem searchesWithin_of_rom (T : ℕ) (ε : ℝ≥0∞)
    (h : ∀ message : Message, Pr{let out ← romSearches message}[out.1 = none ∨ T < out.2] ≤ ε)
    (message : Message) :
    Pr{let out ← runWithRandomPermutation (do
        let seed ← liftM rpmScheme.sampleSeed
        let keys ← rpmScheme.generateKeys seed
        signSearches keys.2 message)}[out.1 = none ∨ T < out.2] ≤
      ε + ((keygenCost + signCost : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  rw [prEvent_searches_eq_game]
  have hrom : ∀ (q : ℕ)
      (main : Bool → OracleComp (World HashOutput ShakeOutput + (Unit →ₒ Unit)) Unit),
      (∀ r ∈ support (romExperiment shakeXofReading.cut (searchScheme T message) main),
        r.2 ≤ q) →
      Pr{let r ← romExperiment shakeXofReading.cut (searchScheme T message) main}[r.1 = true] ≤
        ε := by
    intro q main _
    rw [prob_romExperiment]
    exact (prEvent_romGame_searchScheme_le T message main).trans (h message)
  exact rpm_bound keccakReading shakeXofReading (searchScheme T message) (fun _ ↦ ε) hrom
    (fun _ ↦ pure ()) (keygenCost + signCost) (forgeryGame_searchScheme_cost T message)

/-- A key of three layers with a certificate for `T` signs within `T` search queries. -/
theorem searchesWithin_of_certificate (T : ℕ) (hlay : numLayers = 3)
    (hdigest : digestCalls * digestCallCost = 1)
    (hcert : Certificate landFail encodeFail T (keygenCost + signCost)) (message : Message) :
    Pr{let out ← runWithRandomPermutation (do
        let seed ← liftM rpmScheme.sampleSeed
        let keys ← rpmScheme.generateKeys seed
        signSearches keys.2 message)}[out.1 = none ∨ T < out.2] ≤ (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  obtain ⟨z, Mg, Mc, hz, hzt, hg, hg1, hc, hc1, hfinal⟩ := hcert
  refine (searchesWithin_of_rom T _
    (fun message ↦ romSearches_le z Mg Mc T hz hzt hg hg1 hc hc1 message) message).trans ?_
  rw [hlay, hdigest]
  exact hfinal

end leanSphincs.Signing
