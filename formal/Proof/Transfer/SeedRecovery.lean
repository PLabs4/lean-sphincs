module

public import Model.SeedRecovery
public import Proof.Transfer.CountingModes

@[expose] public section

/-!
# Transfer and counting-mode reduction for seed-recovery resistance

The seed-recovery game without counts (`plainSeedRecoveryGame`), its view as a `SchemeWithWin`
(`SignatureScheme.seedRecoveryWithWin`), and the reduction from the counted game in the mode
`{.direct, .signer, .verifier}` to `plainSeedRecoveryGame` with a truncated adversary
(`seedRecoveryAdvantage_le_plain`), using lower bounds on key generation (`KeygenMinCost`) and
signing (`SignMinCost`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Transfer

open Model

variable {Seed PK SK M Sig : Type}

/-! ## The plain seed-recovery game and its `SchemeWithWin` form -/

/-- The seed-recovery game without counts: key generation from a uniform seed, the adversary with
the signing phase outputting a candidate seed, and re-deriving a public key from that candidate. -/
noncomputable def plainSeedRecoveryGame [DecidableEq PK]
    (scheme : SignatureScheme Seed PK SK M Sig)
    (adversary : PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) Seed) :
    OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let (candidate, _) ← phase (scheme.sign secretKey) (adversary publicKey)
  let (derivedKey, _) ← scheme.generateKeys candidate
  return decide (derivedKey = publicKey)

/-- A signature scheme as a `SchemeWithWin` for seed recovery: the candidate is a seed, the
verifier re-derives a public key and checks equality with `pk`, and any transcript wins. -/
def _root_.leanSphincs.Model.SignatureScheme.seedRecoveryWithWin [DecidableEq PK]
    (scheme : SignatureScheme Seed PK SK M Sig) :
    SchemeWithWin Seed PK SK M (Option Sig) Seed where
  sampleSeed := scheme.sampleSeed
  generateKeys := scheme.generateKeys
  sign := scheme.sign
  verify pk candidate := do
    let (derivedKey, _) ← scheme.generateKeys candidate
    return decide (derivedKey = pk)
  winningCondition _ _ := true

/-- The plain seed-recovery game is the `SchemeWithWin` game of `seedRecoveryWithWin`. -/
theorem plainSeedRecoveryGame_eq_withWin [DecidableEq PK]
    (scheme : SignatureScheme Seed PK SK M Sig)
    (adversary : PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) Seed) :
    plainSeedRecoveryGame scheme adversary =
      forgeryGameWithWin scheme.seedRecoveryWithWin adversary := by
  unfold plainSeedRecoveryGame forgeryGameWithWin SignatureScheme.seedRecoveryWithWin
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  obtain ⟨pk, sk⟩ := keys
  refine bind_congr fun z ↦ ?_
  simp

/-! ## Truncation in the counted seed-recovery game -/

section Truncate

variable [DecidableEq PK]

/-- The counted seed-recovery game after the adversary's phase. -/
noncomputable def seedCountedTail (scheme : SignatureScheme Seed PK SK M Sig)
    (pk : PK) (keygenCalls : ℕ)
    (z : Seed × (QueryLog (M →ₒ Option Sig) × QueryCounts)) :
    OracleComp RandomPermutationOracles (Bool × QueryCounts) :=
  withQueryCost permutationCallCost (scheme.generateKeys z.1) >>= fun v ↦
    pure (decide (v.1.1 = pk),
      z.2.2 + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier v.2)

/-- The plain seed-recovery game after the adversary's phase. -/
def seedPlainTail (scheme : SignatureScheme Seed PK SK M Sig) (pk : PK)
    (z : Seed × QueryLog (M →ₒ Option Sig)) :
    OracleComp RandomPermutationOracles Bool :=
  scheme.generateKeys z.1 >>= fun keys ↦ pure (decide (keys.1 = pk))

theorem seedRecoveryGame_eq (scheme : SignatureScheme Seed PK SK M Sig)
    (adversary : PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) Seed) :
    seedRecoveryGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦
        withQueryCost permutationCallCost (scheme.generateKeys seed) >>= fun r ↦
          (simulateQ (countedOracles scheme r.1.2) (adversary r.1.1)).run ([], 0) >>=
            seedCountedTail scheme r.1.1 r.2 := rfl

theorem plainSeedRecoveryGame_eq (scheme : SignatureScheme Seed PK SK M Sig)
    (adversary : PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) Seed) :
    plainSeedRecoveryGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦
        scheme.generateKeys seed >>= fun keys ↦
          phase (scheme.sign keys.2) (adversary keys.1) >>= seedPlainTail scheme keys.1 := rfl

/-- Under a fixed permutation: the counted seed-recovery game won with at most `q` direct calls
and `N` signing requests, against the plain game won by the adversary cut to `q` and `N`. -/
theorem prEvent_seedRecoveryGame_le_truncate (scheme : SignatureScheme Seed PK SK M Sig)
    (σ : Equiv.Perm KeccakState)
    (adversary : PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) Seed) (q N : ℕ) :
    Pr{let r ← simulateQ (permutationImpl σ) (seedRecoveryGame scheme adversary)}[
        r.1 = true ∧ r.2 .direct ≤ q ∧ r.2 .sign ≤ N] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (plainSeedRecoveryGame scheme fun pk ↦ truncate (adversary pk) q N)}[b = true] := by
  rw [seedRecoveryGame_eq, plainSeedRecoveryGame_eq, simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
  refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun keys kc ↦ ?_
  have key := prEvent_countedRun_le_truncate scheme keys.2 σ q N
    (seedCountedTail scheme keys.1 kc) (seedPlainTail scheme keys.1)
    (fun r ↦ r.1 = true ∧ r.2 .direct ≤ q ∧ r.2 .sign ≤ N) (fun b ↦ b = true) ?_ ?_
    (adversary keys.1) [] 0
  · simpa using key
  · intro x L C hC
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [seedCountedTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    intro h
    exact hC (by simpa only [counts_end_direct, counts_end_sign] using h.2)
  · intro x L C _ _
    refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun v n ↦ ?_
    simp only [simulateQ_pure]
    by_cases hb : decide (v.1 = keys.1) = true
    · refine (prEvent_le_one _).trans (le_of_eq
        (prEvent_eq_one_of_forall_mem_support _ _ fun b hb' ↦ ?_).symm)
      simp only [support_pure, Set.mem_singleton_iff] at hb'
      subst hb'
      exact hb
    · refine le_trans (le_of_eq ?_) bot_le
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
      simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact fun h ↦ hb h.1

end Truncate

end leanSphincs.Transfer

namespace leanSphincs.Model

open Transfer

variable {Seed PK SK M Sig : Type}

/-! ## Lower bounds on key generation and signing costs -/

/-- Key generation makes at least `K` calls of `π`, under every fixed permutation. -/
def KeygenMinCost (scheme : SignatureScheme Seed PK SK M Sig) (K : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm KeccakState) (seed : Seed),
    ∀ out ∈ support (simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost (scheme.generateKeys seed))),
      K ≤ out.2

/-- Signing under any generated key makes at least `S` calls of `π`, under every fixed
permutation. -/
def SignMinCost (scheme : SignatureScheme Seed PK SK M Sig) (S : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm KeccakState) (seed : Seed) (keys : PK × SK),
    keys ∈ support (simulateQ (permutationImpl σ) (scheme.generateKeys seed)) →
    ∀ (message : M) (out : Option Sig × ℕ),
      out ∈ support (simulateQ (permutationImpl σ)
          (withQueryCost permutationCallCost (scheme.sign keys.2 message))) →
      S ≤ out.2

/-- During a counted run of an adversary, if every signing call makes at least `S` calls of `π`,
then `C .sign * S ≤ C .signer` is preserved throughout the run. -/
theorem countedRun_sign_mul_le_signer {α : Type} (scheme : SignatureScheme Seed PK SK M Sig)
    (sk : SK) (σ : Equiv.Perm KeccakState) (S : ℕ)
    (hS : ∀ (m : M) (out : Option Sig × ℕ),
      out ∈ support (simulateQ (permutationImpl σ)
          (withQueryCost permutationCallCost (scheme.sign sk m))) → S ≤ out.2)
    (oa : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α)
    (L : QueryLog (M →ₒ Option Sig)) (C : QueryCounts)
    (hC : C .sign * S ≤ C .signer)
    {z : α × (QueryLog (M →ₒ Option Sig) × QueryCounts)}
    (hz : z ∈ support (simulateQ (permutationImpl σ)
        ((simulateQ (countedOracles scheme sk) oa).run (L, C)))) :
    z.2.2 .sign * S ≤ z.2.2 .signer := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    rw [countedRun_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hC
  | query_bind t k ih =>
    rcases t with t | m
    · rw [countedRun_query_bind_inl, simulateQ_bind] at hz
      simp only [support_bind, Set.mem_iUnion] at hz
      obtain ⟨u, _, hz⟩ := hz
      refine ih u L (C + QueryCounts.single .direct (permutationCallCost t)) ?_ hz
      simpa [QueryCounts.single] using hC
    · rw [countedRun_query_bind_inr, simulateQ_bind] at hz
      simp only [support_bind, Set.mem_iUnion] at hz
      obtain ⟨r, hr, hz⟩ := hz
      have hSr : S ≤ r.2 := hS m r hr
      refine ih r.1 (L ++ [⟨m, r.1⟩])
        (C + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2) ?_ hz
      have h1 : (C + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2) .sign =
          C .sign + 1 := by simp [QueryCounts.single]
      have h2 : (C + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2) .signer =
          C .signer + r.2 := by simp [QueryCounts.single]
      rw [h1, h2, Nat.add_mul, Nat.one_mul]
      omega

/-- Under a fixed permutation, every run in the support of the counted seed-recovery game counts at
least `K` verifier calls and at least `S` signer calls per signing request. -/
theorem seedRecoveryGame_support_counts [DecidableEq PK]
    {scheme : SignatureScheme Seed PK SK M Sig} {K S : ℕ}
    (hK : KeygenMinCost scheme K) (hS : SignMinCost scheme S)
    (σ : Equiv.Perm KeccakState)
    (adversary : PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) Seed)
    (r : Bool × QueryCounts)
    (hr : r ∈ support (simulateQ (permutationImpl σ) (seedRecoveryGame scheme adversary))) :
    K ≤ r.2 .verifier ∧ r.2 .sign * S ≤ r.2 .signer := by
  rw [seedRecoveryGame_eq] at hr
  simp only [seedCountedTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨seed, -, keysC, hkeysC, z, hz, v, hv, rfl⟩ := hr
  have hkeys : keysC.1 ∈ support (simulateQ (permutationImpl σ) (scheme.generateKeys seed)) := by
    have hmap : Prod.fst <$> simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost (scheme.generateKeys seed)) =
        simulateQ (permutationImpl σ) (scheme.generateKeys seed) := by
      rw [← simulateQ_map, Signing.fst_map_withQueryCost]
    rw [← hmap, support_map]
    exact ⟨keysC, hkeysC, rfl⟩
  have hKv : K ≤ v.2 := hK σ z.1 v hv
  have hSz : z.2.2 .sign * S ≤ z.2.2 .signer :=
    countedRun_sign_mul_le_signer scheme keysC.1.2 σ S (hS σ seed keysC.1 hkeys)
      (adversary keysC.1.1) [] 0 (by simp) hz
  refine ⟨?_, ?_⟩
  · simp only [QueryCounts.single, Pi.add_apply, Pi.single_eq_same]
    omega
  · simp only [QueryCounts.single, Pi.add_apply]
    simpa using hSz

/-- In the counting mode `{.direct, .signer, .verifier}`, any adversary with budget `q` achieves
advantage at most that of its truncation to `(q - K)` direct calls and `(q - K) / S` signing
requests in the plain game (and advantage `0` when `q < K`). -/
theorem seedRecoveryAdvantage_le_plain [DecidableEq PK]
    {scheme : SignatureScheme Seed PK SK M Sig} {K S q : ℕ}
    (hK : KeygenMinCost scheme K) (hS : SignMinCost scheme S) (hSpos : 0 < S)
    (adversary : PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) Seed)
    (hq : SeedHasQueryBound scheme {.direct, .signer, .verifier} adversary q) :
    (K ≤ q → seedRecoveryAdvantage scheme adversary ≤
      Pr{let b ← runWithRandomPermutation (plainSeedRecoveryGame scheme fun pk ↦
          truncate (adversary pk) (q - K) ((q - K) / S))}[b = true]) ∧
    (¬ K ≤ q → seedRecoveryAdvantage scheme adversary = 0) := by
  have hq' := (OracleComp.prEvent_eq_one_iff _ _).mp hq
  have hsum : ∀ r : Bool × QueryCounts,
      ∑ kind ∈ ({.direct, .signer, .verifier} : Finset QueryKind), r.2 kind =
        r.2 .direct + r.2 .signer + r.2 .verifier := fun r ↦ by
    have h1 : (QueryKind.direct : QueryKind) ∉ ({.signer, .verifier} : Finset QueryKind) := by
      decide
    have h2 : (QueryKind.signer : QueryKind) ≠ QueryKind.verifier := by decide
    rw [Finset.sum_insert h1, Finset.sum_pair h2, Nat.add_assoc]
  have hadv : seedRecoveryAdvantage scheme adversary =
      Pr{let r ← runWithRandomPermutation (seedRecoveryGame scheme adversary)}[
        r.1 = true ∧ r.2 .direct + r.2 .signer + r.2 .verifier ≤ q] :=
    prEvent_congr_of_support _ _ _ fun r hr ↦
      ⟨fun hw ↦ ⟨hw, hsum r ▸ hq' r hr⟩, And.left⟩
  refine ⟨fun hKq ↦ ?_, fun hKq ↦ ?_⟩
  · rw [hadv]
    refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
      (prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_).trans
        (prEvent_seedRecoveryGame_le_truncate scheme σ adversary (q - K) ((q - K) / S))
    obtain ⟨hKv, hSz⟩ := seedRecoveryGame_support_counts hK hS σ adversary r hr
    refine ⟨hw.1, by omega, (Nat.le_div_iff_mul_le hSpos).mpr (by omega)⟩
  · rw [hadv]
    refine le_antisymm ?_ bot_le
    refine (prEvent_runWithRandomPermutation_le _ (seedRecoveryGame scheme adversary) _
      (fun _ ↦ False) fun σ ↦ prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_).trans ?_
    · obtain ⟨hKv, -⟩ := seedRecoveryGame_support_counts hK hS σ adversary r hr
      omega
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ ↦ id).le

end leanSphincs.Model

end
