module

public import Model.SufCma

/-!
# Seed-recovery resistance under chosen-message attacks

The seed-recovery game of a signature scheme in the random permutation model, with one key.
The challenger generates `(pk, sk)` from a uniform seed; the adversary receives `pk`, may query
coins, `π`, `π⁻¹`, and the signing oracle (with no bound on signing requests), and outputs a
candidate seed `seed'`. The adversary wins if re-deriving a public key from `seed'` yields `pk`.
Re-derivation calls of `π` are recorded under `QueryKind.verifier`.

## Motivation

This notion shows that in a future in which we are not happy with 144 bits of security anymore,
a proof-of-seed using a sufficiently secure non-interactive argument of knowledge would 
yield a higher security level. Concretely, the future proof-of-seed would prove an NP relation with
`pk` as the statement and any valid `seed` that rederives `pk` as the witness. By knowledge 
soundness, showing such a proof of seed reduces to breaking the game specified here.

We state the game without explicitly formalizing proof-of-seed or arguments of knowledge, because
this formalization is about our signature scheme being prepared for the future and not about any choice
of proof-of-seed implementation. 

Compared to SUF-CMA (`Model/SufCma.lean`), which guarantees unforgeability only up to a fixed signing limit
(`WithinSigningLimit`), seed-recovery resistance also holds even without a fixed signing cap.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The seed-recovery game: key generation from a uniform seed, then the adversary with
`countedOracles` outputting a candidate seed, then re-deriving the public key from that candidate.
It returns whether the re-derived public key equals `publicKey` and the counts of the run
(re-derivation calls are recorded under `.verifier`). -/
noncomputable def seedRecoveryGame [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Seed) :
    OracleComp RandomPermutationOracles (Bool × QueryCounts) := do
  -- sample the seed
  let seed ← liftM scheme.sampleSeed
  -- generate the keys, counting key generation's calls of `π`
  let ((publicKey, secretKey), keygenCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  -- run the adversary on the public key, with access to coins, `π`, `π⁻¹` and the signing oracle,
  -- starting from an empty transcript and zero counts; it returns a candidate seed, and the
  -- oracles leave the signing transcript (unused here) and the counts `sign`, `direct` and `signer`
  let (candidate, _log, counts) ←
    (simulateQ (countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
  -- re-derive a public key from the candidate seed, counting its calls of `π` as `verifier`
  let ((derivedKey, _), verifyCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys candidate)
  -- the adversary wins if the re-derived public key matches `publicKey`; the counts of the run are
  -- those of the adversary's phase, of key generation and of the re-derivation
  return (decide (derivedKey = publicKey),
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier verifyCalls)

/-- The probability that the adversary wins the seed-recovery game, over the seed, the adversary's
coins, and the random permutation. -/
noncomputable def seedRecoveryAdvantage [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Seed) :
    ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (seedRecoveryGame scheme adversary)}[result.1 = true]

/-- The work of the seed-recovery game with this adversary in the counting mode `mode` is at most
`q`, with probability one. -/
def SeedHasQueryBound [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (mode : Finset QueryKind)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Seed)
    (q : ℕ) : Prop :=
  Pr{let result ← runWithRandomPermutation (seedRecoveryGame scheme adversary)}[
    (∑ kind ∈ mode, result.2 kind) ≤ q] = 1

/-- `securityBits` bits of seed-recovery resistance under chosen-message attacks in the counting
mode `mode`, with no separate signing-request limit: every adversary whose work in `mode` is at
most `q ≥ 1` with probability one recovers a seed re-deriving `pk` with probability at most
`q · 2^-securityBits`. -/
def SeedRecoveryResistant [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (mode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Seed,
      SeedHasQueryBound scheme mode adversary q →
        seedRecoveryAdvantage scheme adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

/-- A mode that counts more kinds charges more work to the adversary's bound: seed-recovery
resistance in a mode implies resistance in every larger mode. -/
theorem SeedRecoveryResistant.mono_mode [DecidableEq PublicKey]
    {scheme : SignatureScheme Seed PublicKey SecretKey Message Signature}
    {securityBits : ℕ} {mode mode' : Finset QueryKind}
    (h : SeedRecoveryResistant scheme mode securityBits) (hsub : mode ⊆ mode') :
    SeedRecoveryResistant scheme mode' securityBits := by
  intro q hq1 adversary hq
  refine h q hq1 adversary ?_
  have hq' := (OracleComp.prEvent_eq_one_iff _ _).mp hq
  exact (OracleComp.prEvent_eq_one_iff _ _).mpr fun r hr ↦
    (Finset.sum_le_sum_of_subset hsub).trans (hq' r hr)

end leanSphincs.Model

end
