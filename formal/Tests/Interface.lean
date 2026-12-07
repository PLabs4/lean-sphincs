import leanSphincs
/-!
# The interface, instantiated

The main theorems applied at the readings a scheme is likely to use: Keccak-256 read as leanVM reads
it (`BitVec 256`, the 32 bytes as a little-endian number, `digestBytesEquivBitVec`) and SHAKE256's
126 bytes as they are (`Equiv.refl`). The examples check that the instances the theorems need are
found (`SampleableType (BitVec 256)`, `SampleableType (Vector UInt8 126)`) and show the hypotheses a
scheme provides. They prove nothing new.
-/

open OracleComp OracleSpec Common Common.SufCma
open scoped ENNReal

namespace Tests

variable {Seed PK SK Req Resp F : Type}
  (S : SchemeWithTwoHashes (BitVec 256) WideBytes Seed PK SK Req Resp F)

/-- A random-oracle bound in the total number of hash calls, in the statement's model. -/
example (ε : ℕ → ℝ≥0∞)
    (hrom : ∀ (q : ℕ) (main : PK → OracleComp (World (BitVec 256) WideBytes + (Req →ₒ Resp)) F),
      (∀ r ∈ support (romExperiment S main), r.2 ≤ q) →
        Pr{let r ← romExperiment S main}[r.1 = true] ≤ ε q)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost
      (forgeryGame (S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes)) main)
      permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGame
        (S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes)) main)}[b = true] ≤
      ε Q + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  rpm_bound digestBytesEquivBitVec (Equiv.refl WideBytes) S ε hrom main Q hQ

/-- A random-oracle bound at the adversary's own count, at 159 bits: the cap is `k = 159`
(`2 · 159 + 2 + 159 ≤ 509`), and the honest parties' work at most `2^159` permutation calls. -/
example {slack maxRequests K s V : ℕ} (hrom : RomBoundAdv S 159 slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes)).generateKeys seed)
      permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes)).sign sk r)
      permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes)).verify pk f)
      permutationCallCost V)
    (hsmall : K + maxRequests * s + V ≤ 2 ^ 159) :
    StronglyUnforgeable (S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes))
      maxRequests (slack + 1) 159 :=
  stronglyUnforgeable_of_romBoundAdv digestBytesEquivBitVec (Equiv.refl WideBytes) S (k := 159)
    (by norm_num) (by norm_num) hrom hK hs hV hsmall

/-- The same at 128 bits with leanVM's cap `k = 128`. -/
example {slack maxRequests K s V : ℕ} (hrom : RomBoundAdv S 128 slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes)).generateKeys seed)
      permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes)).sign sk r)
      permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes)).verify pk f)
      permutationCallCost V)
    (hsmall : K + maxRequests * s + V ≤ 2 ^ 128) :
    StronglyUnforgeable (S.overPermutation digestBytesEquivBitVec (Equiv.refl WideBytes))
      maxRequests (slack + 1) 128 :=
  stronglyUnforgeable_of_romBoundAdv digestBytesEquivBitVec (Equiv.refl WideBytes) S (k := 128)
    (by norm_num) (by norm_num) hrom hK hs hV hsmall

/-- The permutation calls of an algorithm over `π` from its hash queries: an algorithm making one
Keccak-256 call on 52 bytes and one SHAKE256 call on 84 bytes makes two permutation calls. -/
example (a b : List UInt8) (ha : a.length = 52) (hb : b.length = 84) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation digestBytesEquivBitVec (Equiv.refl WideBytes))
      (do
        let x ← (liftM ((TwoHashSpec (BitVec 256) WideBytes).query (.inl a)) :
          OracleComp (TwoHashSpec (BitVec 256) WideBytes) (BitVec 256))
        let y ← (liftM ((TwoHashSpec (BitVec 256) WideBytes).query (.inr b)) :
          OracleComp (TwoHashSpec (BitVec 256) WideBytes) WideBytes)
        pure (x, y))) permutationCallCost 2 := by
  refine simulateQ_twoHashOverPermutation_cost _ _ ?_
  refine ((isWeightBound_query hashPermutationCost (.inl a)).bind fun _ ↦
    (isWeightBound_query hashPermutationCost (.inr b)).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono ?_
  simp [hashPermutationCost, ha, hb]

end Tests
