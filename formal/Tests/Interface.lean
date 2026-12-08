import leanSphincs
/-!
# The interface, instantiated

The main theorems of the transfer applied at the readings a scheme is likely to use: Keccak-256 read
as a little-endian number (`BitVec 256`, `digestBytesEquivBitVec`) and SHAKE256 read through any reading `R : XofReading` (a long answer in
`R₂`, a call of kind `k` read to `R.len k` bytes by `R.rd k`, and with the random oracle cut by
`R.cut k`). The examples check that the instances the theorems need are found
(`SampleableType (BitVec 256)`) and show the hypotheses a scheme provides. They prove nothing new.
-/

open OracleComp OracleSpec leanSphincs.Model leanSphincs.Transfer
open scoped ENNReal

namespace Tests

variable {R₂ K Seed PK SK Req Resp F : Type} [SampleableType R₂] {nb n₂ : ℕ}
  (R : XofReading R₂ K 136 nb n₂)
  (S : SchemeWithTwoHashes (BitVec 256) R₂ K Seed PK SK Req Resp F)

/-- A random-oracle bound in the total number of hash calls, in the statement's model. -/
example (ε : ℕ → ℝ≥0∞)
    (hrom : ∀ (q : ℕ) (main : PK → OracleComp (World (BitVec 256) R₂ + (Req →ₒ Resp)) F),
      (∀ r ∈ support (romExperiment R.cut S main), r.2 ≤ q) →
        Pr{let r ← romExperiment R.cut S main}[r.1 = true] ≤ ε q)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost
      (forgeryGame (S.overPermutation digestBytesEquivBitVec R.len R.rd) main)
      permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGame
        (S.overPermutation digestBytesEquivBitVec R.len R.rd) main)}[b = true] ≤
      ε Q + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  rpm_bound digestBytesEquivBitVec R S ε hrom main Q hQ

/-- A random-oracle bound at the adversary's own count, at 159 bits: the cap is `k = 159`
(`2 · 159 + 2 + 159 ≤ 509`), and the honest parties' work at most `2^159` permutation calls. -/
example {slack maxRequests Kg s V : ℕ} (hrom : RomBoundAdv R.cut S 159 slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).generateKeys seed)
      permutationCallCost Kg)
    (hs : ∀ sk r, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).sign sk r)
      permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).verify pk f)
      permutationCallCost V)
    (hsmall : Kg + maxRequests * s + V ≤ 2 ^ 159) :
    StronglyUnforgeable (S.overPermutation digestBytesEquivBitVec R.len R.rd)
      maxRequests (slack + 1) 159 :=
  stronglyUnforgeable_of_romBoundAdv digestBytesEquivBitVec R S (k := 159)
    (by norm_num) (by norm_num) hrom hK hs hV hsmall

/-- The same at 128 bits with the cap `k = 128`. -/
example {slack maxRequests Kg s V : ℕ} (hrom : RomBoundAdv R.cut S 128 slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).generateKeys seed)
      permutationCallCost Kg)
    (hs : ∀ sk r, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).sign sk r)
      permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).verify pk f)
      permutationCallCost V)
    (hsmall : Kg + maxRequests * s + V ≤ 2 ^ 128) :
    StronglyUnforgeable (S.overPermutation digestBytesEquivBitVec R.len R.rd)
      maxRequests (slack + 1) 128 :=
  stronglyUnforgeable_of_romBoundAdv digestBytesEquivBitVec R S (k := 128)
    (by norm_num) (by norm_num) hrom hK hs hV hsmall

/-- The permutation calls of an algorithm over `π` from its hash queries: an algorithm making one
Keccak-256 call on 52 bytes and one SHAKE256 call on 84 bytes read to 300 bytes (three blocks of 136
bytes) makes four permutation calls: one, and one for the input and two more for the blocks after
the first. -/
example (a b : List UInt8) (ha : a.length = 52) (hb : b.length = 84) (k : K)
    (hk : R.len k = 300) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation digestBytesEquivBitVec R.len R.rd)
      (do
        let x ← (liftM ((TwoHashSpec (BitVec 256) R₂ K).query (.inl a)) :
          OracleComp (TwoHashSpec (BitVec 256) R₂ K) (BitVec 256))
        let y ← (liftM ((TwoHashSpec (BitVec 256) R₂ K).query (.inr (b, k))) :
          OracleComp (TwoHashSpec (BitVec 256) R₂ K) R₂)
        pure (x, y))) permutationCallCost 4 := by
  refine simulateQ_twoHashOverPermutation_cost _ _ _ ?_
  refine ((isWeightBound_query (hashPermutationCost R.len) (.inl a)).bind fun _ ↦
    (isWeightBound_query (hashPermutationCost R.len) (.inr (b, k))).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono ?_
  simp [hashPermutationCost, ha, hb, hk]

end Tests
