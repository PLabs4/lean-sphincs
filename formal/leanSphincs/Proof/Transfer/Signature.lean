module

public import leanSphincs.Proof.Transfer.Keccak
public import leanSphincs.Proof.Transfer.Lemmas
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.WriterCost
public import leanSphincs.Proof.Transfer.Lanes
public import leanSphincs.Proof.Transfer.Rerun
public import leanSphincs.Scheme.TwoHashes
public import leanSphincs.Proof.Transfer.TwoOracles

@[expose] public section

/-!
# Signature games in the random-permutation model, with two hash functions

The SUF-CMA game of a hash-based signature scheme with two hashes (`TwoHashSpec`): Keccak-256, its
32 bytes read through a bijection `e₁ : DigestBytes ≃ R₁`, and SHAKE256, each call read to the
length `len k` of its kind `k` (`R : XofReading`: the reading `rd k` of the bytes read, and in the
random-oracle model the cut `cut k` of the oracle's long answer to the bytes read).

* **The ROM game** (`romGame`, `romExperiment`): a seed sampled, keys generated from it, the
  adversary run with the two random oracles and a signing oracle that logs its requests, the forgery
  verified, all hashing through two independent random oracles `List UInt8 → R₁` and
  `List UInt8 → R₂`, a SHAKE256 call of kind `k` getting `cut k` of the second's answer (`hashW`);
  the experiment counts every query of either oracle, cache hits included.
* **The RPM game** (`rpmGameH`, `rpmExperimentH`, `Proof/Transfer/HashOracle.lean`): the same game where the two
  hashes are the two sponges over the random permutation `π`, and the adversary queries `π` and
  `π⁻¹` and the hash oracle (either function, block by block). The statement's game, whose
  adversary queries `π` and `π⁻¹` alone, is this one with each hash call expanded into its
  permutation calls (`Proof/Transfer/PiOnly.lean`).

`rpm_le_romB` (on the bytes of the states): for an RPM adversary `A`, the ROM adversary
`romAdv A` wins the ROM game with probability at least `A`'s RPM probability minus `Q² / 2^509`,
where `Q` bounds the permutation calls of the RPM game (`permCallsB`: a hash of `n` bytes costs
`⌊n / 136⌋ + 1` for either function, SHAKE256 one more per block read after the first, a call of
`π` or `π⁻¹` one), and its experiment makes at most `Q` hash calls. The budget bounds every path of
the game, whatever the answers (`QueryCostAtMost`). `Proof/Transfer/AdvBudget.lean` builds the end bound on it.

The ROM adversary `romAdv A` is `A` with its permutation queries answered by the
indifferentiability simulator of the sponge on tagged inputs, which asks a random oracle with one
136-byte block per point (a Keccak-256 input, or a SHAKE256 input and a block index); that oracle
is the two random oracles of the ROM game: at a block of a SHAKE256 input the block of the second's
answer (completed, past its end, by bytes the adversary samples itself), and at a Keccak-256 input
the first, whose 32 bytes the adversary completes with 104 bytes it samples itself, once per input
(`Transfer.mixed_wide_evalDistEq_narrow`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

/-! ## Two simulations commute -/

section Commute

variable {ι ι₁ ι₂ ι₃ ι₄ : Type} {spec : OracleSpec ι} {spec₁ : OracleSpec ι₁}
  {spec₂ : OracleSpec ι₂} {spec₃ : OracleSpec ι₃} {spec₄ : OracleSpec ι₄} {σ L α : Type}
  [EmptyCollection L] [Append L] [LawfulAppend L]

/-- **A state layer and a writer layer commute.** Simulating with a stateful `f₁` then a writer
`g₁` (then `h₁`) is simulating with a writer `f₂` then a stateful `g₂`, when it is so query by
query. -/
theorem simulateQ_state_writer_comm
    (f₁ : QueryImpl spec (StateT σ (OracleComp spec₁)))
    (g₁ : QueryImpl spec₁ (WriterT L (OracleComp spec₂)))
    (h₁ : QueryImpl spec₂ (OracleComp spec₃))
    (f₂ : QueryImpl spec (WriterT L (OracleComp spec₄)))
    (g₂ : QueryImpl spec₄ (StateT σ (OracleComp spec₃)))
    (hstep : ∀ t s, simulateQ h₁ ((simulateQ g₁ ((f₁ t).run s)).run) =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ g₂ ((f₂ t).run)).run s)
    (oa : OracleComp spec α) (s : σ) :
    simulateQ h₁ ((simulateQ g₁ ((simulateQ f₁ oa).run s)).run) =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ g₂ ((simulateQ f₂ oa).run)).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, WriterT.run_bind', map_bind]
    rw [hstep, bind_map_left]
    refine bind_congr fun z ↦ ?_
    rw [simulateQ_map, ih, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
    rfl

/-- **A state layer and a writer layer commute**, with no further reading: simulating with a
stateful `f₁` then a writer `g₁` is simulating with a writer `f₂` then a stateful `g₂`, when it is
so query by query. -/
theorem simulateQ_state_writer_comm'
    (f₁ : QueryImpl spec (StateT σ (OracleComp spec₁)))
    (g₁ : QueryImpl spec₁ (WriterT L (OracleComp spec₂)))
    (f₂ : QueryImpl spec (WriterT L (OracleComp spec₄)))
    (g₂ : QueryImpl spec₄ (StateT σ (OracleComp spec₂)))
    (hstep : ∀ t s, (simulateQ g₁ ((f₁ t).run s)).run =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ g₂ ((f₂ t).run)).run s)
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ g₁ ((simulateQ f₁ oa).run s)).run =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ g₂ ((simulateQ f₂ oa).run)).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, WriterT.run_bind', map_bind]
    rw [hstep, bind_map_left]
    refine bind_congr fun z ↦ ?_
    rw [ih, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
    rfl

end Commute

/-! ## The games -/

/-- The random oracle of the transfer: one block of 136 bytes per tagged input (a Keccak-256 input,
or a SHAKE256 input and a block index). -/
abbrev KRom := unifSpec + roSpec XofInput RateBytes

/-- The hash interface of the honest parts in the transfer: a hash query is answered by the blocks
it reads. -/
abbrev KHon := unifSpec + roSpec XofInput (List RateBytes)

/-- The two random oracles: Keccak-256 with answers in `R₁`, SHAKE256 with long answers in `R₂`. -/
abbrev RoSpec (R₁ R₂ : Type) := NarrowSpec (List UInt8) (List UInt8) R₁ R₂

/-- Coins and the two random oracles. -/
abbrev World (R₁ R₂ : Type) := unifSpec + RoSpec R₁ R₂

variable {R₁ R₂ K Seed PK SK Req Resp F : Type}

/-- **The scheme's hash calls with the two random oracles**: a Keccak-256 call is a query of the
first, a SHAKE256 call of kind `k` the cut `cut k` of the second's answer (the bytes that the call
reads). -/
def hashW (cut : K → R₂ → R₂) : QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp (World R₁ R₂))
  | .inl m => liftM ((World R₁ R₂).query (.inr (.inl m)))
  | .inr (m, k) => cut k <$> (liftM ((World R₁ R₂).query (.inr (.inr m))) :
      OracleComp (World R₁ R₂) R₂)

/-- The signing oracle: answer a request with the signer, and log it. -/
def signingOracle (cut : K → R₂ → R₂) (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) :=
  QueryImpl.withLogging fun r ↦ simulateQ (hashW cut) (S.sign sk r)

/-- **The ROM game**: sample the seed, generate the keys, run the adversary with the two random
oracles and a logging signing oracle, verify its forgery. -/
noncomputable def romGame (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) : OracleComp (World R₁ R₂) Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ (hashW cut) (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift (World R₁ R₂)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle cut S sk)
      (main pk)).run
  let verified ← simulateQ (hashW cut) (S.verify pk forgery)
  return S.win log forgery && verified

variable [SampleableType R₁] [SampleableType R₂]

/-- The two random oracles with every query counted, of either, cache hits included. -/
noncomputable def countedImpl (R₁ R₂ : Type) [SampleableType R₁] [SampleableType R₂] :=
  (unifFwdImpl (RoSpec R₁ R₂) +
    (randomOracle : QueryImpl (RoSpec R₁ R₂)
      (StateT (QueryCache (RoSpec R₁ R₂)) ProbComp))).withAddCost
    (fun | .inl _ => (0 : Nat) | .inr _ => 1)

/-- **The ROM experiment**: the ROM game with two independent random oracles, Keccak-256's
`List UInt8 → R₁` and SHAKE256's `List UInt8 → R₂`, with its hash calls. -/
noncomputable def romExperiment (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) : ProbComp (Bool × Nat) :=
  (simulateQ (countedImpl R₁ R₂) (romGame cut S main)).run.run' ∅

variable (e₁ : DigestBytes ≃ R₁) {nb n₂ : ℕ} (R : XofReading R₂ K 136 nb n₂)

/-- A block as Keccak-256's answer and 104 more bytes. -/
def wideSplit : RateBytes ≃ R₁ × ExtBytes :=
  RateBytes.splitEquiv.trans (Equiv.prodCongr e₁ (Equiv.refl ExtBytes))

@[simp] theorem wideSplit_apply_fst (w : RateBytes) : (wideSplit e₁ w).1 = e₁ w.digest := rfl

/-! ## The RPM game on byte states

The RPM game with the hash oracle (`rpmGameH`) on lanes, written on byte states (`KSpecB`): the game
the proofs below transfer; `rpmGame_relabel` relates the two. -/

/-- What Keccak-256 reads of the hash's answer: the first 32 bytes of its block, through `e₁`. -/
def keccakRead (blocks : List RateBytes) : R₁ :=
  e₁ (XofAnswer.ofList (.inl []) blocks : RateBytes).digest

/-- What SHAKE256 of kind `k` reads of the hash's answer: the first `len k` bytes of its
`⌊(len k - 1) / 136⌋ + 1` blocks, through `rd k`. -/
def shakeRead (len : K → ℕ) (rd : K → List UInt8 → R₂) (k : K) (blocks : List RateBytes) : R₂ :=
  rd k (readBlocks (len k) (List.ofFn
    (XofAnswer.ofList (.inr ([], (len k - 1) / 136)) blocks :
      Fin ((len k - 1) / 136 + 1) → RateBytes))).toList

/-- The two hashes as the hash oracle on byte states: Keccak-256 the first 32 bytes of the block on
`.inl msg`, read through `e₁`, and SHAKE256 of kind `k` the first `len k` bytes of the blocks on
`.inr (msg, (len k - 1) / 136)`, read through `rd k`. -/
def hashKB (len : K → ℕ) (rd : K → List UInt8 → R₂) :
    QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp KSpecB)
  | .inl m => keccakRead e₁ <$>
      (liftM (KSpecB.query (.inr (.inl (.inl m)))) : OracleComp KSpecB (List RateBytes))
  | .inr (m, k) => shakeRead len rd k <$>
      (liftM (KSpecB.query (.inr (.inl (.inr (m, (len k - 1) / 136))))) :
        OracleComp KSpecB (List RateBytes))

/-- The signing oracle on byte states. -/
def signingOracleKB (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) :=
  QueryImpl.withLogging fun r ↦ simulateQ (hashKB e₁ len rd) (S.sign sk r)

/-- The RPM game on byte states. -/
noncomputable def rpmGameB (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) : OracleComp KSpecB Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ (hashKB e₁ len rd) (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
      signingOracleKB e₁ len rd S sk) (main pk)).run
  let verified ← simulateQ (hashKB e₁ len rd) (S.verify pk forgery)
  return S.win log forgery && verified

/-- The RPM experiment on byte states. -/
noncomputable def rpmExperimentB (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) : ProbComp Bool :=
  runKB (rpmGameB e₁ len rd S main)

/-- The permutation calls are the cost of the transfer. -/
theorem permCallsB_eq : permCallsB = queryCost (Dg := RateBytes) (St := KState) xofPadding := by
  funext t
  rcases t with n | m | q
  · rfl
  · exact (xofPad_length m).symm
  · rfl

/-! ## The mixed game

The game whose honest parties query the two hashes and whose adversary also queries the transfer's
random oracle, one block per point (`Transfer.MixedSpec`). Read in the transfer's
random-oracle model (`toK`) it is the ideal world of the RPM game; read in the two-oracle model
(`toN`) it is the ROM game. -/

/-- Coins, the two hashes, and the transfer's random oracle. -/
abbrev Mixed (R₁ R₂ K : Type) := MixedSpec (List UInt8) (List UInt8) R₁ R₂ K 136

/-- The two hashes among the mixed oracles. -/
def hashM : QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp (Mixed R₁ R₂ K)) :=
  fun t ↦ liftM ((Mixed R₁ R₂ K).query (.inr (.inl t)))

/-- The signing oracle of the mixed game. -/
def signingOracleM (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂ K))) :=
  QueryImpl.withLogging fun r ↦ simulateQ hashM (S.sign sk r)

/-- **The mixed game**: the ROM game against an adversary that also queries the transfer's random
oracle. -/
noncomputable def mixedGame (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (Mixed R₁ R₂ K + (Req →ₒ Resp)) F) :
    OracleComp (Mixed R₁ R₂ K) Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ hashM (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift (Mixed R₁ R₂ K)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂ K))) + signingOracleM S sk)
      (main pk)).run
  let verified ← simulateQ hashM (S.verify pk forgery)
  return S.win log forgery && verified

/-- The mixed oracles read in the transfer's random-oracle model: Keccak-256 the first 32 bytes of
the oracle's block at `.inl msg`, read through `e₁`, and SHAKE256 of kind `k` the first `len k`
bytes of its blocks at `.inr (msg, 0)`, `.inr (msg, 1)`, …, read through `rd k`. -/
abbrev toK : QueryImpl (Mixed R₁ R₂ K) (OracleComp KRom) := mixedToWide (wideSplit e₁) R

/-- The two hashes as hash queries of the transfer's honest parts. -/
def hashO (len : K → ℕ) (rd : K → List UInt8 → R₂) :
    QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp KHon)
  | .inl m => keccakRead e₁ <$>
      (liftM (KHon.query (.inr (.inl m))) : OracleComp KHon (List RateBytes))
  | .inr (m, k) => shakeRead len rd k <$>
      (liftM (KHon.query (.inr (.inr (m, (len k - 1) / 136)))) :
        OracleComp KHon (List RateBytes))

/-- The transfer's oracles among the mixed ones. -/
def ofK : QueryImpl KRom (OracleComp (Mixed R₁ R₂ K))
  | .inl n => liftM ((Mixed R₁ R₂ K).query (.inl n))
  | .inr m => liftM ((Mixed R₁ R₂ K).query (.inr (.inr m)))

/-- The transfer's oracles among the mixed ones, with signing requests. -/
def ofKS : QueryImpl KRom (OracleComp (Mixed R₁ R₂ K + (Req →ₒ Resp)))
  | .inl n => liftM ((Mixed R₁ R₂ K + (Req →ₒ Resp)).query (.inl (.inl n)))
  | .inr m => liftM ((Mixed R₁ R₂ K + (Req →ₒ Resp)).query (.inl (.inr (.inr m))))

/-- The RPM adversary's oracles from the mixed ones: its coins, the hash, `π` and `π⁻¹` as in the
ideal world of indifferentiability (the hash the transfer's random oracle, the permutation answered
by the simulator), its signing requests forwarded. -/
noncomputable def simAdvM :
    QueryImpl (KSpecB + (Req →ₒ Resp))
      (StateT (SimState RateBytes KRest KCap) (OracleComp (Mixed R₁ R₂ K + (Req →ₒ Resp))))
  | .inl t => StateT.mk fun σ ↦ simulateQ ofKS ((idealImpl xofPadding t).run σ)
  | .inr r => StateT.mk fun σ ↦ (fun u ↦ (u, σ)) <$>
      (liftM ((Mixed R₁ R₂ K + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ Resp)

/-- **The mixed adversary of an RPM adversary**: its permutation queries answered by the simulator,
from its initial state. -/
noncomputable def mixedAdv (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (pk : PK) :
    OracleComp (Mixed R₁ R₂ K + (Req →ₒ Resp)) F :=
  (simulateQ simAdvM (main pk)).run' (SimState.init KState.zero)

theorem simulateQ_toK_ofK {β : Type} (X : OracleComp KRom β) :
    simulateQ (toK e₁ R) (simulateQ (ofK (R₁ := R₁) (R₂ := R₂) (K := K)) X) = X := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' X]
  congr 1
  funext t
  rcases t with n | m
  · simp [ofK, mixedToWide]
  · simp [ofK, mixedToWide, hq_eq]

/-- The hash of the RPM game is that of the transfer's honest parts, lifted. -/
theorem simulateQ_hashKB (len : K → ℕ) (rd : K → List UInt8 → R₂) {β : Type}
    (X : OracleComp (TwoHashSpec R₁ R₂ K) β) :
    simulateQ (hashKB e₁ len rd) X =
      liftH (E := KRest) (C := KCap) (simulateQ (hashO e₁ len rd) X) := by
  rw [liftH, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with m | ⟨m, k⟩
  · simp [hashKB, hashO, hEmbed]
  · simp [hashKB, hashO, hEmbed]

/-! ### The honest reads in the transfer's random-oracle model -/

/-- A list read back by index is itself. -/
theorem ofFn_getD_eq {α : Type} (l : List α) (d : α) {n : ℕ} (h : l.length = n) :
    List.ofFn (fun j : Fin n ↦ l.getD j.val d) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [List.getD_eq_getElem?_getD]

/-- The first bytes of a list, read by index. -/
theorem ofFn_getD_eq_take {α : Type} (l : List α) (d : α) {n : ℕ} (h : n ≤ l.length) :
    List.ofFn (fun j : Fin n ↦ l.getD j.val d) = l.take n := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 ↦ ?_
  have hi : i < n := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)]

/-- The bytes of a list of blocks. -/
theorem length_flatMap_rateBytes (ws : List RateBytes) :
    (ws.flatMap Vector.toList).length = 136 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.flatMap_cons, ih]; omega

/-- On the blocks that a call reads, the reading of the hash's answer is the reading of the first
`len k` bytes. -/
theorem shakeRead_eq (len : K → ℕ) (rd : K → List UInt8 → R₂) (k : K) (ws : List RateBytes)
    (h : ws.length = (len k - 1) / 136 + 1) :
    shakeRead len rd k ws = rd k ((ws.flatMap Vector.toList).take (len k)) := by
  have h1 : List.ofFn (XofAnswer.ofList (.inr ([], (len k - 1) / 136)) ws :
      Fin ((len k - 1) / 136 + 1) → RateBytes) = ws := ofFn_getD_eq ws _ h
  have h2 : len k ≤ (ws.flatMap Vector.toList).length := by
    rw [length_flatMap_rateBytes, h]
    omega
  rw [shakeRead, h1, readBlocks, Vector.toList_ofFn, ofFn_getD_eq_take _ _ h2]

/-- A map after a `mapM` only reads lists of the length of the list mapped. -/
theorem map_mapM_congr {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (g : α → m β) : ∀ (l : List α) (f f' : List β → γ),
      (∀ ws : List β, ws.length = l.length → f ws = f' ws) → f <$> l.mapM g = f' <$> l.mapM g
  | [], f, f', h => by simp [h [] rfl]
  | a :: l, f, f', h => by
    simp only [List.mapM_cons, map_bind, map_pure]
    refine bind_congr fun b ↦ ?_
    have := map_mapM_congr g l (fun ws ↦ f (b :: ws)) (fun ws ↦ f' (b :: ws))
      (fun ws hws ↦ h (b :: ws) (by simp [hws]))
    simpa [map_eq_bind_pure_comp] using this

/-- The scheme's hash calls read in the transfer's random-oracle model: through the mixed oracles,
or as the honest parts' hash queries with one random-oracle query per block. -/
theorem toK_hashM_eq (t : (TwoHashSpec R₁ R₂ K).Domain) :
    toK e₁ R (.inr (.inl t)) = romH xofPadding (hashO e₁ R.len R.rd t) := by
  rcases t with m | ⟨m, k⟩
  · simp only [mixedToWide, hashO, romH, simulateQ_map, simulateQ_spec_query, outsImpl,
      roOuts, xofPadding, xofOuts, roAll_cons, roAll_nil, map_pure, bind_pure_comp,
      wideSplit_apply_fst]
    rw [Functor.map_map]
    rfl
  · simp only [mixedToWide, hashO, romH, simulateQ_map, simulateQ_spec_query, outsImpl,
      roOuts, xofPadding, xofOuts, roAll, List.mapM_map]
    refine (map_mapM_congr _ _ _ _ fun ws hws ↦ ?_).symm
    exact shakeRead_eq R.len R.rd k ws (by simpa using hws)

/-- The hash of the mixed game, read in the transfer's ROM. -/
theorem simulateQ_toK_hashM {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂ K) β) :
    simulateQ (toK e₁ R) (simulateQ hashM X) =
      romH xofPadding (simulateQ (hashO e₁ R.len R.rd) X) := by
  rw [romH, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  simp only [QueryImpl.apply_compose, hashM, simulateQ_spec_query]
  exact toK_hashM_eq e₁ R t

/-- A query lifted into a writer writes nothing. -/
theorem run_liftM_query_writer {ι : Type} {spec : OracleSpec ι} {L : Type} [EmptyCollection L]
    [Append L] (t : spec.Domain) :
    (liftM (spec.query t) : WriterT L (OracleComp spec) _).run =
      (·, ∅) <$> (liftM (spec.query t) : OracleComp spec _) := rfl

/-- A simulation whose every step writes nothing writes nothing. -/
theorem run_simulateQ_writer_of_run {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {L β : Type} [EmptyCollection L] [Append L] [LawfulAppend L]
    (impl : QueryImpl spec (WriterT L (OracleComp spec'))) (j : QueryImpl spec (OracleComp spec'))
    (h : ∀ t, (impl t).run = (·, ∅) <$> j t) (X : OracleComp spec β) :
    (simulateQ impl X).run = (·, ∅) <$> simulateQ j X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, WriterT.run_bind', h, ih, bind_map_left, map_bind,
      Functor.map_map]
    simp

/-- A computation of the scheme's oracles run as a writer that logs nothing. -/
theorem run_simulateQ_ofLift_writer {ι : Type} {spec : OracleSpec ι} {L β : Type}
    [EmptyCollection L] [Append L] [LawfulAppend L] (X : OracleComp spec β) :
    (simulateQ (QueryImpl.ofLift spec (WriterT L (OracleComp spec))) X).run = (·, ∅) <$> X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, WriterT.run_bind', QueryImpl.ofLift_apply]
    have : (liftM (spec.query t) : WriterT L (OracleComp spec) _).run =
        (·, ∅) <$> (liftM (spec.query t) : OracleComp spec _) := rfl
    simp [this, ih, map_bind]

/-- **The mixed adversary against the mixed game's signing oracle is the simulated RPM adversary
with the signer**: the mixed game's middle phase, read in the transfer's random-oracle model, is the
ideal world of the RPM game's middle phase. -/
theorem toK_middle (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (sk : SK) {α : Type}
    (oa : OracleComp (KSpecB + (Req →ₒ Resp)) α) (σ : SimState RateBytes KRest KCap) :
    simulateQ (toK e₁ R) ((simulateQ (QueryImpl.ofLift (Mixed R₁ R₂ K)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂ K))) + signingOracleM S sk)
        ((simulateQ simAdvM oa).run σ)).run) =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ (idealImpl xofPadding)
        ((simulateQ (QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
          signingOracleKB e₁ R.len R.rd S sk) oa).run)).run σ := by
  refine simulateQ_state_writer_comm _ _ _ _ _ (fun t s ↦ ?_) oa σ
  rcases t with t | r
  · have h1 : (simAdvM (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) (.inl t)).run s =
        simulateQ ofKS ((idealImpl xofPadding t).run s) := rfl
    have h3 : ∀ u, (((QueryImpl.ofLift (Mixed R₁ R₂ K)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂ K))) + signingOracleM S sk) ∘ₛ
          ofKS) u).run = (·, ∅) <$> ofK u := by
      intro u
      rcases u with n | m
      · rfl
      · rfl
    have h2 : ((QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
        signingOracleKB e₁ R.len R.rd S sk) (.inl t)).run =
          (·, ∅) <$> (liftM (KSpecB.query t) : OracleComp KSpecB _) := rfl
    rw [h1, ← QueryImpl.simulateQ_compose, run_simulateQ_writer_of_run _ _ h3, simulateQ_map,
      simulateQ_toK_ofK, h2, simulateQ_map, StateT.run_map, Functor.map_map,
      simulateQ_spec_query]
    rfl
  · have h1 : (simAdvM (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) (.inr r)).run s =
        (fun u ↦ (u, s)) <$>
          (liftM ((Mixed R₁ R₂ K + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ Resp) := rfl
    have h2 : ((QueryImpl.ofLift (Mixed R₁ R₂ K)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂ K))) + signingOracleM S sk)
          (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$> simulateQ hashM (S.sign sk r) := by
      simp [signingOracleM]
    have h3 : ((QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
        signingOracleKB e₁ R.len R.rd S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
          simulateQ (hashKB e₁ R.len R.rd) (S.sign sk r) := by
      simp [signingOracleKB]
    rw [h1, simulateQ_map, simulateQ_spec_query, WriterT.run_map', h2, h3, simulateQ_map,
      simulateQ_map, simulateQ_map, simulateQ_toK_hashM, simulateQ_hashKB, StateT.run_map,
      run_idealImpl_liftH, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl

/-! ## The games in the shape of the transfer -/

/-- The honest part before the adversary: the seed and the keys, hashing through the transfer's
hash queries. -/
noncomputable def preR (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) : OracleComp KHon (PK × SK) := do
  let seed ← liftM S.sample
  simulateQ (hashO e₁ len rd) (S.keygen seed)

/-- The adversary of the transfer: the RPM adversary with the signing oracle. -/
noncomputable def advK (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (x : PK × SK) :
    OracleComp KSpecB (F × QueryLog (Req →ₒ Resp)) :=
  (simulateQ (QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
    signingOracleKB e₁ len rd S x.2) (main x.1)).run

/-- The honest part after the adversary: verify the forgery, hashing through the transfer's hash
queries. -/
noncomputable def postR (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (x : PK × SK)
    (a : F × QueryLog (Req →ₒ Resp)) : OracleComp KHon Bool := do
  let verified ← simulateQ (hashO e₁ len rd) (S.verify x.1 a.1)
  return S.win a.2 a.1 && verified

/-- A coin computation, lifted. -/
theorem liftH_liftM {β : Type} (p : ProbComp β) :
    liftH (E := KRest) (C := KCap) (liftM p : OracleComp KHon β) =
      (liftM p : OracleComp KSpecB β) := by
  change simulateQ hEmbed (OracleComp.liftComp p _) = OracleComp.liftComp p _
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply hEmbed (fun n ↦ hEmbed (.inl n))
    (fun _ ↦ rfl), OracleComp.liftComp_def]
  rfl

/-- A coin computation, read in the transfer's random-oracle model. -/
theorem romH_liftM {β : Type} (p : ProbComp β) :
    romH xofPadding (liftM p : OracleComp KHon β) = (liftM p : OracleComp KRom β) := by
  change simulateQ (outsImpl xofPadding) (OracleComp.liftComp p _) = OracleComp.liftComp p _
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (outsImpl xofPadding)
    (fun n ↦ outsImpl xofPadding (.inl n)) (fun _ ↦ rfl), OracleComp.liftComp_def]
  rfl

/-- **The RPM game has the transfer's shape.** -/
theorem rpmGameB_eq (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) :
    rpmGameB e₁ len rd S main =
      Transfer.rpmGame (preR e₁ len rd S) (advK e₁ len rd S main) (postR e₁ len rd S) := by
  have h1 := liftH_liftM S.sample
  have h2 := simulateQ_hashKB e₁ len rd (β := Bool)
  have h3 := simulateQ_hashKB e₁ len rd (β := PK × SK)
  simp only [liftH] at h1 h2 h3
  simp only [rpmGameB, Transfer.rpmGame, preR, postR, advK, liftH, simulateQ_bind, bind_assoc,
    h1, ← h2, ← h3, simulateQ_pure]

/-- Coins, read in the transfer's ROM. -/
theorem simulateQ_toK_liftM_probComp {β : Type} (p : ProbComp β) :
    simulateQ (toK e₁ R) (liftM p : OracleComp (Mixed R₁ R₂ K) β) =
      (liftM p : OracleComp KRom β) := by
  change simulateQ (toK e₁ R) (OracleComp.liftComp p _) = OracleComp.liftComp p _
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (toK e₁ R) (fun n ↦ toK e₁ R (.inl n))
    (fun _ ↦ rfl), OracleComp.liftComp_def]
  rfl

/-- **The mixed game against the mixed adversary is the ideal world of the RPM game**: read in the
transfer's ROM, it is the transfer's ROM game against `advS` of the RPM adversary with the
signer. -/
theorem simulateQ_toK_mixedGame (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) :
    simulateQ (toK e₁ R) (mixedGame S (mixedAdv main)) =
      romH xofPadding (preR e₁ R.len R.rd S) >>= fun x ↦
        advS xofPadding KState.zero (advK e₁ R.len R.rd S main x) >>= fun a ↦
          romH xofPadding (postR e₁ R.len R.rd S x a) := by
  have hpre : romH xofPadding (preR e₁ R.len R.rd S) =
      (liftM S.sample : OracleComp KRom Seed) >>= fun seed ↦
        simulateQ (toK e₁ R) (simulateQ hashM (S.keygen seed)) := by
    rw [preR, romH, simulateQ_bind]
    rw [show simulateQ (outsImpl xofPadding) (liftM S.sample : OracleComp KHon Seed) =
      (liftM S.sample : OracleComp KRom Seed) from romH_liftM S.sample]
    refine bind_congr fun seed ↦ ?_
    rw [simulateQ_toK_hashM, romH]
  have hpost : ∀ (x : PK × SK) (a : F × QueryLog (Req →ₒ Resp)),
      romH xofPadding (postR e₁ R.len R.rd S x a) =
        simulateQ (toK e₁ R) (simulateQ hashM (S.verify x.1 a.1)) >>= fun verified ↦
          pure (S.win a.2 a.1 && verified) := by
    intro x a
    rw [postR, romH, simulateQ_bind, simulateQ_toK_hashM, romH]
    simp
  rw [hpre]
  simp only [hpost, mixedGame, advK, advS, mixedAdv, simulateQ_bind, bind_assoc,
    simulateQ_toK_liftM_probComp, simulateQ_pure, StateT.run'_eq,
    simulateQ_map, WriterT.run_map']
  refine bind_congr fun seed ↦ bind_congr fun x ↦ ?_
  rw [toK_middle, Functor.map_map]
  rfl

/-! ## The ROM adversary

The mixed oracles read in the two-oracle model (`Transfer.mixedToNarrow`): the two hashes as they
are, the transfer's random oracle at a block of a SHAKE256 input the block of the second's answer,
and at a Keccak-256 input the first's answer completed by 104 bytes from a table in the state. -/

/-- The mixed oracles read in the two-oracle model. -/
noncomputable abbrev toN : QueryImpl (Mixed R₁ R₂ K) (StateT (Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂)
    (OracleComp (World R₁ R₂))) := mixedToNarrow (wideSplit e₁) R

/-- The mixed adversary's oracles read in the two-oracle model, its signing requests forwarded. -/
noncomputable def toNS : QueryImpl (Mixed R₁ R₂ K + (Req →ₒ Resp))
    (StateT (Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂)
      (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
  | .inl t => StateT.mk fun c ↦
      simulateQ (fun u ↦ liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
        QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp)))) ((toN e₁ R t).run c)
  | .inr r => StateT.mk fun c ↦ (fun u ↦ (u, c)) <$>
      (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ Resp)

/-- **The ROM adversary of an RPM adversary**: its permutation queries answered by the
indifferentiability simulator, whose queries of the block oracle are answered with the two random
oracles: at a block of a SHAKE256 input by the second, at a Keccak-256 input by the first,
completed by 104 bytes it samples itself, once per input. -/
noncomputable def romAdv (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (pk : PK) :
    OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F :=
  (simulateQ (toNS e₁ R) (mixedAdv main pk)).run' ∅

/-- **The honest hashing keeps the adversary's tables**: the mixed game's hashing, read in the
two-oracle model, is the scheme's hashing with the two random oracles. -/
theorem run_toN_hashM {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂ K) β)
    (c : Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂) :
    (simulateQ (toN e₁ R) (simulateQ hashM X)).run c = (·, c) <$> simulateQ (hashW R.cut) X := by
  induction X using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with m | ⟨m, k'⟩
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, hashM, hashW, mixedToNarrow, StateT.run_mk,
        bind_map_left, ih, map_bind]
      rfl
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, hashM, hashW, mixedToNarrow, StateT.run_mk,
        bind_map_left, ih, map_bind]
      rfl

/-- Coins keep the adversary's tables. -/
theorem run_toN_liftM_probComp {β : Type} (p : ProbComp β)
    (c : Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂) :
    (simulateQ (toN e₁ R) (liftM p : OracleComp (Mixed R₁ R₂ K) β)).run c =
      (·, c) <$> (liftM p : OracleComp (World R₁ R₂) β) := by
  change (simulateQ (toN e₁ R) (OracleComp.liftComp p _)).run c = (·, c) <$> OracleComp.liftComp p _
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_bind, OracleComp.liftComp_query,
      OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change (simulateQ (toN e₁ R) (liftM ((Mixed R₁ R₂ K).query (.inl n)) >>= fun u ↦
      OracleComp.liftComp (k u) _)).run c = (·, c) <$> (liftM ((World R₁ R₂).query (.inl n)) >>=
        fun u ↦ OracleComp.liftComp (k u) _)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mixedToNarrow, StateT.run_mk,
      bind_map_left, ih, map_bind]
    rfl

/-- The mixed game's middle phase, read in the two-oracle model, is the ROM game's against the
adversary that reads its own queries so. -/
theorem toN_middle (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (sk : SK) {α : Type}
    (oa : OracleComp (Mixed R₁ R₂ K + (Req →ₒ Resp)) α)
    (c : Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂) :
    (simulateQ (QueryImpl.ofLift (World R₁ R₂)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle R.cut S sk)
        ((simulateQ (toNS e₁ R) oa).run c)).run =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ (toN e₁ R)
        ((simulateQ (QueryImpl.ofLift (Mixed R₁ R₂ K)
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂ K))) + signingOracleM S sk)
            oa).run)).run c := by
  refine simulateQ_state_writer_comm' _ _ _ _ (fun t s ↦ ?_) oa c
  rcases t with t | r
  · have h1 : (toNS (Req := Req) (Resp := Resp) e₁ R (.inl t)).run s =
        simulateQ (fun u ↦ liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
          QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
            ((toN e₁ R t).run s) := rfl
    have h5 : (QueryImpl.ofLift (World R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle R.cut S sk) ∘ₛ
          (fun u ↦ liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
            QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp)))) =
        QueryImpl.ofLift (World R₁ R₂)
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) := by
      funext u
      simp only [QueryImpl.apply_compose, simulateQ_spec_query]
      rfl
    have h2 : ((QueryImpl.ofLift (Mixed R₁ R₂ K)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂ K))) + signingOracleM S sk)
          (.inl t)).run =
            (·, ∅) <$> (liftM ((Mixed R₁ R₂ K).query t) : OracleComp (Mixed R₁ R₂ K) _) :=
      rfl
    rw [h1, ← QueryImpl.simulateQ_compose, h5, run_simulateQ_ofLift_writer, h2, simulateQ_map,
      simulateQ_spec_query, StateT.run_map, Functor.map_map]
    rfl
  · have h1 : (toNS (Req := Req) (Resp := Resp) e₁ R (.inr r)).run s =
        (fun u ↦ (u, s)) <$>
          (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ Resp) := rfl
    have h2 : ((QueryImpl.ofLift (World R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle R.cut S sk)
          (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$> simulateQ (hashW R.cut) (S.sign sk r) := by
      simp [signingOracle]
    have h3 : ((QueryImpl.ofLift (Mixed R₁ R₂ K)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂ K))) + signingOracleM S sk)
          (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$> simulateQ hashM (S.sign sk r) := by
      simp [signingOracleM]
    rw [h1, simulateQ_map, simulateQ_spec_query, WriterT.run_map', h2, h3, simulateQ_map,
      StateT.run_map, run_toN_hashM, Functor.map_map, Functor.map_map,
      Functor.map_map]
    rfl

/-- **The mixed game, read in the two-oracle model, is the ROM game** against the adversary that
reads its own queries so. -/
theorem run'_toN_mixedGame (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (adv : PK → OracleComp (Mixed R₁ R₂ K + (Req →ₒ Resp)) F) :
    (simulateQ (toN e₁ R) (mixedGame S adv)).run' ∅ =
      romGame R.cut S fun pk ↦ (simulateQ (toNS e₁ R) (adv pk)).run' ∅ := by
  simp only [mixedGame, romGame, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    run_toN_liftM_probComp, run_toN_hashM, bind_map_left, map_bind,
    simulateQ_map, WriterT.run_map', simulateQ_pure, StateT.run_pure, map_pure, toN_middle]
  rfl

/-! ## Hash calls -/

/-- Queries of the two random oracles, one each. -/
def hashCalls : ℕ ⊕ (List UInt8 ⊕ List UInt8) → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem narrowCalls_eq : narrowCalls (X := List UInt8) (Y := List UInt8) = hashCalls := by
  funext t
  rcases t with _ | _ <;> rfl

/-- Queries of the transfer's random oracle, one each. -/
def romCalls : KRom.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem wideCalls_eq : wideCalls (X := List UInt8) (Y := List UInt8) = romCalls := by
  funext t
  rcases t with _ | _ <;> rfl

/-- Coins make no hash call. -/
theorem isWeightBound_liftM_probComp_krom {β : Type} (p : ProbComp β) :
    QueryCostAtMost (liftM p : OracleComp KRom β) romCalls 0 :=
  isWeightBound_liftM_probComp romCalls (fun _ ↦ rfl) p

/-- Reading the random oracle at a list of points makes one call per point. -/
theorem isWeightBound_roAll (ms : List XofInput) :
    QueryCostAtMost (roAll (Dg := RateBytes) ms) romCalls ms.length := by
  induction ms with
  | nil => rw [roAll_nil]; exact isWeightBound_pure _ _ 0
  | cons m ms ih =>
    rw [roAll_cons, List.length_cons, Nat.add_comm]
    have hm : QueryCostAtMost (hq (hs := roSpec XofInput RateBytes) m) romCalls 1 :=
      isWeightBound_query romCalls (.inr m)
    refine QueryCostAtMost.bind hm fun d ↦ ?_
    simpa using QueryCostAtMost.bind ih fun ds ↦ isWeightBound_pure _ _ 0

/-- **Each step of the ideal world makes at most as many calls of the random oracle as the step
makes permutation calls**: one per block read for a hash, at most one for `π` or `π⁻¹`, none for a
coin. -/
theorem isWeightBound_idealImpl (t : KSpecB.Domain) (s : SimState RateBytes KRest KCap) :
    QueryCostAtMost ((idealImpl xofPadding t).run s) romCalls (permCallsB t) := by
  have hu : QueryCostAtMost (liftM ($ᵗ KState) : OracleComp KRom KState) romCalls 0 :=
    isWeightBound_liftM_probComp_krom _
  rcases t with n | m | q
  · simp only [idealImpl, StateT.run_monadLift, monadLift_self]
    exact (isWeightBound_liftM_probComp_krom _).bind fun _ ↦ isWeightBound_pure _ _ 0
  · simp only [idealImpl, StateT.run_monadLift, monadLift_self, roOuts]
    exact ((isWeightBound_roAll _).mono (xofOuts_length_le m)).bind fun _ ↦
      isWeightBound_pure _ _ 0
  · cases q with
    | forward x =>
      simp only [idealImpl, simulator, StateT.run_mk]
      split
      · trivial
      · split
        · refine (QueryCostAtMost.bind (b := 0) ?_ fun _ ↦ isWeightBound_pure _ _ 0)
          unfold rootedAnswer
          split
          · exact ((isWeightBound_query romCalls (.inr _)).bind fun _ ↦
              (isWeightBound_liftM_probComp_krom _).bind fun _ ↦ isWeightBound_pure _ _ 0)
          · exact (isWeightBound_liftM_probComp_krom _).mono (Nat.zero_le _)
        · exact (hu.bind fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.zero_le _)
    | inverse y =>
      simp only [idealImpl, simulator, StateT.run_mk]
      split
      · trivial
      · exact (hu.bind fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.zero_le _)

/-- **The counted hash calls of a run are at most its bound.** -/
theorem count_le_of_isWeightBound {β : Type} {Y : OracleComp (World R₁ R₂) β} {Q : ℕ}
    (h : QueryCostAtMost Y hashCalls Q) (c : (RoSpec R₁ R₂).QueryCache) :
    ∀ z ∈ support ((simulateQ (countedImpl R₁ R₂) Y).run.run c),
      Multiplicative.toAdd z.1.2 ≤ Q := by
  induction Y using OracleComp.inductionOn generalizing Q c with
  | pure a =>
    intro z hz
    simp at hz
    subst hz
    exact Nat.zero_le _
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, WriterT.run_bind, StateT.run_bind] at hz
    simp only [countedImpl, QueryImpl.withAddCost_apply] at hz
    simp at hz
    obtain ⟨a, b, -, a1, a2, b1, h2, rfl⟩ := hz
    have h3 := ih a (h.2 a) b ((a1, Multiplicative.ofAdd a2), b1) (by simpa [countedImpl] using h2)
    have h4 := h.1
    rcases t with n | m
    · change 0 + a2 ≤ Q
      change a2 ≤ Q - 0 at h3
      omega
    · change 1 + a2 ≤ Q
      simp only [hashCalls] at h3 h4
      change a2 ≤ Q - 1 at h3
      omega

/-! ## The transfer of the game -/

/-- The ideal world of a game of the transfer's shape is its ROM game against `advS`. -/
theorem run'_idealImpl_rpmGame {β γ δ : Type} (pre : OracleComp KHon β)
    (A : β → OracleComp KSpecB γ) (post : β → γ → OracleComp KHon δ) :
    (simulateQ (idealImpl xofPadding) (Transfer.rpmGame pre A post)).run'
        (SimState.init KState.zero) =
      romH xofPadding pre >>= fun x ↦ advS xofPadding KState.zero (A x) >>= fun a ↦
        romH xofPadding (post x a) := by
  simp only [Transfer.rpmGame, advS, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    run_idealImpl_liftH, bind_map_left, map_bind, Functor.map_map]
  refine bind_congr fun x ↦ ?_
  simp

theorem fst_map_run_withAddCost {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) (c : spec.Domain → ℕ) {β : Type}
    (oa : OracleComp spec β) :
    Prod.fst <$> (simulateQ (impl.withAddCost c) oa).run = simulateQ impl oa :=
  QueryImpl.fst_map_run_withCost impl _ oa

/-- The ROM experiment's success, its counter dropped. -/
theorem prob_romExperiment (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) :
    Pr{let r ← romExperiment cut S main}[r.1 = true] =
      Pr{let b ← (simulateQ (RoSpec R₁ R₂).romImpl (romGame cut S main)).run' ∅}[b = true] := by
  have h2 : Prod.fst <$> romExperiment cut S main =
      (simulateQ (RoSpec R₁ R₂).romImpl (romGame cut S main)).run' ∅ := by
    have h : Prod.fst <$> (simulateQ (countedImpl R₁ R₂) (romGame cut S main)).run =
        simulateQ (RoSpec R₁ R₂).romImpl (romGame cut S main) := fst_map_run_withAddCost _ _ _
    rw [StateT.run'_eq, ← h, StateT.run_map, romExperiment, StateT.run'_eq, Functor.map_map]
    exact Functor.map_map _ _ _
  rw [← h2, prEvent_map]

/-- **The ROM game against the ROM adversary is the ideal world of the RPM game**, in
distribution: the transfer's random oracle on tagged inputs, one block per point, is the two
random oracles of the ROM game. -/
theorem romRun_evalDistEq_romGame (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) :
    romRun (romH xofPadding (preR e₁ R.len R.rd S) >>= fun x ↦
        advS xofPadding KState.zero (advK e₁ R.len R.rd S main x) >>=
          fun a ↦ romH xofPadding (postR e₁ R.len R.rd S x a)) =ᵈ
      (simulateQ (RoSpec R₁ R₂).romImpl (romGame R.cut S (romAdv e₁ R main))).run' ∅ := by
  have h := mixed_wide_evalDistEq_narrow (wideSplit e₁) R (mixedGame S (mixedAdv main))
  rw [simulateQ_toK_mixedGame, run'_toN_mixedGame] at h
  exact h

/-- **The RPM game against the ROM game.** For an RPM adversary whose game makes at most `Q`
permutation calls on every path (`permCallsB`: a hash of `n` bytes costs `⌊n / 136⌋ + 1` for either
function, SHAKE256 one more per block read after the first), the ROM adversary `romAdv e₁ R main`
wins the ROM game, whose two hashes are two independent random oracles, with probability at least
the RPM one minus `Q² / 2^509`, and its ROM experiment makes at most `Q` hash calls on every
outcome. -/
theorem rpm_le_romB (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (rpmGameB e₁ R.len R.rd S main) permCallsB Q) :
    Pr{let b ← rpmExperimentB e₁ R.len R.rd S main}[b = true] ≤
        Pr{let r ← romExperiment R.cut S (romAdv e₁ R main)}[r.1 = true] +
          (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      ∀ r ∈ support (romExperiment R.cut S (romAdv e₁ R main)), r.2 ≤ Q := by
  have hQ' := hQ
  rw [rpmGameB_eq, permCallsB_eq] at hQ
  rw [rpmGameB_eq] at hQ'
  constructor
  · obtain ⟨h1, -⟩ := xof_transfer (preR e₁ R.len R.rd S) (advK e₁ R.len R.rd S main)
      (postR e₁ R.len R.rd S) Q hQ (· = true)
    rw [rpmExperimentB, rpmGameB_eq, prob_romExperiment,
      ← (romRun_evalDistEq_romGame e₁ R S main).prEvent_eq]
    exact h1
  · have h1 : QueryCostAtMost (simulateQ (toK e₁ R) (mixedGame S (mixedAdv main))) romCalls Q := by
      rw [simulateQ_toK_mixedGame, ← run'_idealImpl_rpmGame, StateT.run'_eq]
      exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ isWeightBound_idealImpl hQ' _)
    have h2 : QueryCostAtMost (romGame R.cut S (romAdv e₁ R main)) hashCalls Q := by
      rw [← wideCalls_eq] at h1
      have h := isWeightBound_narrow_of_wide (wideSplit e₁) R h1 ∅
      rw [narrowCalls_eq] at h
      have h' := isWeightBound_map Prod.fst h
      rwa [← StateT.run'_eq, run'_toN_mixedGame] at h'
    have h3 := count_le_of_isWeightBound h2 ∅
    intro r hr
    rw [romExperiment, StateT.run'_eq] at hr
    erw [support_map] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    exact h3 z hz

/-! ## The RPM game with the hash oracle, on lanes

The game (`rpmGameH`) queries `π` and `π⁻¹` on lane states; read on byte states
(`Transfer.relabel`) it is the game above against the adversary with its permutation queries read
on bytes (`rpmGame_relabel`), with the same distribution (`Transfer.runK_relabel`) and the same
calls (`Transfer.isWeightBound_relabel'`). -/

/-- The adversary's oracles read on byte states: its permutation queries through `relabel`,
its signing requests as they are. -/
def relabelS : QueryImpl (KSpecH + (Req →ₒ Resp)) (OracleComp (KSpecB + (Req →ₒ Resp)))
  | .inl t => simulateQ (fun u ↦ liftM ((KSpecB + (Req →ₒ Resp)).query (.inl u)) :
      QueryImpl KSpecB (OracleComp (KSpecB + (Req →ₒ Resp)))) (relabel t)
  | .inr r => liftM ((KSpecB + (Req →ₒ Resp)).query (.inr r))

/-- **A writer layer through a simulation**: simulating a writer's run with `h` is running the
writer `f₂` on the computation simulated with `g`, when it is so query by query. -/
theorem simulateQ_writer_run_comm {ι ι₁ ι₂ ι₃ : Type} {spec : OracleSpec ι}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {spec₃ : OracleSpec ι₃} {L α : Type}
    [EmptyCollection L] [Append L] [LawfulAppend L]
    (f₁ : QueryImpl spec (WriterT L (OracleComp spec₁))) (h : QueryImpl spec₁ (OracleComp spec₂))
    (g : QueryImpl spec (OracleComp spec₃)) (f₂ : QueryImpl spec₃ (WriterT L (OracleComp spec₂)))
    (hstep : ∀ t, simulateQ h ((f₁ t).run) = (simulateQ f₂ (g t)).run) (oa : OracleComp spec α) :
    simulateQ h ((simulateQ f₁ oa).run) = (simulateQ f₂ (simulateQ g oa)).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, WriterT.run_bind', simulateQ_map, hstep, ih]

/-- The hash of the game with the hash oracle, read on byte states. -/
theorem simulateQ_relabel_hashK (len : K → ℕ) (rd : K → List UInt8 → R₂) {β : Type}
    (X : OracleComp (TwoHashSpec R₁ R₂ K) β) :
    simulateQ relabel (simulateQ (hashKH e₁ len rd) X) = simulateQ (hashKB e₁ len rd) X := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with m | ⟨m, k⟩
  · simp only [QueryImpl.apply_compose, hashKH, hashKB, relabel, simulateQ_map,
      simulateQ_spec_query, Functor.map_map]
    rfl
  · simp only [QueryImpl.apply_compose, hashKH, hashKB, relabel, simulateQ_map,
      simulateQ_spec_query, Functor.map_map]
    rfl

/-- **The RPM game with the hash oracle, read on byte states, is the game on byte states**,
against the adversary with its permutation queries read on bytes. -/
theorem rpmGame_relabel (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) :
    simulateQ relabel (rpmGameH e₁ len rd S main) =
      rpmGameB e₁ len rd S fun pk ↦ simulateQ relabelS (main pk) := by
  have hmid : ∀ (sk : SK) {α : Type} (oa : OracleComp (KSpecH + (Req →ₒ Resp)) α),
      simulateQ relabel ((simulateQ (QueryImpl.ofLift KSpecH
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) + signingOracleKH e₁ len rd S sk)
          oa).run) =
      (simulateQ (QueryImpl.ofLift KSpecB
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) + signingOracleKB e₁ len rd S sk)
          (simulateQ relabelS oa)).run := by
    intro sk α oa
    refine simulateQ_writer_run_comm _ _ _ _ (fun t ↦ ?_) oa
    rcases t with t | r
    · have h2 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH e₁ len rd S sk) (.inl t)).run =
            (·, ∅) <$> (liftM (KSpecH.query t) : OracleComp KSpecH _) := rfl
      have h5 : (QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
          signingOracleKB e₁ len rd S sk) ∘ₛ
            (fun u ↦ liftM ((KSpecB + (Req →ₒ Resp)).query (.inl u)) :
              QueryImpl KSpecB (OracleComp (KSpecB + (Req →ₒ Resp)))) =
          QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) := by
        funext u
        simp only [QueryImpl.apply_compose, simulateQ_spec_query]
        rfl
      rw [h2, simulateQ_map, simulateQ_spec_query, relabelS, ← QueryImpl.simulateQ_compose, h5,
        run_simulateQ_ofLift_writer]
      rfl
    · have h3 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH e₁ len rd S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ (hashKH e₁ len rd) (S.sign sk r) := by
        simp [signingOracleKH]
      have h3' : ((QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
          signingOracleKB e₁ len rd S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ (hashKB e₁ len rd) (S.sign sk r) := by
        simp [signingOracleKB]
      rw [h3, simulateQ_map, simulateQ_relabel_hashK, relabelS, simulateQ_spec_query, h3']
  simp only [rpmGameH, rpmGameB, simulateQ_bind, simulateQ_pure, simulateQ_relabel_hashK, hmid]
  rw [simulateQ_liftM_of_coins _ (fun n ↦ rfl)]

/-- The RPM experiment with the hash oracle is the experiment on byte states, in distribution. -/
theorem rpmExperiment_relabel (len : K → ℕ) (rd : K → List UInt8 → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) :
    rpmExperimentH e₁ len rd S main =ᵈ
      rpmExperimentB e₁ len rd S fun pk ↦ simulateQ relabelS (main pk) := by
  rw [rpmExperimentH, rpmExperimentB, ← rpmGame_relabel]
  exact runK_relabel _

/-- **The RPM game against the ROM game, on lanes** (`rpm_le_romB` for the model's own states): for
an adversary that queries `π` and `π⁻¹` on Keccak states and, if it likes, the hash oracle (either
function, block by block), whose game makes at most `Q` permutation calls on every path
(`permCallsH`: a hash of `n` bytes costs `⌊n / 136⌋ + 1` for either function, SHAKE256 one more
per block read after the first, a call of `π` or `π⁻¹` one), the ROM adversary wins the ROM game,
whose two hashes are two independent random oracles, with probability at least the RPM one minus
`Q² / 2^509`, and its ROM experiment makes at most `Q` hash calls on every outcome. -/
theorem rpm_le_romH (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (rpmGameH e₁ R.len R.rd S main) permCallsH Q) :
    Pr{let b ← rpmExperimentH e₁ R.len R.rd S main}[b = true] ≤
        Pr{let r ← romExperiment R.cut S (romAdv e₁ R fun pk ↦ simulateQ relabelS (main pk))}[
          r.1 = true] + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      ∀ r ∈ support (romExperiment R.cut S (romAdv e₁ R fun pk ↦ simulateQ relabelS (main pk))),
        r.2 ≤ Q := by
  have hQB : QueryCostAtMost (rpmGameB e₁ R.len R.rd S fun pk ↦ simulateQ relabelS (main pk))
      permCallsB Q := by
    have h := isWeightBound_relabel hQ
    rwa [rpmGame_relabel] at h
  rw [(rpmExperiment_relabel e₁ R.len R.rd S main).prEvent_eq _]
  exact rpm_le_romB e₁ R S _ Q hQB

end leanSphincs.Transfer
