module

public import leanSphincs.Proof.Transfer.Keccak
public import leanSphincs.Proof.Transfer.Lemmas
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.WriterCost
public import leanSphincs.Proof.Transfer.Lanes
public import leanSphincs.Proof.Transfer.Rerun
public import leanSphincs.Model.TwoHashes
public import leanSphincs.Proof.Transfer.TwoOracles

@[expose] public section

/-!
# Signature games in the random-permutation model, with two hash functions

The SUF-CMA game of a hash-based signature scheme with two hashes (`TwoHashSpec`): Keccak-256, its
32 bytes read through a bijection `e₁ : DigestBytes ≃ R₁`, and SHAKE256 read to 126 bytes, through
`e₂ : WideBytes ≃ R₂`.

* **The ROM game** (`romGame`, `romExperiment`): a seed sampled, keys generated from it, the
  adversary run with the two hashes and a signing oracle that logs its requests, the forgery
  verified, all hashing through two independent random oracles `List UInt8 → R₁` and
  `List UInt8 → R₂`; the experiment counts every hash call of either, cache hits included.
* **The RPM game** (`rpmGameH`, `rpmExperimentH`, `Common.HashOracle`): the same game where the two
  hashes are the two sponges over the random permutation `π`, and the adversary queries `π` and
  `π⁻¹` and the hash oracle (either function, read to 126 bytes). The statement's game, whose
  adversary queries `π` and `π⁻¹` alone, is this one with each hash call expanded into its
  permutation calls (`Common.PiOnly`).

`rpm_le_romB` (on the bytes of the states): for an RPM adversary `A`, the ROM adversary
`romAdv A` wins the ROM game with probability at least `A`'s RPM probability minus `Q² / 2^509`,
where `Q` bounds the permutation calls of the RPM game (`permCallsB`: a hash of `n` bytes costs
`⌊n / 136⌋ + 1` for either function, a call of `π` or `π⁻¹` one), and its experiment makes at most
`q` hash calls whenever the RPM game makes at most `q` calls of the hash, `π` and `π⁻¹` in all
(`oracleCallsB`). Both budgets bound every path of the game, whatever the answers
(`QueryCostAtMost`). `Common.AdvBudget` builds the end bound on it, at the adversary's own count
(`stronglyUnforgeable_of_romBoundAdv`).

The ROM adversary `romAdv A` is `A` with its permutation queries answered by the
indifferentiability simulator of the sponge on tagged inputs, which asks a random oracle with
126-byte answers; that oracle is the two random oracles of the ROM game: at a SHAKE256 input the
second, and at a Keccak-256 input the first, whose 32 bytes the adversary completes with 94 bytes it
samples itself, once per input (`Common.mixed_wide_evalDistEq_narrow`).

Changed from leanVM's `formal/common/Common/Signature.lean`, whose scheme has one hash, Keccak-256
with its 32-byte digest read through a bijection: there the transfer's random oracle is the game's
read through the bijection (`romRun_toK`); here the game goes through a *mixed* form
(`mixedGame`: the honest parties query the two hashes, the simulated adversary the 126-byte
oracle), read in the transfer's random-oracle model (`simulateQ_toK_mixedGame`, leanVM's
`simulateQ_toK_romGame`) and in the two-oracle one (`run'_toN_mixedGame`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common.SufCma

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

/-- The random oracle of the transfer: tagged inputs to the sponge's 126 output bytes. -/
abbrev KRom := unifSpec + roSpec HashInput WideBytes

/-- Coins and the two hashes. -/
abbrev World (R₁ R₂ : Type) := unifSpec + TwoHashSpec R₁ R₂

variable {R₁ R₂ Seed PK SK Req Resp F : Type}

/-- The signing oracle: answer a request with the signer, and log it. -/
def signingOracle (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) :=
  QueryImpl.withLogging fun r ↦ liftM (S.sign sk r : OracleComp (TwoHashSpec R₁ R₂) Resp)

/-- **The ROM game**: sample the seed, generate the keys, run the adversary with the two hashes and
a logging signing oracle, verify its forgery. -/
noncomputable def romGame (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) : OracleComp (World R₁ R₂) Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← liftM (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift (World R₁ R₂)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle S sk)
      (main pk)).run
  let verified ← liftM (S.verify pk forgery)
  return S.win log forgery && verified

variable [SampleableType R₁] [SampleableType R₂]

/-- The two random oracles with every hash call counted, of either hash, cache hits included. -/
noncomputable def countedImpl (R₁ R₂ : Type) [SampleableType R₁] [SampleableType R₂] :=
  (unifFwdImpl (TwoHashSpec R₁ R₂) +
    (randomOracle : QueryImpl (TwoHashSpec R₁ R₂)
      (StateT (QueryCache (TwoHashSpec R₁ R₂)) ProbComp))).withAddCost
    (fun | .inl _ => (0 : Nat) | .inr _ => 1)

/-- **The ROM experiment**: the ROM game with two independent random oracles, Keccak-256's
`List UInt8 → R₁` and SHAKE256's `List UInt8 → R₂`, with its hash calls. -/
noncomputable def romExperiment (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) : ProbComp (Bool × Nat) :=
  (simulateQ (countedImpl R₁ R₂) (romGame S main)).run.run' ∅

variable (e₁ : DigestBytes ≃ R₁) (e₂ : WideBytes ≃ R₂)

/-- The sponge's 126 output bytes as Keccak-256's answer and 94 more bytes. -/
def wideSplit : WideBytes ≃ R₁ × ExtBytes :=
  WideBytes.splitEquiv.trans (Equiv.prodCongr e₁ (Equiv.refl ExtBytes))

omit [SampleableType R₁] in
@[simp] theorem wideSplit_apply_fst (w : WideBytes) : (wideSplit e₁ w).1 = e₁ w.digest := rfl

/-! ## The RPM game on byte states

The RPM game with the hash oracle (`rpmGameH`) on lanes, written on byte states (`KSpecB`): the game
the proofs below transfer; `rpmGame_relabel` relates the two. -/

/-- The two hashes as the hash oracle on byte states: Keccak-256 the first 32 bytes of the answer
on `.inl msg`, read through `e₁`, and SHAKE256 the answer on `.inr msg`, read through `e₂`. -/
def hashKB : QueryImpl (TwoHashSpec R₁ R₂) (OracleComp KSpecB)
  | .inl m => (fun w : WideBytes ↦ e₁ w.digest) <$>
      (liftM (KSpecB.query (.inr (.inl (.inl m)))) : OracleComp KSpecB WideBytes)
  | .inr m => e₂ <$> (liftM (KSpecB.query (.inr (.inl (.inr m)))) : OracleComp KSpecB WideBytes)

/-- The signing oracle on byte states. -/
def signingOracleKB (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) :=
  QueryImpl.withLogging fun r ↦ simulateQ (hashKB e₁ e₂) (S.sign sk r)

/-- The RPM game on byte states. -/
noncomputable def rpmGameB (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) : OracleComp KSpecB Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ (hashKB e₁ e₂) (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
      signingOracleKB e₁ e₂ S sk) (main pk)).run
  let verified ← simulateQ (hashKB e₁ e₂) (S.verify pk forgery)
  return S.win log forgery && verified

/-- The RPM experiment on byte states. -/
noncomputable def rpmExperimentB (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) : ProbComp Bool :=
  runKB (rpmGameB e₁ e₂ S main)

/-- Calls of the hash, `π` and `π⁻¹`, one each, on byte states. -/
def oracleCallsB : KSpecB.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The permutation calls are the cost of the transfer. -/
theorem permCallsB_eq : permCallsB = queryCost (Dg := WideBytes) (St := KState) dualPadding := by
  funext t
  rcases t with n | m | q
  · rfl
  · exact (dualPad_length m).symm
  · rfl

/-! ## The mixed game

The game whose honest parties query the two hashes and whose adversary also queries the transfer's
random oracle, with 126-byte answers on tagged inputs (`Common.MixedSpec`). Read in the transfer's
random-oracle model (`toK`) it is the ideal world of the RPM game; read in the two-oracle model
(`toN`) it is the ROM game. -/

/-- Coins, the two hashes, and the transfer's random oracle. -/
abbrev Mixed (R₁ R₂ : Type) := MixedSpec (List UInt8) (List UInt8) R₁ WideBytes R₂

/-- The two hashes among the mixed oracles. -/
def hashM : QueryImpl (TwoHashSpec R₁ R₂) (OracleComp (Mixed R₁ R₂)) :=
  fun t ↦ liftM ((Mixed R₁ R₂).query (.inr (.inl t)))

/-- The signing oracle of the mixed game. -/
def signingOracleM (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂))) :=
  QueryImpl.withLogging fun r ↦ simulateQ hashM (S.sign sk r)

/-- **The mixed game**: the ROM game against an adversary that also queries the transfer's random
oracle. -/
noncomputable def mixedGame (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (Mixed R₁ R₂ + (Req →ₒ Resp)) F) : OracleComp (Mixed R₁ R₂) Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ hashM (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift (Mixed R₁ R₂)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂))) + signingOracleM S sk)
      (main pk)).run
  let verified ← simulateQ hashM (S.verify pk forgery)
  return S.win log forgery && verified

/-- The mixed oracles read in the transfer's random-oracle model: Keccak-256 the first 32 bytes of
the oracle's answer at `.inl msg`, read through `e₁`, and SHAKE256 its answer at `.inr msg`, read
through `e₂`. -/
abbrev toK : QueryImpl (Mixed R₁ R₂) (OracleComp KRom) := mixedToWide (wideSplit e₁) e₂

/-- The two hashes read in the transfer's random-oracle model. -/
def hashR : QueryImpl (TwoHashSpec R₁ R₂) (OracleComp KRom) :=
  fun t ↦ toK e₁ e₂ (.inr (.inl t))

/-- The transfer's oracles among the mixed ones. -/
def ofK : QueryImpl KRom (OracleComp (Mixed R₁ R₂))
  | .inl n => liftM ((Mixed R₁ R₂).query (.inl n))
  | .inr m => liftM ((Mixed R₁ R₂).query (.inr (.inr m)))

/-- The transfer's oracles among the mixed ones, with signing requests. -/
def ofKS : QueryImpl KRom (OracleComp (Mixed R₁ R₂ + (Req →ₒ Resp)))
  | .inl n => liftM ((Mixed R₁ R₂ + (Req →ₒ Resp)).query (.inl (.inl n)))
  | .inr m => liftM ((Mixed R₁ R₂ + (Req →ₒ Resp)).query (.inl (.inr (.inr m))))

/-- The RPM adversary's oracles from the mixed ones: its coins, the hash, `π` and `π⁻¹` as in the
ideal world of indifferentiability (the hash the transfer's random oracle, the permutation answered
by the simulator), its signing requests forwarded. -/
noncomputable def simAdvM :
    QueryImpl (KSpecB + (Req →ₒ Resp))
      (StateT (SimState WideBytes KRest KCap) (OracleComp (Mixed R₁ R₂ + (Req →ₒ Resp))))
  | .inl t => StateT.mk fun σ ↦ simulateQ ofKS ((idealImpl dualPadding t).run σ)
  | .inr r => StateT.mk fun σ ↦ (fun u ↦ (u, σ)) <$>
      (liftM ((Mixed R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ Resp)

/-- **The mixed adversary of an RPM adversary**: its permutation queries answered by the simulator,
from its initial state. -/
noncomputable def mixedAdv (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (pk : PK) :
    OracleComp (Mixed R₁ R₂ + (Req →ₒ Resp)) F :=
  (simulateQ simAdvM (main pk)).run' (SimState.init KState.zero)

omit [SampleableType R₁] [SampleableType R₂] in
theorem simulateQ_toK_ofK {β : Type} (X : OracleComp KRom β) :
    simulateQ (toK e₁ e₂) (simulateQ (ofK (R₁ := R₁) (R₂ := R₂)) X) = X := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' X]
  congr 1
  funext t
  rcases t with n | m
  · simp [ofK, mixedToWide]
  · simp [ofK, mixedToWide, hq_eq]

omit [SampleableType R₁] [SampleableType R₂] in
/-- The hash of the RPM game is that of the transfer's ROM, lifted. -/
theorem simulateQ_hashKB {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂) β) :
    simulateQ (hashKB e₁ e₂) X = liftH (E := KRest) (C := KCap) (simulateQ (hashR e₁ e₂) X) := by
  rw [liftH, ← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with m | m
  · simp [hashKB, hashR, mixedToWide, hq_eq, hEmbed]
  · simp [hashKB, hashR, mixedToWide, hq_eq, hEmbed]

omit [SampleableType R₁] [SampleableType R₂] in
/-- The hash of the mixed game, read in the transfer's ROM. -/
theorem simulateQ_toK_hashM {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂) β) :
    simulateQ (toK e₁ e₂) (simulateQ hashM X) = simulateQ (hashR e₁ e₂) X := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  simp [hashM, hashR]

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

omit [SampleableType R₁] [SampleableType R₂] in
/-- **The mixed adversary against the mixed game's signing oracle is the simulated RPM adversary
with the signer**: the mixed game's middle phase, read in the transfer's random-oracle model, is the
ideal world of the RPM game's middle phase. -/
theorem toK_middle (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (sk : SK) {α : Type}
    (oa : OracleComp (KSpecB + (Req →ₒ Resp)) α) (σ : SimState WideBytes KRest KCap) :
    simulateQ (toK e₁ e₂) ((simulateQ (QueryImpl.ofLift (Mixed R₁ R₂)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂))) + signingOracleM S sk)
        ((simulateQ simAdvM oa).run σ)).run) =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ (idealImpl dualPadding)
        ((simulateQ (QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
          signingOracleKB e₁ e₂ S sk) oa).run)).run σ := by
  refine simulateQ_state_writer_comm _ _ _ _ _ (fun t s ↦ ?_) oa σ
  rcases t with t | r
  · have h1 : (simAdvM (R₁ := R₁) (R₂ := R₂) (Req := Req) (Resp := Resp) (.inl t)).run s =
        simulateQ ofKS ((idealImpl dualPadding t).run s) := rfl
    have h3 : ∀ u, (((QueryImpl.ofLift (Mixed R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂))) + signingOracleM S sk) ∘ₛ
          ofKS) u).run = (·, ∅) <$> ofK u := by
      intro u
      rcases u with n | m
      · rfl
      · rfl
    have h2 : ((QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
        signingOracleKB e₁ e₂ S sk) (.inl t)).run =
          (·, ∅) <$> (liftM (KSpecB.query t) : OracleComp KSpecB _) := rfl
    rw [h1, ← QueryImpl.simulateQ_compose, run_simulateQ_writer_of_run _ _ h3, simulateQ_map,
      simulateQ_toK_ofK, h2, simulateQ_map, StateT.run_map, Functor.map_map,
      simulateQ_spec_query]
    rfl
  · have h1 : (simAdvM (R₁ := R₁) (R₂ := R₂) (Req := Req) (Resp := Resp) (.inr r)).run s =
        (fun u ↦ (u, s)) <$>
          (liftM ((Mixed R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ Resp) := rfl
    have h2 : ((QueryImpl.ofLift (Mixed R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂))) + signingOracleM S sk)
          (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$> simulateQ hashM (S.sign sk r) := by
      simp [signingOracleM]
    have h3 : ((QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
        signingOracleKB e₁ e₂ S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
          simulateQ (hashKB e₁ e₂) (S.sign sk r) := by
      simp [signingOracleKB]
    rw [h1, simulateQ_map, simulateQ_spec_query, WriterT.run_map', h2, h3, simulateQ_map,
      simulateQ_map, simulateQ_map, simulateQ_toK_hashM, simulateQ_hashKB, StateT.run_map,
      run_idealImpl_liftH, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl

/-! ## The games in the shape of the transfer -/

/-- The honest part before the adversary: the seed and the keys, hashing in the transfer's
ROM. -/
noncomputable def preR (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) :
    OracleComp KRom (PK × SK) := do
  let seed ← liftM S.sample
  simulateQ (hashR e₁ e₂) (S.keygen seed)

/-- The adversary of the transfer: the RPM adversary with the signing oracle. -/
noncomputable def advK (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (x : PK × SK) :
    OracleComp KSpecB (F × QueryLog (Req →ₒ Resp)) :=
  (simulateQ (QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
    signingOracleKB e₁ e₂ S x.2) (main x.1)).run

/-- The honest part after the adversary: verify the forgery, hashing in the transfer's ROM. -/
noncomputable def postR (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (x : PK × SK)
    (a : F × QueryLog (Req →ₒ Resp)) : OracleComp KRom Bool := do
  let verified ← simulateQ (hashR e₁ e₂) (S.verify x.1 a.1)
  return S.win a.2 a.1 && verified

/-- A coin computation, lifted. -/
theorem liftH_liftM {β : Type} (p : ProbComp β) :
    liftH (E := KRest) (C := KCap) (liftM p : OracleComp KRom β) =
      (liftM p : OracleComp KSpecB β) := by
  change simulateQ hEmbed (OracleComp.liftComp p _) = OracleComp.liftComp p _
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply hEmbed (fun n ↦ hEmbed (.inl n))
    (fun _ ↦ rfl), OracleComp.liftComp_def]
  rfl

omit [SampleableType R₁] [SampleableType R₂] in
/-- **The RPM game has the transfer's shape.** -/
theorem rpmGameB_eq (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) :
    rpmGameB e₁ e₂ S main =
      Common.rpmGame (preR e₁ e₂ S) (advK e₁ e₂ S main) (postR e₁ e₂ S) := by
  have h1 := liftH_liftM S.sample
  have h2 := simulateQ_hashKB e₁ e₂ (β := Bool)
  have h3 := simulateQ_hashKB e₁ e₂ (β := PK × SK)
  simp only [liftH] at h1 h2 h3
  simp only [rpmGameB, Common.rpmGame, preR, postR, advK, liftH, simulateQ_bind, bind_assoc,
    h1, ← h2, ← h3, simulateQ_pure]

omit [SampleableType R₁] [SampleableType R₂] in
/-- Coins, read in the transfer's ROM. -/
theorem simulateQ_toK_liftM_probComp {β : Type} (p : ProbComp β) :
    simulateQ (toK e₁ e₂) (liftM p : OracleComp (Mixed R₁ R₂) β) =
      (liftM p : OracleComp KRom β) := by
  change simulateQ (toK e₁ e₂) (OracleComp.liftComp p _) = OracleComp.liftComp p _
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (toK e₁ e₂) (fun n ↦ toK e₁ e₂ (.inl n))
    (fun _ ↦ rfl), OracleComp.liftComp_def]
  rfl

omit [SampleableType R₁] [SampleableType R₂] in
/-- **The mixed game against the mixed adversary is the ideal world of the RPM game**: read in the
transfer's ROM, it is the transfer's ROM game against `advS` of the RPM adversary with the
signer. -/
theorem simulateQ_toK_mixedGame (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) :
    simulateQ (toK e₁ e₂) (mixedGame S (mixedAdv main)) =
      preR e₁ e₂ S >>= fun x ↦ advS dualPadding KState.zero (advK e₁ e₂ S main x) >>= fun a ↦
        postR e₁ e₂ S x a := by
  simp only [mixedGame, preR, postR, advK, advS, mixedAdv, simulateQ_bind, bind_assoc,
    simulateQ_toK_liftM_probComp, simulateQ_toK_hashM, simulateQ_pure, StateT.run'_eq,
    simulateQ_map, WriterT.run_map']
  refine bind_congr fun seed ↦ bind_congr fun x ↦ ?_
  rw [toK_middle, Functor.map_map]
  rfl

/-! ## The ROM adversary

The mixed oracles read in the two-oracle model (`Common.mixedToNarrow`): the two hashes as they
are, the transfer's random oracle at a SHAKE256 input the second hash, and at a Keccak-256 input
the first hash completed by 94 bytes from a table in the state. -/

/-- The mixed oracles read in the two-oracle model. -/
abbrev toN : QueryImpl (Mixed R₁ R₂) (StateT (List UInt8 →ₒ ExtBytes).QueryCache
    (OracleComp (World R₁ R₂))) := mixedToNarrow (wideSplit e₁) e₂

/-- The two hashes among coins and the two hashes. -/
def hashW : QueryImpl (TwoHashSpec R₁ R₂) (OracleComp (World R₁ R₂)) :=
  fun t ↦ liftM ((World R₁ R₂).query (.inr t))

/-- The mixed adversary's oracles read in the two-oracle model, its signing requests forwarded. -/
def toNS : QueryImpl (Mixed R₁ R₂ + (Req →ₒ Resp)) (StateT (List UInt8 →ₒ ExtBytes).QueryCache
    (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
  | .inl t => StateT.mk fun c ↦
      simulateQ (fun u ↦ liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
        QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp)))) ((toN e₁ e₂ t).run c)
  | .inr r => StateT.mk fun c ↦ (fun u ↦ (u, c)) <$>
      (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ Resp)

/-- **The ROM adversary of an RPM adversary**: its permutation queries answered by the
indifferentiability simulator, whose queries of the 126-byte random oracle are answered with the
two hashes: at a SHAKE256 input by the second, at a Keccak-256 input by the first, completed by 94
bytes it samples itself, once per input. -/
noncomputable def romAdv (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (pk : PK) :
    OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F :=
  (simulateQ (toNS e₁ e₂) (mixedAdv main pk)).run' ∅

omit [SampleableType R₁] [SampleableType R₂] in
/-- The scheme's hashing among coins and the two hashes. -/
theorem liftM_eq_simulateQ_hashW {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂) β) :
    (liftM X : OracleComp (World R₁ R₂) β) = simulateQ hashW X := by
  have h := QueryImpl.simulateQ_liftComp_right_eq_of_apply (QueryImpl.id' (World R₁ R₂)) hashW
    (fun t ↦ by simp [hashW]) X
  rw [simulateQ_id'] at h
  exact h

/-- **The honest hashing keeps the adversary's table**: the mixed game's hashing, read in the
two-oracle model, is the scheme's hashing. -/
theorem run_toN_hashM {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂) β)
    (c : (List UInt8 →ₒ ExtBytes).QueryCache) :
    (simulateQ (toN e₁ e₂) (simulateQ hashM X)).run c = (·, c) <$> simulateQ hashW X := by
  induction X using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, hashM, hashW, mixedToNarrow, StateT.run_mk,
      bind_map_left, ih, map_bind]
    rfl

/-- Coins keep the adversary's table. -/
theorem run_toN_liftM_probComp {β : Type} (p : ProbComp β)
    (c : (List UInt8 →ₒ ExtBytes).QueryCache) :
    (simulateQ (toN e₁ e₂) (liftM p : OracleComp (Mixed R₁ R₂) β)).run c =
      (·, c) <$> (liftM p : OracleComp (World R₁ R₂) β) := by
  change (simulateQ (toN e₁ e₂) (OracleComp.liftComp p _)).run c = (·, c) <$> OracleComp.liftComp p _
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_bind, OracleComp.liftComp_query,
      OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change (simulateQ (toN e₁ e₂) (liftM ((Mixed R₁ R₂).query (.inl n)) >>= fun u ↦
      OracleComp.liftComp (k u) _)).run c = (·, c) <$> (liftM ((World R₁ R₂).query (.inl n)) >>=
        fun u ↦ OracleComp.liftComp (k u) _)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mixedToNarrow, StateT.run_mk,
      bind_map_left, ih, map_bind]
    rfl

/-- The mixed game's middle phase, read in the two-oracle model, is the ROM game's against the
adversary that reads its own queries so. -/
theorem toN_middle (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (sk : SK) {α : Type}
    (oa : OracleComp (Mixed R₁ R₂ + (Req →ₒ Resp)) α) (c : (List UInt8 →ₒ ExtBytes).QueryCache) :
    (simulateQ (QueryImpl.ofLift (World R₁ R₂)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle S sk)
        ((simulateQ (toNS e₁ e₂) oa).run c)).run =
      (fun z ↦ ((z.1.1, z.2), z.1.2)) <$> (simulateQ (toN e₁ e₂)
        ((simulateQ (QueryImpl.ofLift (Mixed R₁ R₂)
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂))) + signingOracleM S sk)
            oa).run)).run c := by
  refine simulateQ_state_writer_comm' _ _ _ _ (fun t s ↦ ?_) oa c
  rcases t with t | r
  · have h1 : (toNS (Req := Req) (Resp := Resp) e₁ e₂ (.inl t)).run s =
        simulateQ (fun u ↦ liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
          QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
            ((toN e₁ e₂ t).run s) := rfl
    have h5 : (QueryImpl.ofLift (World R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle S sk) ∘ₛ
          (fun u ↦ liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
            QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp)))) =
        QueryImpl.ofLift (World R₁ R₂)
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) := by
      funext u
      simp only [QueryImpl.apply_compose, simulateQ_spec_query]
      rfl
    have h2 : ((QueryImpl.ofLift (Mixed R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂))) + signingOracleM S sk)
          (.inl t)).run = (·, ∅) <$> (liftM ((Mixed R₁ R₂).query t) : OracleComp (Mixed R₁ R₂) _) :=
      rfl
    rw [h1, ← QueryImpl.simulateQ_compose, h5, run_simulateQ_ofLift_writer, h2, simulateQ_map,
      simulateQ_spec_query, StateT.run_map, Functor.map_map]
    rfl
  · have h1 : (toNS (Req := Req) (Resp := Resp) e₁ e₂ (.inr r)).run s =
        (fun u ↦ (u, s)) <$>
          (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ Resp) := rfl
    have h2 : ((QueryImpl.ofLift (World R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) + signingOracle S sk)
          (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            (liftM (S.sign sk r : OracleComp (TwoHashSpec R₁ R₂) Resp) :
              OracleComp (World R₁ R₂) Resp) := by
      simp [signingOracle]
    have h3 : ((QueryImpl.ofLift (Mixed R₁ R₂)
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (Mixed R₁ R₂))) + signingOracleM S sk)
          (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$> simulateQ hashM (S.sign sk r) := by
      simp [signingOracleM]
    rw [h1, simulateQ_map, simulateQ_spec_query, WriterT.run_map', h2, h3, simulateQ_map,
      StateT.run_map, run_toN_hashM, liftM_eq_simulateQ_hashW, Functor.map_map, Functor.map_map,
      Functor.map_map]
    rfl

/-- **The mixed game, read in the two-oracle model, is the ROM game** against the adversary that
reads its own queries so. -/
theorem run'_toN_mixedGame (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (adv : PK → OracleComp (Mixed R₁ R₂ + (Req →ₒ Resp)) F) :
    (simulateQ (toN e₁ e₂) (mixedGame S adv)).run' ∅ =
      romGame S fun pk ↦ (simulateQ (toNS e₁ e₂) (adv pk)).run' ∅ := by
  simp only [mixedGame, romGame, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    run_toN_liftM_probComp, run_toN_hashM, liftM_eq_simulateQ_hashW, bind_map_left, map_bind,
    simulateQ_map, WriterT.run_map', simulateQ_pure, StateT.run_pure, map_pure, toN_middle]
  rfl

/-! ## Hash calls -/

/-- Hash calls of the transfer's ROM, one each. -/
def romCalls : KRom.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Hash calls of the mixed oracles, one each: the two hashes and the transfer's oracle. -/
def mixedCalls : ℕ ⊕ ((List UInt8 ⊕ List UInt8) ⊕ HashInput) → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Hash calls of the scheme's ROM, one each, of either hash. -/
def hashCalls : ℕ ⊕ (List UInt8 ⊕ List UInt8) → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Coins make no hash call. -/
theorem isWeightBound_liftM_probComp_krom {β : Type} (p : ProbComp β) :
    QueryCostAtMost (liftM p : OracleComp KRom β) romCalls 0 :=
  isWeightBound_liftM_probComp romCalls (fun _ ↦ rfl) p

/-- **Each step of the ideal world makes at most one hash call**, none for a coin. -/
theorem isWeightBound_idealImpl (t : KSpecB.Domain) (s : SimState WideBytes KRest KCap) :
    QueryCostAtMost ((idealImpl dualPadding t).run s) romCalls (oracleCallsB t) := by
  have hu : QueryCostAtMost (liftM ($ᵗ KState) : OracleComp KRom KState) romCalls 0 :=
    isWeightBound_liftM_probComp_krom _
  rcases t with n | m | q
  · simp only [idealImpl, StateT.run_monadLift, monadLift_self]
    exact (isWeightBound_liftM_probComp_krom _).bind fun _ ↦ isWeightBound_pure _ _ 0
  · simp only [idealImpl, StateT.run_monadLift, monadLift_self]
    exact (isWeightBound_query romCalls (.inr m)).bind fun _ ↦ isWeightBound_pure _ _ 0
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

omit [SampleableType R₁] [SampleableType R₂] in
/-- A hash-call bound of a mixed game read in the transfer's ROM is one of the game. -/
theorem isWeightBound_of_toK {β : Type} {Y : OracleComp (Mixed R₁ R₂) β} {Q : ℕ}
    (h : QueryCostAtMost (simulateQ (toK e₁ e₂) Y) romCalls Q) : QueryCostAtMost Y mixedCalls Q := by
  induction Y using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map] at h
    rw [isWeightBound_query_bind_iff]
    rcases t with n | (m | m) | t
    · obtain ⟨h1, h2⟩ := (isWeightBound_query_bind_iff _ _ _ _).mp h
      exact ⟨h1, fun u ↦ ih u (h2 u)⟩
    · simp only [mixedToWide, bind_map_left] at h
      obtain ⟨h1, h2⟩ := (isWeightBound_query_bind_iff _ _ _ _).mp h
      refine ⟨h1, fun u ↦ ih u ?_⟩
      have := h2 ((wideSplit e₁).symm (u, Vector.replicate 94 0))
      rwa [Equiv.apply_symm_apply] at this
    · simp only [mixedToWide, bind_map_left] at h
      obtain ⟨h1, h2⟩ := (isWeightBound_query_bind_iff _ _ _ _).mp h
      refine ⟨h1, fun u ↦ ih u ?_⟩
      have := h2 (e₂.symm u)
      rwa [Equiv.apply_symm_apply] at this
    · obtain ⟨h1, h2⟩ := (isWeightBound_query_bind_iff _ _ _ _).mp h
      exact ⟨h1, fun u ↦ ih u (h2 u)⟩

/-- **Each mixed query read in the two-oracle model makes at most one hash call**, none for a
coin. -/
theorem isWeightBound_toN (t : (Mixed R₁ R₂).Domain) (c : (List UInt8 →ₒ ExtBytes).QueryCache) :
    QueryCostAtMost ((toN e₁ e₂ t).run c) hashCalls (mixedCalls t) := by
  rcases t with n | (m | m) | (m | m)
  · simp only [mixedToNarrow, StateT.run_mk]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [hashCalls, mixedCalls]))
  · simp only [mixedToNarrow, StateT.run_mk]
    exact isWeightBound_map _ ((isWeightBound_query hashCalls (.inr (.inl m))).mono
      (by simp [hashCalls, mixedCalls]))
  · simp only [mixedToNarrow, StateT.run_mk]
    exact isWeightBound_map _ ((isWeightBound_query hashCalls (.inr (.inr m))).mono
      (by simp [hashCalls, mixedCalls]))
  · simp only [mixedToNarrow, StateT.run_mk]
    refine ((isWeightBound_query hashCalls (.inr (.inl m))).bind (b := 0) fun a ↦ ?_).mono
      (by simp [hashCalls, mixedCalls])
    split
    · exact isWeightBound_pure _ _ 0
    · exact (isWeightBound_liftM_probComp hashCalls (fun _ ↦ rfl) _).bind fun _ ↦
        isWeightBound_pure _ _ 0
  · simp only [mixedToNarrow, StateT.run_mk]
    exact isWeightBound_map _ ((isWeightBound_query hashCalls (.inr (.inr m))).mono
      (by simp [hashCalls, mixedCalls]))

/-- **The counted hash calls of a run are at most its bound.** -/
theorem count_le_of_isWeightBound {β : Type} {Y : OracleComp (World R₁ R₂) β} {Q : ℕ}
    (h : QueryCostAtMost Y hashCalls Q) (c : (TwoHashSpec R₁ R₂).QueryCache) :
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
theorem run'_idealImpl_rpmGame {β γ δ : Type} (pre : OracleComp KRom β)
    (A : β → OracleComp KSpecB γ) (post : β → γ → OracleComp KRom δ) :
    (simulateQ (idealImpl dualPadding) (Common.rpmGame pre A post)).run'
        (SimState.init KState.zero) =
      pre >>= fun x ↦ advS dualPadding KState.zero (A x) >>= fun a ↦ post x a := by
  simp only [Common.rpmGame, advS, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    run_idealImpl_liftH, bind_map_left, map_bind, Functor.map_map]
  refine bind_congr fun x ↦ ?_
  simp

theorem fst_map_run_withAddCost {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) (c : spec.Domain → ℕ) {β : Type}
    (oa : OracleComp spec β) :
    Prod.fst <$> (simulateQ (impl.withAddCost c) oa).run = simulateQ impl oa :=
  QueryImpl.fst_map_run_withCost impl _ oa

/-- The ROM experiment's success, its counter dropped. -/
theorem prob_romExperiment (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) :
    Pr{let r ← romExperiment S main}[r.1 = true] =
      Pr{let b ← (simulateQ (TwoHashSpec R₁ R₂).romImpl (romGame S main)).run' ∅}[b = true] := by
  have h2 : Prod.fst <$> romExperiment S main =
      (simulateQ (TwoHashSpec R₁ R₂).romImpl (romGame S main)).run' ∅ := by
    have h : Prod.fst <$> (simulateQ (countedImpl R₁ R₂) (romGame S main)).run =
        simulateQ (TwoHashSpec R₁ R₂).romImpl (romGame S main) := fst_map_run_withAddCost _ _ _
    rw [StateT.run'_eq, ← h, StateT.run_map, romExperiment, StateT.run'_eq, Functor.map_map]
    exact Functor.map_map _ _ _
  rw [← h2, prEvent_map]

/-- **The ROM game against the ROM adversary is the ideal world of the RPM game**, in
distribution: the transfer's random oracle on tagged inputs, with 126-byte answers, is the two
random oracles of the ROM game. -/
theorem romRun_evalDistEq_romGame (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) :
    romRun (preR e₁ e₂ S >>= fun x ↦ advS dualPadding KState.zero (advK e₁ e₂ S main x) >>=
        fun a ↦ postR e₁ e₂ S x a) =ᵈ
      (simulateQ (TwoHashSpec R₁ R₂).romImpl (romGame S (romAdv e₁ e₂ main))).run' ∅ := by
  have h := mixed_wide_evalDistEq_narrow (wideSplit e₁) e₂ (mixedGame S (mixedAdv main))
  rw [simulateQ_toK_mixedGame, run'_toN_mixedGame] at h
  exact h

/-- **The RPM game against the ROM game.** For an RPM adversary whose game makes at most `Q`
permutation calls (`permCallsB`: a hash of `n` bytes costs `⌊n / 136⌋ + 1` for either function) and
at most `q` calls of the hash, `π` and `π⁻¹` (`oracleCallsB`) on every path, the ROM adversary
`romAdv e₁ e₂ main` wins the ROM game, whose two hashes are two independent random oracles, with
probability at least the RPM one minus `Q² / 2^509`, and its ROM experiment makes at most `q` hash
calls on every outcome. -/
theorem rpm_le_romB (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (q Q : ℕ)
    (hq : QueryCostAtMost (rpmGameB e₁ e₂ S main) oracleCallsB q)
    (hQ : QueryCostAtMost (rpmGameB e₁ e₂ S main) permCallsB Q) :
    Pr{let b ← rpmExperimentB e₁ e₂ S main}[b = true] ≤
        Pr{let r ← romExperiment S (romAdv e₁ e₂ main)}[r.1 = true] +
          (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      ∀ r ∈ support (romExperiment S (romAdv e₁ e₂ main)), r.2 ≤ q := by
  rw [rpmGameB_eq] at hq hQ
  rw [permCallsB_eq] at hQ
  constructor
  · obtain ⟨h1, -⟩ := dual_transfer (preR e₁ e₂ S) (advK e₁ e₂ S main) (postR e₁ e₂ S) Q hQ
      (· = true)
    rw [rpmExperimentB, rpmGameB_eq, prob_romExperiment,
      ← (romRun_evalDistEq_romGame e₁ e₂ S main).prEvent_eq]
    exact h1
  · have h1 : QueryCostAtMost (simulateQ (toK e₁ e₂) (mixedGame S (mixedAdv main))) romCalls q := by
      rw [simulateQ_toK_mixedGame, ← run'_idealImpl_rpmGame, StateT.run'_eq]
      exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ isWeightBound_idealImpl hq _)
    have h2 : QueryCostAtMost (romGame S (romAdv e₁ e₂ main)) hashCalls q := by
      have h := isWeightBound_run_simulateQ _ _ _ (isWeightBound_toN e₁ e₂)
        (isWeightBound_of_toK e₁ e₂ h1) ∅
      have h' := isWeightBound_map Prod.fst h
      rwa [← StateT.run'_eq, run'_toN_mixedGame] at h'
    have h3 := count_le_of_isWeightBound h2 ∅
    intro r hr
    rw [romExperiment, StateT.run'_eq] at hr
    erw [support_map] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    exact h3 z hz

/-- A call of the hash, `π` or `π⁻¹` makes at least one permutation call. -/
theorem oracleCallsB_le_permCallsB (t : KSpecB.Domain) : oracleCallsB t ≤ permCallsB t := by
  rcases t with n | m | q <;> simp [oracleCallsB, permCallsB]

/-! ## The RPM game with the hash oracle, on lanes

The game (`rpmGameH`) queries `π` and `π⁻¹` on lane states; read on byte states
(`Common.relabel`) it is the game above against the adversary with its permutation queries read
on bytes (`rpmGame_relabel`), with the same distribution (`Common.runK_relabel`) and the same
calls (`Common.isWeightBound_relabel'`). -/

/-- Calls of the hash, `π` and `π⁻¹`, one each. -/
def oracleCalls : KSpecH.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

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

omit [SampleableType R₁] [SampleableType R₂] in
/-- The hash of the game with the hash oracle, read on byte states. -/
theorem simulateQ_relabel_hashK {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂) β) :
    simulateQ relabel (simulateQ (hashKH e₁ e₂) X) = simulateQ (hashKB e₁ e₂) X := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with m | m
  · simp [hashKH, hashKB, relabel]
  · simp [hashKH, hashKB, relabel]

omit [SampleableType R₁] [SampleableType R₂] in
/-- **The RPM game with the hash oracle, read on byte states, is the game on byte states**,
against the adversary with its permutation queries read on bytes. -/
theorem rpmGame_relabel (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) :
    simulateQ relabel (rpmGameH e₁ e₂ S main) =
      rpmGameB e₁ e₂ S fun pk ↦ simulateQ relabelS (main pk) := by
  have hmid : ∀ (sk : SK) {α : Type} (oa : OracleComp (KSpecH + (Req →ₒ Resp)) α),
      simulateQ relabel ((simulateQ (QueryImpl.ofLift KSpecH
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) + signingOracleKH e₁ e₂ S sk)
          oa).run) =
      (simulateQ (QueryImpl.ofLift KSpecB
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) + signingOracleKB e₁ e₂ S sk)
          (simulateQ relabelS oa)).run := by
    intro sk α oa
    refine simulateQ_writer_run_comm _ _ _ _ (fun t ↦ ?_) oa
    rcases t with t | r
    · have h2 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH e₁ e₂ S sk) (.inl t)).run =
            (·, ∅) <$> (liftM (KSpecH.query t) : OracleComp KSpecH _) := rfl
      have h5 : (QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
          signingOracleKB e₁ e₂ S sk) ∘ₛ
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
          signingOracleKH e₁ e₂ S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ (hashKH e₁ e₂) (S.sign sk r) := by
        simp [signingOracleKH]
      have h3' : ((QueryImpl.ofLift KSpecB (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecB)) +
          signingOracleKB e₁ e₂ S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ (hashKB e₁ e₂) (S.sign sk r) := by
        simp [signingOracleKB]
      rw [h3, simulateQ_map, simulateQ_relabel_hashK, relabelS, simulateQ_spec_query, h3']
  simp only [rpmGameH, rpmGameB, simulateQ_bind, simulateQ_pure, simulateQ_relabel_hashK, hmid]
  rw [simulateQ_liftM_of_coins _ (fun n ↦ rfl)]

omit [SampleableType R₁] [SampleableType R₂] in
/-- The RPM experiment with the hash oracle is the experiment on byte states, in distribution. -/
theorem rpmExperiment_relabel (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) :
    rpmExperimentH e₁ e₂ S main =ᵈ
      rpmExperimentB e₁ e₂ S fun pk ↦ simulateQ relabelS (main pk) := by
  rw [rpmExperimentH, rpmExperimentB, ← rpmGame_relabel]
  exact runK_relabel _

/-- A call of the hash, `π` or `π⁻¹` makes at least one permutation call. -/
theorem oracleCalls_le_permCallsH (t : KSpecH.Domain) : oracleCalls t ≤ permCallsH t := by
  rcases t with n | m | q <;> simp [oracleCalls, permCallsH]

/-- **The RPM game against the ROM game, on lanes** (`rpm_le_romB` for the model's own states): for
an adversary that queries `π` and `π⁻¹` on Keccak states and, if it likes, the hash oracle (either
function, read to 126 bytes), whose game makes at most `Q` permutation calls (`permCallsH`: a hash
of `n` bytes costs `⌊n / 136⌋ + 1` for either function, a call of `π` or `π⁻¹` one) and at most `q`
calls of the hash, `π` and `π⁻¹` (`oracleCalls`) on every path, the ROM adversary wins the ROM game,
whose two hashes are two independent random oracles, with probability at least the RPM one minus
`Q² / 2^509`, and its ROM experiment makes at most `q` hash calls on every outcome. -/
theorem rpm_le_romH (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) (q Q : ℕ)
    (hq : QueryCostAtMost (rpmGameH e₁ e₂ S main) oracleCalls q)
    (hQ : QueryCostAtMost (rpmGameH e₁ e₂ S main) permCallsH Q) :
    Pr{let b ← rpmExperimentH e₁ e₂ S main}[b = true] ≤
        Pr{let r ← romExperiment S (romAdv e₁ e₂ fun pk ↦ simulateQ relabelS (main pk))}[
          r.1 = true] + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      ∀ r ∈ support (romExperiment S (romAdv e₁ e₂ fun pk ↦ simulateQ relabelS (main pk))),
        r.2 ≤ q := by
  have hqB : QueryCostAtMost (rpmGameB e₁ e₂ S fun pk ↦ simulateQ relabelS (main pk))
      oracleCallsB q := by
    have h := isWeightBound_relabel' oracleCalls oracleCallsB (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun q ↦ by cases q <;> exact le_rfl) hq
    rwa [rpmGame_relabel] at h
  have hQB : QueryCostAtMost (rpmGameB e₁ e₂ S fun pk ↦ simulateQ relabelS (main pk))
      permCallsB Q := by
    have h := isWeightBound_relabel hQ
    rwa [rpmGame_relabel] at h
  rw [(rpmExperiment_relabel e₁ e₂ S main).prEvent_eq _]
  exact rpm_le_romB e₁ e₂ S _ q Q hqB hQB

end Common.SufCma
