module

public import leanSphincs.Model.SufCma
public import leanSphincs.Scheme.TwoHashes

public import leanSphincs.Proof.Transfer.Defs
@[expose] public section

/-!
# The model with a hash oracle, a proof device

The statement's model has coins, `π` and `π⁻¹` and nothing else (`RandomPermutationOracles`): every
party hashes with Keccak-256 or SHAKE256 over `π`. The proofs reason with the hash as one more
oracle on the tagged inputs (`XofInput`: Keccak-256 on `.inl msg`, SHAKE256 read to `i + 1` blocks
on `.inr (msg, i)`), answered by the sponge over the same lazily sampled permutation with the blocks
of 136 bytes that it reads (`KSpecH`, `kImplH`, `runKH`), a hash of `n` bytes costing its
`⌊n / 136⌋ + 1` permutation calls and SHAKE256 one more per block after the first (`permCallsH`),
and with the SUF-CMA game over it (`rpmGameH`). `Proof/Transfer/PiOnly.lean` proves that the statement's
games are these games with each hash call expanded into its permutation calls, with one
distribution and one cost.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

open leanSphincs.Keccak leanSphincs.Model

/-- **The answer of the hash oracle** at an input: the block of the rate of a Keccak-256 input
(its first 32 bytes are the digest), the `i + 1` blocks of a SHAKE256 input read to them. -/
@[reducible] def XofAnswer : XofInput → Type
  | .inl _ => RateBytes
  | .inr (_, i) => Fin (i + 1) → RateBytes

/-- The hash oracle on tagged inputs. -/
abbrev xofSpec : OracleSpec XofInput := XofAnswer

/-- The answer of the hash oracle of a list of blocks (missing blocks read as zero): the sponge on
bytes answers with a list. -/
def XofAnswer.ofList : (m : XofInput) → List RateBytes → XofAnswer m
  | .inl _, blocks => blocks.headD (Vector.replicate 136 0)
  | .inr (_, i), blocks => fun j : Fin (i + 1) ↦ blocks.getD j.val (Vector.replicate 136 0)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The squeezing phase with its number of blocks in the type: `squeezeWith`, the blocks by
index. -/
def squeezeV : (more : ℕ) → KeccakState → m (Fin (more + 1) → RateBytes)
  | 0, state => pure fun _ ↦ rateBytes state
  | more + 1, state => do
    let next ← π state
    let rest ← squeezeV more next
    pure (Fin.cons (rateBytes state) rest)

/-- **The hash over a permutation `π` of the lanes**: absorb the input with its function's padding,
and read the blocks of the rate: for a Keccak-256 input the one block whose first 32 bytes are the
digest (`keccak256With`), for a SHAKE256 input read to `i + 1` blocks these blocks (`squeezeWith`:
`i` more calls of `π`). -/
def xofHashLanes : (msg : XofInput) → m (XofAnswer msg)
  | .inl msg => do
    let state ← absorbWith π padFirst (msg.length / rate) (Vector.replicate 25 0) msg
    pure (rateBytes state)
  | .inr (msg, i) => do
    let state ← absorbWith π shakePadFirst (msg.length / rate) (Vector.replicate 25 0) msg
    squeezeV π i state

/-- The squeezing phase of the statement is the one with its number of blocks in the type. -/
theorem squeezeWith_eq [LawfulMonad m] : ∀ (more : ℕ) (state : KeccakState),
    squeezeWith π more state = List.ofFn <$> squeezeV π more state
  | 0, state => by simp [squeezeWith, squeezeV]
  | more + 1, state => by
    simp only [squeezeWith, squeezeV, map_bind, map_pure, List.ofFn_cons]
    refine bind_congr fun next ↦ ?_
    rw [squeezeWith_eq more next, bind_map_left]

end With

/-- The first `L` bytes of a list of blocks (missing bytes read as zero): what SHAKE256 read to `L`
bytes returns of the blocks it squeezes. -/
def readBlocks (L : ℕ) (blocks : List RateBytes) : Vector UInt8 L :=
  Vector.ofFn fun j : Fin L ↦ (blocks.flatMap Vector.toList).getD j.val 0

/-- The oracles of the model with a hash oracle: coins, the hash on tagged inputs (its blocks), `π`
and `π⁻¹`. -/
abbrev KSpecH := unifSpec + (xofSpec + permutationOracleSpec KeccakState)

/-- Calls of the permutation: a hash of `n` bytes costs `⌊n / 136⌋ + 1` (one per block of the
padded message) for either function, and SHAKE256 one more per block read after the first; a call
of `π` or `π⁻¹` one. -/
def permCallsH : KSpecH.Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => m.calls
  | .inr (.inr _) => 1

/-- The answers: coins forwarded, the hash over the lazily sampled permutation, `π` and `π⁻¹`
the lazily sampled permutation. -/
noncomputable def kImplH : QueryImpl KSpecH (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => xofHashLanes (fun x ↦ lazyRandomPermutation (.forward x)) m
  | .inr (.inr q) => lazyRandomPermutation q

/-- A game with the hash oracle, run against the lazily sampled random permutation from no
edge. -/
noncomputable def runKH {α : Type} (G : OracleComp KSpecH α) : ProbComp α :=
  (simulateQ kImplH G).run' []

section SufCma

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (len : K → ℕ)
  (rd : K → List UInt8 → R₂)

/-- The two hashes as the hash oracle: Keccak-256 the first 32 bytes of the block on `.inl msg`,
read through `e₁`, and SHAKE256 of kind `k` the first `len k` bytes of the blocks on
`.inr (msg, (len k - 1) / 136)`, read through `rd k`. -/
def hashKH : QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp KSpecH)
  | .inl m => (fun block : RateBytes ↦ e₁ block.digest) <$>
      (liftM (KSpecH.query (.inr (.inl (.inl m)))) : OracleComp KSpecH RateBytes)
  | .inr (m, k) => (fun blocks : Fin ((len k - 1) / 136 + 1) → RateBytes ↦
        rd k (readBlocks (len k) (List.ofFn blocks)).toList) <$>
      (liftM (KSpecH.query (.inr (.inl (.inr (m, (len k - 1) / 136))))) :
        OracleComp KSpecH (Fin ((len k - 1) / 136 + 1) → RateBytes))

/-- The signing oracle with the hash oracle. -/
def signingOracleKH (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) :=
  QueryImpl.withLogging fun r ↦ simulateQ (hashKH e₁ len rd) (S.sign sk r)

/-- The RPM game with the hash oracle: an adversary that also queries the hash. -/
noncomputable def rpmGameH (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) : OracleComp KSpecH Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ (hashKH e₁ len rd) (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
      signingOracleKH e₁ len rd S sk) (main pk)).run
  let verified ← simulateQ (hashKH e₁ len rd) (S.verify pk forgery)
  return S.win log forgery && verified

/-- The RPM experiment with the hash oracle. -/
noncomputable def rpmExperimentH (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) : ProbComp Bool :=
  runKH (rpmGameH e₁ len rd S main)

end SufCma

end leanSphincs.Transfer
