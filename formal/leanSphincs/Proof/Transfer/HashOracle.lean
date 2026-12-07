module

public import leanSphincs.Model.SufCma
public import leanSphincs.Model.TwoHashes

public import leanSphincs.Proof.Transfer.Defs
@[expose] public section

/-!
# The model with a hash oracle, a proof device

The statement's model has coins, `π` and `π⁻¹` and nothing else (`RandomPermutationOracles`): every
party hashes with Keccak-256 or SHAKE256 over `π`. The proofs reason with the hash as one more
oracle on the tagged inputs (`HashInput`: Keccak-256 on `.inl`, SHAKE256 on `.inr`), answered by the
sponge over the same lazily sampled permutation and read to 126 bytes (`KSpecH`, `kImplH`, `runKH`),
a hash of `n` bytes costing its `⌊n / 136⌋ + 1` permutation calls (`permCallsH`), and with the
SUF-CMA game over it (`SufCma.rpmGameH`). `Common.PiOnly` proves that the statement's games are
these games with each hash call expanded into its permutation calls, with one distribution and one
cost.

Changed from leanVM's `formal/common/Common/HashOracle.lean`, whose hash oracle is Keccak-256 with
its 32-byte digest: here it is the sponge of the two functions, read to 126 bytes
(`wideHashWith`), of which a scheme's Keccak-256 reads the first 32 and its SHAKE256 all
(`SufCma.hashKH`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **The hash over a permutation `π` of the lanes, read to 126 bytes**: absorb the input with its
function's padding, and read the first 126 bytes of the state. On `.inr msg` it is SHAKE256
(`shake256With`); on `.inl msg` its first 32 bytes are Keccak-256's digest (`keccak256With`). -/
def wideHashWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (msg : HashInput) :
    m WideBytes := do
  let state ← absorbWith π msg.first (msg.bytes.length / rate) (Vector.replicate 25 0) msg.bytes
  pure (squeeze126 state)

/-- The oracles of the model with a hash oracle: coins, the hash on tagged inputs (126 bytes), `π`
and `π⁻¹`. -/
abbrev KSpecH := unifSpec + ((HashInput →ₒ WideBytes) + permutationOracleSpec KeccakState)

/-- Calls of the permutation: a hash of `n` bytes costs `⌊n / 136⌋ + 1` (one per block of the
padded message) for either function, a call of `π` or `π⁻¹` one. -/
def permCallsH : KSpecH.Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => m.bytes.length / 136 + 1
  | .inr (.inr _) => 1

/-- The answers: coins forwarded, the hash over the lazily sampled permutation, `π` and `π⁻¹`
the lazily sampled permutation. -/
noncomputable def kImplH : QueryImpl KSpecH (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => wideHashWith (fun x ↦ lazyRandomPermutation (.forward x)) m
  | .inr (.inr q) => lazyRandomPermutation q

/-- A game with the hash oracle, run against the lazily sampled random permutation from no
edge. -/
noncomputable def runKH {α : Type} (G : OracleComp KSpecH α) : ProbComp α :=
  (simulateQ kImplH G).run' []

namespace SufCma

variable {R₁ R₂ Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (e₂ : WideBytes ≃ R₂)

/-- The two hashes as the hash oracle: Keccak-256 the first 32 bytes of the answer on `.inl msg`,
read through `e₁`, and SHAKE256 the answer on `.inr msg`, read through `e₂`. -/
def hashKH : QueryImpl (TwoHashSpec R₁ R₂) (OracleComp KSpecH)
  | .inl m => (fun w : WideBytes ↦ e₁ w.digest) <$>
      (liftM (KSpecH.query (.inr (.inl (.inl m)))) : OracleComp KSpecH WideBytes)
  | .inr m => e₂ <$> (liftM (KSpecH.query (.inr (.inl (.inr m)))) : OracleComp KSpecH WideBytes)

/-- The signing oracle with the hash oracle. -/
def signingOracleKH (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) :=
  QueryImpl.withLogging fun r ↦ simulateQ (hashKH e₁ e₂) (S.sign sk r)

/-- The RPM game with the hash oracle: an adversary that also queries the hash. -/
noncomputable def rpmGameH (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) : OracleComp KSpecH Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ (hashKH e₁ e₂) (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
      signingOracleKH e₁ e₂ S sk) (main pk)).run
  let verified ← simulateQ (hashKH e₁ e₂) (S.verify pk forgery)
  return S.win log forgery && verified

/-- The RPM experiment with the hash oracle. -/
noncomputable def rpmExperimentH (S : SchemeWithTwoHashes R₁ R₂ Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) : ProbComp Bool :=
  runKH (rpmGameH e₁ e₂ S main)

end SufCma

end Common
