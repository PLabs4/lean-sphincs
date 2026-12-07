module

public import leanSphincs.Model.Game
public import leanSphincs.Scheme.OverPermutation

@[expose] public section

/-!
# The security notions in the random-permutation model

Keccak-f[1600] is a uniformly random permutation `π` that the adversary may query in both
directions (`Model/RandomPermutation.lean`); every hash of the scheme is a sponge over `π`
(`Scheme/OverPermutation.lean`, `Rpm.rpmScheme`); the game is the SUF-CMA game over `π`
(`Model/SufCma.lean`, `forgeryGame`). The scheme over `π` reads SHAKE256 to 126 bytes, which the
key's parameters must give (`shakeOutputBits = 8 · 126`): each notion asks for it.
-/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Common Common.SufCma

/-- `bits` bits in the random-permutation model: every adversary whose game (its own calls and the
honest parties') makes at most `Q ≥ 1` calls of `π` and `π⁻¹` on every path forges with probability
at most `Q / 2^bits + Q² / 2^509`. -/
def SecurityBitsRpm (P : Params) (bits : ℕ) : Prop :=
  letI := P
  ∃ hshake : shakeOutputBits = 8 * 126, ∀ Q : ℕ, 1 ≤ Q →
    ∀ adversary : PublicKey →
        OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Forgery,
      QueryCostAtMost (forgeryGame (Rpm.rpmScheme hshake) adversary) permutationCallCost Q →
        Pr{let b ← runWithRandomPermutation (forgeryGame (Rpm.rpmScheme hshake) adversary)}[
          b = true] ≤
          (Q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509

/-- The form at the adversary's own count: an adversary that itself makes at most `q` calls of `π` and
`π⁻¹` and at most `N` signing requests forges with probability at most `(q + slack) · 2^-bits`. -/
def StronglyUnforgeableRpm (P : Params) (slack bits : ℕ) : Prop :=
  letI := P
  ∃ hshake : shakeOutputBits = 8 * 126,
    StronglyUnforgeable (Rpm.rpmScheme hshake) signatureLimit slack bits

end leanSphincs
