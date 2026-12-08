module

public import leanSphincs.Proof.Rpm.Headline

@[expose] public section

/-!
# leanSphincs: the security theorems

**The scheme.** `Params.hyper18` (`Scheme/Definitions.lean`): 18-byte hash values, a hypertree of three
layers of heights 22, 6 and 6, WOTS+C with 36 chains of length 16 and target sum 340, FORS with 18
trees of height 9. Two keys share the verifier: the standard users keep `2^9` leaves of the top layer
(`standardUsersKey`), the automated users all `2^22` (`automatedUsersKey`). Each key is stated with its signature limit `N`.

**The model** (`Model/RandomPermutationModel.lean`). Keccak-f[1600] is a uniformly random permutation
`π` that every party queries, the adversary in both directions (`π` and `π⁻¹`). Keccak-256 and
SHAKE256 are sponges over `π` (`Scheme/Keccak.lean`, `Scheme/Shake.lean`) and the algorithms of the
scheme run over `π` (`Rpm.rpmScheme`, `Scheme/OverPermutation.lean`).

**The statement** (`StronglyUnforgeable`, `Model/SufCma.lean`). In the SUF-CMA game (`forgeryGame`:
key generation, the adversary with the signing oracle, the verification of its forgery), an adversary
that itself makes at most `q` calls of `π` and `π⁻¹` and at most `N` signing requests forges with
probability at most `(q + slack) · 2^-143`. The slack, `2^54` (standard users) or `2^65` (automated users), covers
the honest parties' worst case, which is not charged to `q`: key generation, `N` signatures (the model's
signer recomputes its trees and may run its searches to their limits) and the verification
(`costsStandardUsers`, `costsAutomatedUsers`, `Statements/Costs.lean`).

**Obligations.** The scheme is stateless: the limit `N` is a condition of the game, not something the
signer enforces. The application must stop a key after `N` signatures.

**Not covered.** One key (no multi-user statement); classical adversaries only; messages of exactly
288 bits; the deterministic signer of the model (`Seeded.sign`); a uniformly random seed; no
machine-checked link between this model and an implementation.
-/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Model

/-- The standard users' key: `2^9` of the `2^22` leaves of the top layer, at most 715,800 signatures. -/
abbrev standardUsersKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)

/-- The automated users' key: every leaf of the top layer, at most 1,480,000,000 signatures. -/
abbrev automatedUsersKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1_480_000_000)

/-- The standard users' key has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹`
and at most 715,800 signing requests forges with probability at most `(q + 2^54) · 2^-143`. -/
theorem standardUsers :
    letI := standardUsersKey
    StronglyUnforgeable Rpm.rpmScheme signatureLimit (2 ^ 54) 143 :=
  stronglyUnforgeableRpm_of standardUsersKey standardUsers_rom _
    (by decide +kernel) (by norm_num)

/-- The automated users' key has 143 bits of security: an adversary making `q` calls of `π` and `π⁻¹` and at most
1,480,000,000 signing requests forges with probability at most `(q + 2^65) · 2^-143`. -/
theorem automatedUsers :
    letI := automatedUsersKey
    StronglyUnforgeable Rpm.rpmScheme signatureLimit (2 ^ 65) 143 :=
  stronglyUnforgeableRpm_of automatedUsersKey automatedUsers_rom _ (by decide +kernel) (by norm_num)

end leanSphincs
