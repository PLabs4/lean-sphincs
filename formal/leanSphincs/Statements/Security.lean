module

public import leanSphincs.Proof.LifetimesH34
public import leanSphincs.Proof.Rpm.Headline

@[expose] public section

/-!
# leanSphincs: the security theorems

**The scheme.** `Params.hyper18` (`Scheme/Definitions.lean`): 18-byte hash values, a hypertree of three
layers of heights 22, 6 and 6, WOTS+C with 36 chains of length 16 and target sum 340, FORS with 18
trees of height 9. Two keys share the verifier: the hardware wallet keeps `2^9` leaves of the top layer
(`hardwareWalletKey`), the bots all `2^22` (`botsKey`). Each key is stated with its signature limit `N`.

**Random-oracle model** (`SecurityBits`, `Model/Game.lean`). The SUF-CMA game with Keccak-256 and
SHAKE256 as two independent random oracles: if every run makes at most `q ≥ 1` hash calls, the
adversary forges with probability at most `q / 2^143`. `q` counts every hash call of the game: the
adversary's own, key generation's, the signer's and the final verification's. The model's signer
recomputes its trees and may run its searches to their limits, so a run that asks for all `N`
signatures has, in the worst case, about `2^54` (hardware wallet) or `2^65` (bots) calls of honest work.

**Random-permutation model** (`SecurityBitsRpm`, `Model/GameRpm.lean`). Keccak-f[1600] is a random
permutation `π` that the adversary may also invert; both hashes are sponges over `π`. If the whole game
makes at most `Q ≥ 1` calls of `π` and `π⁻¹`, the adversary forges with probability at most
`Q / 2^143 + Q² / 2^509`. The `_rpmAdv` forms count only the adversary's own calls `q`: probability at
most `(q + slack) · 2^-143`, the slack covering the honest parties' worst case (`costsHardwareWallet`,
`costsBots`, `Statements/Costs.lean`).

**Obligations.** The scheme is stateless: the limit `N` is a condition of the game, not something the
signer enforces. The application must stop a key after `N` signatures.

**Not covered.** One key (no multi-user statement); classical adversaries only; messages of exactly
288 bits; the deterministic signer of the model (`Seeded.sign`); a uniformly random seed; no
machine-checked link between this model and an implementation.
-/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Common Common.SufCma

/-- The hardware wallet's key: `2^9` of the `2^22` leaves of the top layer, at most 715,800 signatures. -/
abbrev hardwareWalletKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)

/-- The bots' key: every leaf of the top layer, at most 1,480,000,000 signatures. -/
abbrev botsKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1_480_000_000)

/-! ## Random-oracle model -/

/-- The hardware wallet's key has 143 bits of security. -/
theorem hardwareWallet : SecurityBits hardwareWalletKey 143 :=
  LifetimesH34.kept21_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The bots' key has 143 bits of security. -/
theorem bots : SecurityBits botsKey 143 :=
  LifetimesH34.kept34_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ## Random-permutation model -/

/-- The hardware wallet's key has 143 bits in the random-permutation model. -/
theorem hardwareWallet_rpm : SecurityBitsRpm hardwareWalletKey 143 :=
  securityBitsRpm_of _ (by decide +kernel) hardwareWallet

/-- The bots' key has 143 bits in the random-permutation model. -/
theorem bots_rpm : SecurityBitsRpm botsKey 143 :=
  securityBitsRpm_of _ (by decide +kernel) bots

/-- The hardware wallet's key at the adversary's own count: `(q + 2^54) · 2^-143`. -/
theorem hardwareWallet_rpmAdv : StronglyUnforgeableRpm hardwareWalletKey (2 ^ 54) 143 :=
  stronglyUnforgeableRpm_of _ (by decide +kernel) hardwareWallet _ (by decide +kernel) (by norm_num)

/-- The bots' key at the adversary's own count: `(q + 2^65) · 2^-143`. -/
theorem bots_rpmAdv : StronglyUnforgeableRpm botsKey (2 ^ 65) 143 :=
  stronglyUnforgeableRpm_of _ (by decide +kernel) bots _ (by decide +kernel) (by norm_num)

end leanSphincs
