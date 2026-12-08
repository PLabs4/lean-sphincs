module

public import leanSphincs.Proof.LifetimesH34

@[expose] public section

/-!
# The two keys in the random-oracle model

The random-oracle theorems of the two keys of `Statements/Security.lean`, written with their
parameters: in the game of `Proof/Rom/Game.lean` (Keccak-256 and SHAKE256 two independent random
oracles), an adversary whose runs make at most `q ≥ 1` hash calls, the honest parties' included,
forges with probability at most `q / 2^143` (`SecurityBits`). `Proof/Rpm/` carries them to the
random-permutation model, where the headline theorems are stated.
-/

namespace leanSphincs

/-- The standard users' key has 143 bits of security in the random-oracle model. -/
theorem standardUsers_rom :
    SecurityBits (.hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)) 143 :=
  LifetimesH34.kept21_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The automated users' key has 143 bits of security in the random-oracle model. -/
theorem automatedUsers_rom :
    SecurityBits (.hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1_480_000_000)) 143 :=
  LifetimesH34.kept34_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end leanSphincs
