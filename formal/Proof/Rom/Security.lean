module

public import Proof.LifetimesH34

@[expose] public section

/-!
# The two keys in the random-oracle model

In the game of `Proof/Rom/Game.lean`, an adversary whose runs make at most `q ≥ 1` hash calls, the honest
parties' included, forges with probability at most `q / 2^143`, for each of the two keys.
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
