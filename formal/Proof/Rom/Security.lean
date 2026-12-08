module

public import Proof.LifetimesH34

@[expose] public section

/-!
# The two keys in the random-oracle model

In the game of `Proof/Rom/Game.lean`, an adversary that itself makes at most `q` hash calls, in a game of at
most `q + 2^70` hash calls in all (key generation, the signer and the final verification included), forges with
probability at most `(q + 824) / 2^143`, for each of the two keys (`SecurityBits`).
The constant 824 is the 822 hash calls of one verification and 2.
-/

namespace leanSphincs

/-- The standard users' key has 143 bits of security in the random-oracle model, at the adversary's own count. -/
theorem standardUsers_rom :
    SecurityBits (.hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)) 143 824 :=
  LifetimesH34.kept21_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) standardUsers_verifierHashCalls (by decide)

/-- The automated users' key has 143 bits of security in the random-oracle model, at the adversary's own count. -/
theorem automatedUsers_rom :
    SecurityBits (.hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1_480_000_000))
      143 824 :=
  LifetimesH34.kept34_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) automatedUsers_verifierHashCalls (by decide)

end leanSphincs
