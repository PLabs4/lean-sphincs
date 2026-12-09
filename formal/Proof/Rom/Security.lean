module

public import Proof.LifetimesH28

@[expose] public section

/-!
# The two keys in the random-oracle model

In the game of `Proof/Rom/Game.lean`, an adversary that itself makes at most `q` hash calls, in a game of at
most `q + 2^70` hash calls in all (key generation, the signer and the final verification included), forges with
probability at most `(q + 814) / 2^143`, for each of the two keys (`SecurityBits`).
The constant 814 is the 812 hash calls of one verification and 2.
-/

namespace leanSphincs

/-- The standard users' key has 143 bits of security in the random-oracle model, at the adversary's own count. -/
theorem standardUsers_rom :
    SecurityBits (.hyper18 (H := 28) (lay := 3) (low := 5) (b := 10) (k := 16) (a := 10) (N := 340_000)) 143 814 :=
  LifetimesH28.kept20_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) standardUsers_verifierHashCalls (by decide)

/-- The automated users' key has 143 bits of security in the random-oracle model, at the adversary's own count. -/
theorem automatedUsers_rom :
    SecurityBits (.hyper18 (H := 28) (lay := 3) (low := 5) (b := 18) (k := 16) (a := 10) (N := 32_610_000))
      143 814 :=
  LifetimesH28.kept28_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) automatedUsers_verifierHashCalls (by decide)

end leanSphincs
