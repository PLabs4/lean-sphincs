module

public import Proof.SeedGame.Bound

@[expose] public section

/-! # Proof of seed: the theorem -/

namespace leanSphincs.SeedGame

variable [Params]

/-- Proof of seed, 250 bits: an adversary given the public key, the two random oracles and a signing
oracle outputs a seed `x` with `Gen(x) = pk` with probability at most `q / 2^250`, if every run of the
game makes at most `q` hash queries in total. `x` may be the seed of the key itself. -/
theorem seed_secure : SeedSecure 250 := seedSecure_250

end leanSphincs.SeedGame
