module

public import leanSphincs.Proof.SeedGame.Bound

@[expose] public section

/-!
# Proof of seed: the theorem

The game and `SeedSecure` are in `SeedGame/Statement.lean`. The proof is in the other files of
`SeedGame/`.
-/

namespace leanSphincs.SeedGame

variable [Params]

/-- **Proof of seed: 250 bits.** In every configuration, an adversary given the public key, the two
random oracles (Keccak-256 and SHAKE256) and a signing oracle outputs a seed `x` with `Gen(x) = pk`
with probability at most `q / 2^250`, if every run of the game makes at most `q` hash queries in
total, to either oracle (the adversary's, and those of key generation, of signing and of the final
`Gen(x)`). The seed is the one `Gen` takes
(`Seeded.keygenFromSeed`), and `x` may be that seed itself. -/
theorem seed_secure : SeedSecure 250 := seedSecure_250

end leanSphincs.SeedGame
