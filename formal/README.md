# Lean proof

The library `leanSphincs` has four parts:

* [`leanSphincs/Model/`](leanSphincs/Model) — the setting a reviewer must trust: the SUF-CMA game and
  bit security in the random-oracle model (`Game.lean`), the random-permutation model, Keccak-256 and
  SHAKE256 as sponges over a permutation, the game over it and its bit security (`RandomPermutation.lean`,
  `Keccak.lean`, `Shake.lean`, `SufCma.lean`, `TwoHashes.lean`, `GameRpm.lean`).
* [`leanSphincs/Scheme/`](leanSphincs/Scheme) — leanSphincs: its definitions and parameters
  (`Definitions.lean`, the key `Params.hyper18`), and the scheme over the permutation
  (`OverPermutation.lean`).
* [`leanSphincs/Statements/`](leanSphincs/Statements) — the headline theorems: security
  (`Security.lean`: `hardwareWallet`, `bots` at 143 bits in the random-oracle model, and their
  random-permutation forms), the honest parties' costs that bound their slack (`Costs.lean`:
  `costsHardwareWallet`, `costsBots`) and correctness (`Correctness.lean`).
* [`leanSphincs/Proof/`](leanSphincs/Proof) — everything else: the proofs, the certificates checked by
  the kernel, and the size and cost theorems (`Configurations.lean`).

To review the result, read `Model/`, `Scheme/` and `Statements/`.

## Checks

```sh
cd formal
lake exe cache get              # Mathlib's prebuilt files
lake build                      # every proof, every certificate, and the Keccak-256 / SHAKE256 known answers
lake build leanSphincs.AxiomsCheck   # the theorems use only propext, Classical.choice and Quot.sound
```

`lake build` also builds `leanSphincs/StatementsCheck.lean`, which fails if a headline statement, a security
definition or a parameter of the two keys is not the one written there. `python3 scripts/check.py` (from the
repository's root) compares that file with the figures of the page and checks the build's configuration.

`scripts/certificates.py regen` regenerates the certificates (`Proof/Certificates/H34`,
`Proof/LifetimesH34.lean`) byte for byte. It needs Python 3.12 or later and numpy, and regenerates
the same files on every platform.
