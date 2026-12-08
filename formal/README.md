# Lean proof

The library `leanSphincs` has four parts:

* [`leanSphincs/Model/`](leanSphincs/Model) — the setting a reviewer must trust, in four files: the random
  permutation model (`RandomPermutationModel.lean`: the oracles `π` and `π⁻¹`, their lazy sampling, the run of
  a computation in the model and its cost in permutation calls), a signature scheme over those oracles
  (`SignatureScheme.lean`), correctness (`Correctness.lean`) and strong unforgeability (`SufCma.lean`: the
  forgery game, the cost of an adversary and the security notion, probability at most `(q + slack) · 2^-bits`
  for every adversary making at most `q` permutation calls and at most `maxSignings` signing requests).
* [`leanSphincs/Scheme/`](leanSphincs/Scheme) — leanSphincs: its definitions and parameters
  (`Definitions.lean`, the key `Params.hyper18`), forgeries and signing transcripts (`Forgery.lean`), its
  hashes over a permutation (`Keccak.lean`: Keccak-f[1600] and Keccak-256; `Shake.lean`: SHAKE256;
  `DigestBytes.lean`, `TwoHashes.lean`) and the scheme over the model's permutation (`OverPermutation.lean`).
* [`leanSphincs/Statements/`](leanSphincs/Statements) — the headline theorems: security
  (`Security.lean`: the two keys and `standardUsers`, `automatedUsers`, 143 bits in the random permutation model), the
  honest parties' costs that bound the slack of the two (`Costs.lean`: `costsStandardUsers`, `costsAutomatedUsers`) and
  correctness (`Correctness.lean`).
* [`leanSphincs/Proof/`](leanSphincs/Proof) — everything else: the proofs, first in the random-oracle model
  (its game is `Proof/Rom/Game.lean`, the two keys' theorems `Proof/Rom/Security.lean`), then carried to the
  random permutation model (`Proof/Transfer/`, `Proof/Rpm/`), the certificates checked by the kernel, and the
  size and cost theorems (`Configurations.lean`).

To review the result, read `Model/`, `Scheme/` and `Statements/`.

The namespaces: `leanSphincs.Model` (the four files of `Model/`), `leanSphincs` (the scheme, the keys and the
headline theorems), `leanSphincs.Keccak` (Keccak-f[1600], Keccak-256 and SHAKE256), `leanSphincs.Rpm` (the scheme
over the permutation and its costs), `leanSphincs.Transfer` (schemes with two hashes and the transfer from two
random oracles to the sponges over a random permutation) and `leanSphincs.Lanes` (a Keccak state as lanes and as
bytes).

The Keccak, sponge and random-permutation models (`Scheme/Keccak.lean`, `Model/RandomPermutationModel.lean`, `Proof/Transfer/`) and parts of the scheme's proofs are adapted from leanVM's `formal/` (commit `b7a107256`; the Keccak-256 vectors of `Tests/Vectors.lean` from commit `a40855fd`).

## Checks

```sh
cd formal
lake exe cache get              # Mathlib's prebuilt files
lake build                      # every proof, every certificate, and the Keccak-256 / SHAKE256 known answers
lake build leanSphincs.AxiomsCheck   # the theorems use only propext, Classical.choice and Quot.sound
```

`lake build` also builds `leanSphincs/StatementsCheck.lean`, which fails if a headline statement, a definition
of the model or a parameter of the two keys is not the one written there. `python3 scripts/check.py` (from the
repository's root) compares that file with the figures of the cost model and checks the build's configuration.

`scripts/certificates.py regen` regenerates the certificates (`Proof/Certificates/H34`,
`Proof/LifetimesH34.lean`) byte for byte. It needs Python 3.12 or later and numpy, and regenerates
the same files on every platform.
