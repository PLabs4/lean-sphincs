# Lean proof

To review the result, read three folders. `Proof/` is everything else.

| Folder | Content |
|---|---|
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/`](Scheme) | leanSphincs over the permutation, on bytes (`Spec.lean`), with Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |
| [`Statements/`](Statements) | The theorems below, about the scheme of `Scheme/Spec.lean`. |

The proofs run on another form of the scheme (`Proof/Generic/`); `Proof/Spec/` proves that it is the scheme of
`Scheme/Spec.lean` under the byte encoding of keys, messages and signatures.

## Theorems

- `standardUsers` and `automatedUsers` (`Statements/Security.lean`): strong unforgeability in the random
  permutation model, at 143 bits.
  The game counts the work of a run by kind: signing requests, the adversary's calls of the permutation, and
  the calls of key generation, of the signer and of the verification. A counting mode is the set of kinds
  charged to `q` (`Model/SufCma.lean`). The theorems are in the mode that charges the adversary's calls and
  the final verification: an adversary that asks for at most 340,000 signatures (32,610,000 for automated
  users) and whose calls of the permutation, with those of the verification of its forgery, are at most `q`
  forges with probability at most `q / 2^143`. Key generation and the signer are not charged. The same bound
  holds in every mode that charges more.
- `costsStandardUsers` and `costsAutomatedUsers` (`Statements/Costs.lean`): key generation calls the permutation
  at most 565,258 times (144,703,488 for automated users), one signature at most 17,179,940,477 times (every
  search run to its limit of `2^32` attempts), one verification at most 829 times.
- `signingFastStandardUsers` and `signingFastAutomatedUsers` (`Statements/SigningCost.lean`): for a message fixed
  in advance, one signature after key generation is returned within 267,017 permutation calls (266,742 for
  automated users), except with probability `2^-144`.
  **Todo:** the same for every signature of a key.
- `correctness` (`Statements/Correctness.lean`): for a seed and a message that an adversary chooses after `q`
  calls of the permutation, the signer returns a signature and the verifier accepts it, except with probability
  `(q + 2^35)² / 2^508`.
- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  running a computation against the lazily sampled random permutation of `Model/RandomPermutationModel.lean` gives
  the same output distribution (and the same probability for every event) as drawing a uniformly random bijection
  of `KeccakState` at the start and answering `π` and `π⁻¹` with it.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanSphincs.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/`.

`scripts/certificates.py regen` writes the certificates of `Proof/` again, byte for byte (Python 3.12 or later,
numpy).

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
