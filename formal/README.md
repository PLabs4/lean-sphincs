# Lean proof

To review the result, read three folders. `Proof/` is everything else.

| Folder | Content |
|---|---|
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability. |
| [`Scheme/`](Scheme) | leanSphincs over the permutation, on bytes (`Spec.lean`, 317 lines), with Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |
| [`Statements/`](Statements) | The theorems below. |

## Theorems

- `standardUsers` and `automatedUsers` (`Statements/Security.lean`): strong unforgeability in the random
  permutation model. An adversary that calls the permutation `q` times and asks for at most 715,800 signatures
  (1,480,000,000 for automated users) forges with probability at most `(q + 2^54) / 2^143` (`(q + 2^65) / 2^143`).
- `costsStandardUsers` and `costsAutomatedUsers` (`Statements/Costs.lean`): the permutation calls of key
  generation, of a signature in the worst case and of a verification. The terms `2^54` and `2^65` cover them.
- `signingFastStandardUsers` and `signingFastAutomatedUsers` (`Statements/SigningCost.lean`): for every message,
  the signer returns a signature within 1,051,977 permutation calls (377,673 for automated users), except with
  probability `2^-144`.
- `correctness` (`Statements/Correctness.lean`): a signature the signer returns is accepted.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems use only `propext`, `Classical.choice` and `Quot.sound`),
`StatementsCheck.lean` (the statements and the model are the ones written there) and the known answers of
`Tests/`.

`scripts/certificates.py regen` writes the certificates of `Proof/` again, byte for byte (Python 3.12 or later,
numpy).

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
