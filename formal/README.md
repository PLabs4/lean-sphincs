# Lean proof

To review the result, read three folders. `Proof/` is everything else.

| Folder | Content |
|---|---|
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability, the cost of signing. |
| [`Scheme/`](Scheme) | leanSphincs over the permutation, on bytes (`Spec.lean`), with Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |
| [`Statements/`](Statements) | The theorems below. |

**In progress.** The theorems are still stated on the proofs' form of the scheme (`Proof/Generic/`), not yet on
`Scheme/Spec.lean`. The bridge between the two (`Proof/Spec/`) is proved for key generation and for the verifier;
the signer is open, in files the library does not import. The cost figures below are those of the proofs' signer,
which hashes more than the one of `Spec.lean`.

## Theorems

- `standardUsers` and `automatedUsers` (`Statements/Security.lean`): strong unforgeability in the random
  permutation model. An adversary that calls the permutation `q` times and asks for at most 715,800 signatures
  (1,480,000,000 for automated users) forges with probability at most `(q + 2^54) / 2^143` (`(q + 2^65) / 2^143`).
  **Todo:** remove the slack terms `2^54` and `2^65` from these bounds (see
  <https://eprint.iacr.org/2026/2626.pdf>).
- `costsStandardUsers` and `costsAutomatedUsers` (`Statements/Costs.lean`): bounds on the permutation calls of key
  generation, of a signature in the worst case and of a verification. The terms `2^54` and `2^65` cover them.
- `signingFastStandardUsers` and `signingFastAutomatedUsers` (`Statements/SigningCost.lean`): for a message fixed
  in advance, one signature after key generation is returned within 1,051,977 permutation calls (377,673 for
  automated users), except with probability `2^-144`.
  **Todo:** the same for every signature of a key, with messages chosen by an adversary (a union bound over
  715,800 messages fixed in advance only gives about `2^-124`).
- `correctness` (`Statements/Correctness.lean`): a signature the signer returns is accepted.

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
