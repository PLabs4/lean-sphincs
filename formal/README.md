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
  permutation model. An adversary that calls the permutation `q` times and asks for at most 715,800 signatures
  (1,480,000,000 for automated users) forges with probability at most `(q + 2^42) / 2^143` (`(q + 2^51) / 2^143`).
  The game counts the work of a run by kind: signing requests, the adversary's calls of the permutation, and
  the calls of key generation, of the signer and of the verification. A counting mode is the set of kinds
  charged to `q` (`Model/SufCma.lean`). The theorems are in the mode that charges the adversary's calls alone,
  and the same bounds hold in every mode that charges more.
  The terms `2^42` and `2^51` cover key generation, the verification and the signatures, each at the calls of a
  signature whose searches end early (`Proof/ShortSearches/`).
  **Todo:** remove the terms `2^42` and `2^51` (<https://eprint.iacr.org/2026/2626.pdf>).
- `costsStandardUsers` and `costsAutomatedUsers` (`Statements/Costs.lean`): key generation calls the permutation
  at most 282,639 times (2,315,255,808 for automated users), one signature at most 17,179,960,515 times (every
  search run to its limit of `2^32` attempts), one verification at most 839 times.
- `signingFastStandardUsers` and `signingFastAutomatedUsers` (`Statements/SigningCost.lean`): for a message fixed
  in advance, one signature after key generation is returned within 961,084 permutation calls (286,780 for
  automated users), except with probability `2^-144`.
  **Todo:** the same for every signature of a key.
- `correctness` (`Statements/Correctness.lean`): for a seed and a message that an adversary chooses after `q`
  calls of the permutation, the signer returns a signature and the verifier accepts it, except with probability
  `(q + 2^35)² / 2^508`.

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
