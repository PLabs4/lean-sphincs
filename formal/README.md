# Lean4 proof

To review the result, read the following three folders.

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below), of LeanSphincs. |
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/`](Scheme) | The specification of leanSphincs, and the specs of Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |

The proofs run on another form of the scheme (`Proof/Generic/`); `Proof/Spec/` proves that it is the scheme of
`Scheme/Spec.lean` under the byte encoding of keys, messages and signatures.

## Theorems

### Theorems about the scheme

- `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random
  permutation model, at 143 bits. See below for nuances on the bit-security notion.
- `correctness` (`Statements/Correctness.lean`): for a seed and a message, the signer returns a valid signature, except
  with negligible probability.
- `fixedCostsStandardUsers` and `fixedCostsAutomatedUsers` (`Statements/Costs.lean`): worst-case costs of key
  generation and of verification.
- `signingCostStandardUsers` and `signingCostAutomatedUsers` (`Statements/Costs.lean`): signing is fast. An
  adversary sees the public key of a uniform seed, makes `q` calls of `π` and `π⁻¹` and asks for up to the
  signature limit of signatures (340,000 / 32,610,000), then chooses a message; the signer signs it within 289,468 /
  297,222 calls of `π`, except with probability `(q + 1) · 2^-144`.

### Theorems about the model

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition is their Definition 5, and our counting mode is their `{q_H, q_Ver}`. In their most conservative mode,
`{q_H}`, our bound becomes `(q + 829) / 2^143`.

In particular, the `unforgeabilityStandardUsers` theorem shows that an adversary forges with probability at most `q /
2^143`, where `q` counts calls of Keccak-f in both directions (`π` and `π⁻¹`).

In our theorem, `q` also includes the 829 calls of `π` that verify the forgery (`q_Ver` from the paper). For more
details on our counting mode, see `QueryKind`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanSphincs.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/`.

`python3 scripts/certificates.py regen` regenerates every certificate file in `Proof/Certificates/H28/`
(`B28` at 32,610,000 signatures, `B20` at 340,000 signatures including its tail heavy cover) and
`Proof/LifetimesH28.lean`, byte for byte, overwriting only the files it writes (requires Python 3.12 or later
and `numpy`; accepts `[ROOT]` and `--jobs N`).

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
