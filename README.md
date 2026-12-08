# leanSphincs

A stateless hash-based signature for Ethereum: FORS under a hypertree of WOTS+C keys (FIPS 205 layout),
Keccak-256, with a Lean 4 proof of its security.

- Specification: [formal/Scheme/Spec.lean](formal/Scheme/Spec.lean), in Lean 4.
- Proof: [formal/](formal), in Lean 4 (see [formal/README.md](formal/README.md))
- EVM verifier: [evm/](evm), generated with its tests from spec.py by `evm/gen.py` (`cd evm && forge test` runs them)

MIT or Apache-2.0.
