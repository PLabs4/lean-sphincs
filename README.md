# leanSphincs

A stateless hash-based signature for Ethereum: FORS under a hypertree of WOTS+C keys (FIPS 205 layout),
Keccak-256, with a Lean 4 proof of its security.

- Specification: [paper/leanSphincs.pdf](paper/leanSphincs.pdf), from [leanSphincs.tex](paper/leanSphincs.tex)
- Executable specification: [spec.py](spec.py), pure Python (`python3 spec.py` signs and verifies one message, in a few minutes)
- Proof: [formal/](formal), in Lean 4 (see [formal/README.md](formal/README.md))
- EVM verifier: [evm/](evm), generated with its tests from spec.py by `evm/gen.py` (`cd evm && forge test` runs them)

The Python tools and the EVM generator take the parameters from spec.py. After a change (Python needs pycryptodome):

```sh
python3 scripts/check.py --write     # the verifier, its tests, the statements Lean checks
python3 evm/gen.py --measure         # the gas of the verifier (needs Foundry)
(cd paper && pdflatex leanSphincs.tex && pdflatex leanSphincs.tex)   # the article
cd formal && lake exe cache get && lake build && cd .. && python3 scripts/check.py --built
python3 scripts/check.py             # fails if a generated file or the recorded build is stale
```

MIT or Apache-2.0.
