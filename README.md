# leanSphincs

A stateless hash-based signature for Ethereum: FORS under a hypertree of WOTS+C keys (FIPS 205 layout),
Keccak-256, with a Lean 4 proof of its security.

- Specification: [parameters.pdf](parameters.pdf), from [parameters.tex](parameters.tex) (`pdflatex -output-directory=.build parameters.tex`, then copy the PDF here)
- Page: https://sphincs.art/shipping-7d476705a2b6a3e8/
- Proof: [formal/](formal) (`cd formal && lake build`)
- EVM verifier: [evm/](evm), generated and tested by `evm/gen.py`
- Checks: `python3 scripts/check.py` (the page's data against the model, the measured gas and formal/)

MIT or Apache-2.0.
