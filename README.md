# leanSphincs

A stateless hash-based signature for Ethereum: FORS under a hypertree of WOTS+C keys (FIPS 205 layout),
Keccak-256, with a Lean 4 proof of its security.

- Specification: [leanSphincs.pdf](leanSphincs.pdf), from [leanSphincs.tex](leanSphincs.tex) (`pdflatex -output-directory=.build leanSphincs.tex`, then copy the PDF here)
- Executable specification: [spec.py](spec.py), pure Python (`python3 spec.py` signs and verifies one message, in a minute or two)
- Proof: [formal/](formal) (`cd formal && lake build`)
- EVM verifier: [evm/](evm), generated and tested by `evm/gen.py`
- Checks: `python3 scripts/check.py` (the cost model against the measured gas, spec.py and formal/)

MIT or Apache-2.0.
