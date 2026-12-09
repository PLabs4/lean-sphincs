These EVM tools take the parameters from [scripts/scheme.py](../scripts/scheme.py). After a change (Python needs pycryptodome):

```sh
python3 scripts/check.py --write     # the verifier, its tests, the statements Lean checks
python3 evm/gen.py --measure         # the gas of the verifier (needs Foundry)
cd formal && lake exe cache get && lake build && cd .. && python3 scripts/check.py --built
python3 scripts/check.py             # fails if a generated file or the recorded build is stale
```
