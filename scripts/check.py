#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs pycryptodome, as evm/gen.py does)
    python3 scripts/check.py --write    writes the generated files instead of comparing them
    python3 scripts/check.py --built    records the Lean sources as built: run it after `lake build` succeeds

- the generated files are what their generators give now: the EVM verifier and its tests (evm/gen.py, from
  spec.py) and formal/StatementsCheck.lean (below, from the cost model);
- evm/gas.json measures that verifier with those tests (their hashes);
- the Lean sources are the ones built last (formal/BUILT), with no proof escape (`sorry`, an `axiom`,
  `native_decide`, ...), option that turns a check off, or notation or macro where none is known.

The proofs are checked by `lake build`, not here. formal/StatementsCheck.lean states the security level, the
limits, the parameters, the size and the costs to Lean, which fails to build if a theorem or a definition differs.
"""

import glob
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "evm")]
import gen
import scheme as S

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


# ---------------------------------------------------------------- formal/: what Lean is asked to build


def lean_code(text):
    """Lean source without its comments (nested /- ... -/ blocks, doc comments included, and -- lines) and with its
    string literals emptied: a comment mark inside a string is not a comment."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text.startswith(("'\"'", "'\\\"'"), i):          # the character literal of a quote
            i += 3 if text[i + 1] == '"' else 4
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


FORMAL = os.path.join(ROOT, "formal")
sources = {}
for path in sorted(glob.glob(os.path.join(FORMAL, "**", "*.lean"), recursive=True)):
    if "/.lake/" not in path:
        sources[os.path.relpath(path, FORMAL)] = lean_code(open(path).read())

# formal/BUILT records the sources of the last build that succeeded (--built)
built = hashlib.sha256("".join(path + "\0" + text for path, text in sorted(sources.items())).encode()).hexdigest() + "\n"
if "--built" in sys.argv:
    open(os.path.join(FORMAL, "BUILT"), "w").write(built)
    sys.exit(0)
check(os.path.exists(os.path.join(FORMAL, "BUILT")) and read("formal", "BUILT") == built,
      "formal/ changed since the build that formal/BUILT records: build it, then `scripts/check.py --built`")

# no proof escape, no option that turns a check off, and the commands that can change what a text means only where
# they are known to be
OPTIONS = {"Elab.async", "allowUnsafeReducibility", "backward.isDefEq.respectTransparency", "exponentiation.threshold",
           "linter.constructorNameAsVariable", "linter.unusedSectionVars", "linter.unusedSimpArgs", "linter.unusedVariables",
           "maxHeartbeats", "maxRecDepth"}
ESCAPES = (r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|implemented_by|extern|axiom|unsafe|skipKernelTC|addDecl\w*)\b"
           r"|(\+native)\b|(#exit)\b")
META = r"^\s*(?:(?:local|scoped|private|protected)\s+)*(notation|macro|macro_rules|syntax|elab|elab_rules|infix[lr]?|prefix|postfix|run_cmd|run_elab|run_meta|initialize|builtin_initialize)\b"
META_IN = {"Proof/Transfer/CostCombinators.lean": {"notation"}, "Proof/Transfer/PiOnly.lean": {"notation"},
           "Proof/Transfer/TwoOracles.lean": {"notation"},
           "Proof/Transfer/Lanes.lean": {"macro"}, "AxiomsCheck.lean": {"run_cmd"},
           "StatementsCheck.lean": {"run_cmd"}}
OPAQUE_IN = {"Proof/Seed/Model.lean", "Proof/GraphView/Sampling.lean", "Proof/LazyRun/GraphSampling.lean"}
SURFACE = ("Model/", "Scheme/", "Statements/")
for path, text in sources.items():
    for found in re.findall(ESCAPES, text):
        word = next(x for x in found if x)
        if not (word == "skipKernelTC" and path == "StatementsCheck.lean"):     # where it is tested, not set
            check(False, f"formal/{path}: `{word}`")
    for option in set(re.findall(r"\bset_option\s+([\w.]+)", text)) - OPTIONS:
        check(False, f"formal/{path}: set_option {option}")
    for command in set(re.findall(META, text, re.M)) - META_IN.get(path, set()):
        check(False, f"formal/{path}: `{command}` (a command that can change what the text means)")
    if re.search(r"\bopaque\b", text) and path not in OPAQUE_IN:
        check(False, f"formal/{path}: `opaque`")
    if path.startswith(SURFACE):
        # what a reader of the statements relies on: no instance or notation slipped in
        for found in re.findall(r"\blocal\s+instance\b|\battribute\s*\[[^\]]*\]|\bopen\b[^\n]*\bin\b", text):
            if found not in ("attribute [irreducible]", "open Rpm.Cost in"):
                check(False, f"formal/{path}: `{found}`")

# ---------------------------------------------------------------- the generated files

# formal/StatementsCheck.lean is scripts/StatementsCheck.lean.in with the model's figures in place of its @NAME@.
standard, automated = S.PROFILES


def parameters(key, profile):
    fields = dict(signatureLimit=S.LIMITS[profile["kept"]], totalHeight=S.HEIGHT, numLayers=len(S.LAYERS), lowerHeight=S.LOWER[0],
                  subtreeHeight=S.reach(profile["kept"]), forsTrees=S.FORS_TREES, forsHeight=S.FORS_HEIGHT, hashBytes=S.N,
                  numChains=S.CHAINS, winternitzBits=S.CHAIN_LENGTH.bit_length() - 1, targetSum=S.TARGET_SUM)
    return "".join(f"example : @leanSphincs.Params.{f} leanSphincs.{key} = {v} := rfl\n" for f, v in fields.items())


figures = {
    "BITS": S.BITS, "MESSAGE_BITS": 8 * S.MESSAGE, "SIZE": S.SIZE, "VERIFY": S.VERIFY,
    "KEYGEN_STANDARD": S.keygen(standard["kept"]), "KEYGEN_AUTOMATED": S.keygen(automated["kept"]),
    "KEYGEN_CALLS_STANDARD": S.keygen_calls(standard["kept"]), "KEYGEN_CALLS_AUTOMATED": S.keygen_calls(automated["kept"]),
    "LIMIT_STANDARD": S.LIMITS[standard["kept"]], "LIMIT_AUTOMATED": S.LIMITS[automated["kept"]],
    "PARAMETERS": parameters("standardUsersKey", standard) + "\n" + parameters("automatedUsersKey", automated),
}
statements = read("scripts", "StatementsCheck.lean.in")
for name, value in figures.items():
    statements = statements.replace("@%s@" % name, str(value))

generated = {"formal/StatementsCheck.lean": statements}     # path: the text its generator gives
generated["evm/src/LeanSphincs.sol"], generated["evm/test/LeanSphincs.t.sol"] = gen.sources()

if "--write" in sys.argv:
    for path, text in generated.items():
        if not os.path.exists(os.path.join(ROOT, path)) or read(path) != text:
            open(os.path.join(ROOT, path), "w").write(text)
            print("written:", path)
    sys.exit(0)

for path, text in generated.items():
    now = read(path) if os.path.exists(os.path.join(ROOT, path)) else ""
    if now != text:
        lines = [(i + 1, a.strip()[:80], b.strip()[:80]) for i, (a, b) in enumerate(zip(now.split("\n"), text.split("\n"))) if a != b]
        where = "line %d has `%s`, its generator gives `%s`" % lines[0] if lines else "the lengths differ"
        check(False, f"{path} is stale ({where}): `scripts/check.py --write`")

# the gas is measured on the verifier and the tests that are here
gas = json.loads(read("evm", "gas.json"))
check(gas["verifier_sha256"] == gen.file_sha256("src", "LeanSphincs.sol")
      and gas["test_sha256"] == gen.file_sha256("test", "LeanSphincs.t.sol"),
      "evm/gas.json was measured on another verifier or other tests: `evm/gen.py --measure`")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: the generated files are current, evm/gas.json measures this verifier, formal/ is built and has no proof escape")
