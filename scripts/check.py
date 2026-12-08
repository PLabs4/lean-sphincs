#!/usr/bin/env python3
"""Checks that the figures of the cost model are the ones their sources state. Exits 1 and lists what differs.

    python3 scripts/check.py            (--write: also writes formal/leanSphincs/StatementsCheck.lean from the model)

- `scripts/scheme.py --json` runs and reports the measured gas;
- evm/gas.json measures the verifier and the tests that are committed (their hashes), of this parameter set, and
  spec.py, whose signatures evm/gen.py tests the verifier on, is of the model's parameter set and signature size;
- formal/ is built as this script expects: the toolchain, the build file (targets, roots, options) and the
  dependencies' revisions are the pinned ones, every file of the library is compiled, and no source has a proof
  escape (`sorry`, an `axiom`, `native_decide`, ...), an option that turns a check off, or a notation, macro or
  instance where none is known;
- formal/leanSphincs/StatementsCheck.lean is, byte for byte, the text written here from the model's figures: Lean
  itself then compares it with the headline theorems, the security definitions and the two keys' parameters,
  limits, size and costs, and fails to build if one differs; formal/leanSphincs/AxiomsCheck.lean, which pins the
  axioms, is the file this script knows.

It reads the sources; it does not run Lean. The proofs are checked by `lake build` (formal/README.md), which
builds the two check files with the rest. What a statement means is still what formal/leanSphincs/Model and
Scheme define: this script cannot read that for anyone.
"""

import glob
import hashlib
import json
import os
import re
import subprocess
import sys
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import scheme as S

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


def sha256(*path):
    return hashlib.sha256(open(os.path.join(ROOT, *path), "rb").read()).hexdigest()


# ---------------------------------------------------------------- the cost model and the verifier

out = subprocess.run([sys.executable, os.path.join(HERE, "scheme.py"), "--json"], capture_output=True, text=True, check=True).stdout
check(json.loads(out)["gas"]["execution"] == json.loads(read("evm", "gas.json"))["execution_gas"], "scripts/scheme.py does not report the measured gas")

gas = json.loads(read("evm", "gas.json"))
check(gas["verifier"] == "LeanSphincs", "evm/gas.json measures another verifier")
sol = read("evm", "src", "LeanSphincs.sol")
check("layers of heights %s (top first), FORS %dx%d" % (" + ".join(map(str, S.LAYERS)), S.FORS_TREES, S.FORS_HEIGHT) in sol
      and "%d chains of length %d, target sum %d" % (S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM) in sol
      and "Verifies a %d-byte signature" % S.SIZE in sol,
      "the verifier's source is of another parameter set")
check(gas.get("verifier_sha256") == sha256("evm", "src", "LeanSphincs.sol"), "evm/gas.json was measured on another source of the verifier")
check(gas.get("test_sha256") == sha256("evm", "test", "LeanSphincs.t.sol"), "evm/gas.json was measured with other tests")
check(gas["execution_gas"] == max(gas["execution_gas_of_each_vector"] + [gas["execution_gas_sample"]["largest"]]),
      "evm/gas.json: execution gas")

sys.path.insert(0, ROOT)
import spec
check((spec.N, spec.LAYERS[::-1], spec.K, spec.A, spec.V, spec.W, spec.T, spec.SIG)
      == (S.N, S.LAYERS, S.FORS_TREES, S.FORS_HEIGHT, S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM, S.SIZE),
      "spec.py, whose signatures evm/gen.py tests the verifier on, is of another parameter set or size than the model")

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
check(sources, "formal/: no Lean source")

# the toolchain, the build file and the dependencies: nothing that turns a check off, nothing unpinned
TOOLCHAIN = "leanprover/lean4:v4.36.0\n"
MANIFEST_SHA256 = "51f03f21f797482aef2deb2cbdaf51bab6253b7c08789753634aadcb803cd509"
LAKEFILE = {
    "name": "leansphincs", "version": "0.1.0", "defaultTargets": ["leanSphincs", "Tests"],
    "require": [{"name": "VCVio", "git": "https://github.com/Verified-zkEVM/VCVio.git",
                 "rev": "f1e63c780de398fb62206dd5890f27e1ad64e0e6"}],
    "lean_lib": [
        {"name": "leanSphincs", "roots": ["leanSphincs", "leanSphincs.AxiomsCheck", "leanSphincs.StatementsCheck"],
         "leanOptions": {"autoImplicit": False, "relaxedAutoImplicit": False,
                         "weak": {"linter": {"unusedSectionVars": False, "concreteInstances": False}}}},
        {"name": "Tests", "globs": ["Tests.+"],
         "leanOptions": {"warningAsError": True, "autoImplicit": False, "relaxedAutoImplicit": False,
                         "pp": {"unicode": {"fun": True}}}},
    ],
}
check(read("formal", "lean-toolchain") == TOOLCHAIN, "formal/lean-toolchain is not " + TOOLCHAIN.strip())
check(tomllib.loads(read("formal", "lakefile.toml")) == LAKEFILE,
      "formal/lakefile.toml is not the build this script knows (targets, roots, options, dependencies)")
check(sha256("formal", "lake-manifest.json") == MANIFEST_SHA256, "formal/lake-manifest.json: the dependencies' revisions changed")

# every file of the library is compiled: leanSphincs.lean imports it, or it is one of the two check files
ROOTS = ("leanSphincs/AxiomsCheck.lean", "leanSphincs/StatementsCheck.lean")
imported = {m.replace(".", "/") + ".lean" for m in re.findall(r"^public import (leanSphincs\.[\w.]+)$", sources.get("leanSphincs.lean", ""), re.M)}
for path in sources:
    if path.startswith("leanSphincs/") and path not in imported and path not in ROOTS:
        check(False, f"formal/{path} is not imported by leanSphincs.lean: Lean never compiles it")
for path in ROOTS:
    check(path in sources, f"formal/{path} is missing")

# no proof escape, no option that turns a check off, and the commands that can change what a text means only where
# they are known to be
OPTIONS = {"Elab.async", "allowUnsafeReducibility", "backward.isDefEq.respectTransparency", "exponentiation.threshold",
           "linter.constructorNameAsVariable", "linter.unusedSectionVars", "linter.unusedSimpArgs", "linter.unusedVariables",
           "maxHeartbeats", "maxRecDepth"}
ESCAPES = (r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|implemented_by|extern|axiom|unsafe|skipKernelTC|addDecl\w*)\b"
           r"|(\+native)\b|(#exit)\b")
META = r"^\s*(?:(?:local|scoped|private|protected)\s+)*(notation|macro|macro_rules|syntax|elab|elab_rules|infix[lr]?|prefix|postfix|run_cmd|run_elab|run_meta|initialize|builtin_initialize)\b"
META_IN = {"leanSphincs/Proof/Transfer/CostCombinators.lean": {"notation"}, "leanSphincs/Proof/Transfer/PiOnly.lean": {"notation"},
           "leanSphincs/Proof/Transfer/TwoOracles.lean": {"notation"},
           "leanSphincs/Proof/Transfer/Lanes.lean": {"macro"}, "leanSphincs/AxiomsCheck.lean": {"run_cmd"},
           "leanSphincs/StatementsCheck.lean": {"run_cmd"}}
OPAQUE_IN = {"leanSphincs/Proof/Seed/Model.lean", "leanSphincs/Proof/GraphView/Sampling.lean", "leanSphincs/Proof/LazyRun/GraphSampling.lean"}
SURFACE = ("leanSphincs/Model/", "leanSphincs/Scheme/", "leanSphincs/Statements/")
for path, text in sources.items():
    for found in re.findall(ESCAPES, text):
        word = next(x for x in found if x)
        if not (word == "skipKernelTC" and path == "leanSphincs/StatementsCheck.lean"):     # where it is tested, not set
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

# ---------------------------------------------------------------- formal/: what the theorems state
#
# leanSphincs/StatementsCheck.lean pins the headline statements, the security definitions and the keys' parameters
# inside Lean (it fails to build if one differs), and leanSphincs/AxiomsCheck.lean pins their axioms. Here: the first
# is the text below, written from the model's figures, and the second is the file this script knows.

AXIOMS_CHECK_SHA256 = "3017bf8fa55ba36e30411e1eb1091be79fbb1c39bca9100496c7e22de89c28cc"
check(sha256("formal", "leanSphincs", "AxiomsCheck.lean") == AXIOMS_CHECK_SHA256, "formal/leanSphincs/AxiomsCheck.lean changed")

# scripts/StatementsCheck.lean.in is that text with the model's figures left out (@NAME@): the statements and the
# definitions it pins are the ones this script knows (its hash), and the figures are filled in from the model.
TEMPLATE_SHA256 = "ca17e0f4dc3167c8207e0dc6e850a2b45c626fcc96d4bcf2873f892ed234371f"
check(sha256("scripts", "StatementsCheck.lean.in") == TEMPLATE_SHA256, "scripts/StatementsCheck.lean.in changed")
standard, automated = S.DEVICES


def parameters(key, device):
    fields = dict(signatureLimit=S.LIMITS[S.reach(device["kept"])], totalHeight=S.HEIGHT, numLayers=len(S.LAYERS), lowerHeight=S.LOWER[0],
                  subtreeHeight=S.reach(device["kept"]), forsTrees=S.FORS_TREES, forsHeight=S.FORS_HEIGHT, hashBytes=S.N,
                  numChains=S.CHAINS, winternitzBits=S.CHAIN_LENGTH.bit_length() - 1, targetSum=S.TARGET_SUM)
    return "".join(f"example : @leanSphincs.Params.{f} leanSphincs.{key} = {v} := rfl\n" for f, v in fields.items())


assert all(x == S.LOWER[0] for x in S.LOWER)
figures = {
    "BITS": S.BITS, "MESSAGE_BITS": 8 * S.MESSAGE, "SIZE": S.SIZE, "VERIFY": S.VERIFY,
    "KEYGEN_STANDARD": S.keygen(standard["kept"]), "KEYGEN_AUTOMATED": S.keygen(automated["kept"]),
    "KEYGEN_CALLS_STANDARD": S.keygen_calls(standard["kept"]), "KEYGEN_CALLS_AUTOMATED": S.keygen_calls(automated["kept"]),
    "LIMIT_STANDARD": S.LIMITS[S.reach(standard["kept"])], "LIMIT_AUTOMATED": S.LIMITS[S.reach(automated["kept"])],
    "PARAMETERS": parameters("standardUsersKey", standard) + "\n" + parameters("automatedUsersKey", automated),
}
expected = read("scripts", "StatementsCheck.lean.in")
check(set(re.findall(r"@([A-Z_]+)@", expected)) == set(figures), "scripts/StatementsCheck.lean.in: other figures than the model's")
for name, value in figures.items():
    expected = expected.replace("@%s@" % name, str(value))
if "--write" in sys.argv:
    open(os.path.join(FORMAL, "leanSphincs", "StatementsCheck.lean"), "w").write(expected)
stated = read("formal", "leanSphincs", "StatementsCheck.lean") if "leanSphincs/StatementsCheck.lean" in sources else ""
if stated != expected:
    lines = [(i + 1, a, b) for i, (a, b) in enumerate(zip(stated.split("\n"), expected.split("\n"))) if a != b]
    where = "line %d: Lean checks `%s`, the model gives `%s`" % tuple(x.strip() if isinstance(x, str) else x for x in lines[0]) if lines else "the lengths differ"
    check(False, "formal/leanSphincs/StatementsCheck.lean is not what the model states (%s)" % where)

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: gas.json and the verifier are current; formal/ is the build this script knows, has no proof "
      "escape, and its check files pin the model's security level, limits, parameters, size and costs")
