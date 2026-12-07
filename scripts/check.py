#!/usr/bin/env python3
"""Checks that the figures of the page are the ones their sources state. Exits 1 and lists what differs.

    python3 scripts/check.py

- site/data.json is the output of `scripts/scheme.py --json`;
- evm/gas.json measures the verifier of this parameter set, whose source is of that set, and evm/gen.py counts the
  same size and hash calls as the model;
- formal/ (its Lean sources, comments removed): no proof escape (`sorry`, `admit`, `native_decide`, an `axiom`,
  `implemented_by`, `extern`); the security definitions say q / 2^bits (and Q / 2^bits + Q^2 / 2^509 in the
  random-permutation model); the two keys (hardwareWalletKey, botsKey) have the model's shape and limits, and each has its
  143-bit theorem in both models; the scheme's parameters (hash size, message size, WOTS+C code) are the model's; the signature size,
  the verification cost and the key-generation costs are the model's.

It reads the Lean sources; it does not run Lean. `lake build` and `lake build leanSphincs.AxiomsCheck` (formal/README.md)
check the proofs.
"""

import glob
import json
import os
import re
import subprocess
import sys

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


# ---------------------------------------------------------------- the page's data and the verifier

out = subprocess.run([sys.executable, os.path.join(HERE, "scheme.py"), "--json"], capture_output=True, text=True, check=True).stdout
check(out == read("site", "data.json"), "site/data.json is not the output of scripts/scheme.py --json")

gas = json.loads(read("evm", "gas.json"))
sol = read("evm", "src", gas["verifier"] + ".sol")
check("layers of heights %s (top first), FORS %dx%d" % (" + ".join(map(str, S.LAYERS)), S.FORS_TREES, S.FORS_HEIGHT) in sol
      and "%d chains of length %d, target sum %d" % (S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM) in sol
      and "Verifies a %d-byte signature" % S.SIZE in sol,
      "the verifier's source is of another parameter set")
check(gas["execution_gas"] == max(gas["execution_gas_of_each_vector"] + [gas["execution_gas_sample"]["largest"]]),
      "evm/gas.json: execution gas")

gen = read("evm", "gen.py")
ns = {}
exec(compile(gen[gen.index("def defined("):gen.index("def configs(")], "evm/gen.py", "exec"), ns)
check(ns["defined"](S.N, S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM, list(S.LAYERS), S.FORS_TREES, S.FORS_HEIGHT) == (S.SIZE, S.VERIFY_CALLS),
      "evm/gen.py's count of the size or the hash calls differs from the model")

# ---------------------------------------------------------------- formal/


def strip_comments(text):
    """Lean source without its comments: nested /- ... -/ blocks (doc comments included) and -- lines."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


sources = {}
for path in sorted(glob.glob(os.path.join(ROOT, "formal", "**", "*.lean"), recursive=True)):
    if "/.lake/" not in path:
        sources[os.path.relpath(path, ROOT)] = strip_comments(open(path).read())
check(sources, "formal/: no Lean source")
code = "\n".join(sources.values())

# no proof escape anywhere in formal/
for path, text in sources.items():
    for word in re.findall(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*(?:private\s+|protected\s+)?axiom\b",
                           text, re.M):
        check(False, f"{path}: `{word or 'axiom'}`")


def body(name):
    """The text of the definition `name` (comments removed), up to the next declaration."""
    m = re.search(r"\b(?:def|abbrev)\s+%s\b(.*?)(?=\n(?:@\[|theorem|lemma|def|abbrev|structure|class|instance|"
                  r"noncomputable|namespace|end|section|example)\b|\Z)" % re.escape(name), code, re.S)
    return " ".join(m.group(1).split()) if m else ""


# the security definitions: q / 2^bits in the random-oracle model, Q / 2^bits + Q^2 / 2^509 in the permutation model
bits = body("HasClassicalSecurityBits")
check("forgeAdvantage adversary ≤ q / ((2 ^ bits : Nat) : ℝ≥0∞)" in bits and "HasHashQueryBound adversary q" in bits,
      "the security definition (HasClassicalSecurityBits) is not 'every adversary of q hash calls forges with probability at most q / 2^bits'")
check("@Game.HasClassicalSecurityBits P bits" in body("SecurityBits"), "SecurityBits is not HasClassicalSecurityBits")
check("(Q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509" in body("SecurityBitsRpm"),
      "SecurityBitsRpm is not 'forgery probability at most Q / 2^bits + Q^2 / 2^509'")

# the two keys (the deployed shape, the model's limits) and the theorems about them, in both models
keys = {}
for name, ctor, h, lay, low, b, k, a, n in re.findall(
        r"abbrev (\w+) : Params := \.(\w+) \(H := (\d+)\) \(lay := (\d+)\) \(low := (\d+)\) \(b := (\d+)\) "
        r"\(k := (\d+)\) \(a := (\d+)\) \(N := ([\d_]+)\)", code):
    check((int(h), int(lay), int(k), int(a)) == (S.HEIGHT, len(S.LAYERS), S.FORS_TREES, S.FORS_HEIGHT)
          and all(x == int(low) for x in S.LOWER), f"{name}: another hypertree or FORS shape")
    r = int(b) + int(low) * (int(lay) - 1)
    check(S.LIMITS.get(r) == int(n.replace("_", "")), f"{name}: Lean states N = {n} at reach {r}, the model {S.LIMITS.get(r)}")
    keys[name] = (ctor, r)
check(sorted(r for _, r in keys.values()) == sorted(S.LIMITS), f"the keys' reachable heights {sorted(keys)} are not the model's {sorted(S.LIMITS)}")
stated = re.findall(r"theorem (\w+) :\s+SecurityBits(Rpm)? (\w+) (\d+) :=", code)
for name, _, key, b_its in stated:
    check(key in keys and int(b_its) == S.BITS, f"{name}: {key} at {b_its} bits")
both = {(key, bool(rpm)) for _, rpm, key, b_its in stated if key in keys and int(b_its) == S.BITS}
check(both == {(k, m) for k in keys for m in (False, True)},
      f"formal/: not every key has its theorem in both models (found {sorted(both)})")
ctors = {c for c, _ in keys.values()}

# the parameters of the constructor the theorems use, and the message size
check(len(ctors) == 1, f"the theorems use several constructors: {ctors}")
for ctor in ctors:
    m = re.search(r"abbrev Params\.%s\b(.*?)\n\n" % re.escape(ctor), code, re.S)
    fields = dict(re.findall(r"(\w+) := (\d+)", m.group(1))) if m else {}
    want = dict(hashBytes=S.N, winternitzBits=S.CHAIN_LENGTH.bit_length() - 1, numChains=S.CHAINS, targetSum=S.TARGET_SUM)
    for f, v in want.items():
        check(fields.get(f) == str(v), f"Params.{ctor}: {f} is {fields.get(f)} in Lean, {v} in the model")
m = re.search(r"\bdef messageBits : Nat := (\d+)", code)
check(m and int(m.group(1)) == 8 * S.MESSAGE, f"messageBits is {m and m.group(1)} in Lean, {8 * S.MESSAGE} in the model")

# size, verification cost and key generation
size = re.search(r"theorem size_h%d\b.*?\.length = (\d+)" % S.HEIGHT, code, re.S)
check(size and int(size.group(1)) == S.SIZE, f"size: Lean {size and size.group(1)}, the model {S.SIZE}")
perms = re.search(r"theorem keccak256_h%d\b.*?:=" % S.HEIGHT, code, re.S)
check(perms and re.search(r"= %d\b" % S.VERIFY, perms.group(0)), f"verification: Lean's statement does not give {S.VERIFY} permutations")
for d, costs in zip(S.DEVICES, ("costsHardwareWallet", "costsBots")):
    r = S.reach(d["kept"])
    for thm, want in (("keygen_h%d_b%d" % (S.HEIGHT, r), S.keygen(d["kept"])),
                      ("keygenCalls_h%d_b%d" % (S.HEIGHT, r), S.keygen_calls(d["kept"]))):
        m = re.search(r"theorem %s\b.*?= ([\d_]+) :=" % thm, code, re.S)
        check(m and int(m.group(1).replace("_", "")) == want, f"{thm}: Lean {m and m.group(1)}, the model {want:,}")
    m = re.search(r"theorem %s\b.*?keygenCost = ([\d_]+)" % costs, code, re.S)
    check(m and int(m.group(1).replace("_", "")) == S.keygen(d["kept"]),
          f"{costs}: Lean's key generation {m and m.group(1)}, the model {S.keygen(d['kept']):,}")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: data.json, gas.json and the verifier are current; formal/ has no proof escape and states the model's "
      "security level, limits, parameters, size and costs")
