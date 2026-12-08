#!/usr/bin/env python3
"""The concurrent cases: every result real Clojure gives must be one the model gives.

    CLOJURE_CP=... python3 tests/conc_diff.py [--trials N]

The Lean side (`conc-model`) prints, per case, the results of every interleaving of its threads;
the Clojure side runs each case N times and prints the results it saw. A result Clojure gives
and the model does not is a failure; a result the model gives and Clojure did not show is
reported (a race the runs did not hit), not failed.
"""
import argparse
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def run(cmd):
    p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout + p.stderr)
        raise SystemExit(f"command failed ({p.returncode}): {' '.join(cmd)}")
    return [l for l in p.stdout.splitlines() if " => " in l]


def parse(lines):
    out = {}
    for l in lines:
        name, rest = l.split(" => ", 1)
        out[name] = set(rest.split(" | "))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", default="lean/.lake/build/bin/conc-model")
    ap.add_argument("--client", default="examples/conc.clj")
    ap.add_argument("--cases", default="tests/cases_conc.edn")
    ap.add_argument("--trials", default="2000")
    args = ap.parse_args()
    cp = os.environ.get("CLOJURE_CP")
    if not cp:
        raise SystemExit("set CLOJURE_CP to the pinned Clojure classpath")
    lean = parse(run([os.path.join(ROOT, args.lean)]))
    jvm = parse(run(["java", "-cp", cp, "clojure.main", "tests/run_clojure_conc.clj",
                     args.client, args.cases, args.trials]))
    bad = 0
    for name, model in lean.items():
        seen = jvm.get(name, set())
        extra = seen - model
        unseen = model - seen
        status = "FAIL" if extra else "ok"
        if extra:
            bad += 1
        print(f"{status:4} {name}: model {' | '.join(sorted(model))}; clojure {' | '.join(sorted(seen))}"
              + (f"; not in the model: {' | '.join(sorted(extra))}" if extra else "")
              + (f"; not seen in {args.trials} runs: {' | '.join(sorted(unseen))}" if unseen and not extra else ""))
    if bad:
        print(f"{bad} of {len(lean)} cases give results the model does not")
        return 1
    print(f"all {len(lean)} cases: every result Clojure gave is one of the model's")
    return 0


if __name__ == "__main__":
    sys.exit(main())
