#!/usr/bin/env python3
"""Run the same cases on the translated Lean and on real Clojure, and compare the lines.

    CLOJURE_CP=... python3 tests/diff.py

The Clojure is the pinned build used by the front end. Both sides print `name => value`; a
mismatch is the only failure this harness knows. It is the gate every new rule must pass.
"""
import argparse
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "total-model")


def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout)
        sys.stderr.write(p.stderr)
        raise SystemExit(f"command failed ({p.returncode}): {' '.join(cmd)}")
    return p.stdout.splitlines()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", default=DEFAULT_LEAN, help="the generated Lean executable")
    ap.add_argument("--client", default="examples/total.clj", help="consumer namespace to load")
    ap.add_argument("--cases", default="tests/cases.edn")
    args = ap.parse_args()

    cp = os.environ.get("CLOJURE_CP")
    if not cp:
        raise SystemExit("set CLOJURE_CP to the pinned Clojure classpath")
    lean_bin = args.lean if os.path.isabs(args.lean) else os.path.join(ROOT, args.lean)
    if not os.path.exists(lean_bin):
        raise SystemExit(f"missing {lean_bin}; run lake build in lean/")

    lean = run([lean_bin], ROOT)
    jvm = run(["java", "-cp", cp, "clojure.main", "tests/run_clojure.clj", args.client,
               args.cases], ROOT)

    if len(lean) != len(jvm):
        print(f"line count differs: lean {len(lean)}, clojure {len(jvm)}")
        print("--- lean")
        print("\n".join(lean))
        print("--- clojure")
        print("\n".join(jvm))
        return 1

    bad = 0
    for i, (a, b) in enumerate(zip(lean, jvm)):
        if a != b:
            bad += 1
            print(f"case {i + 1}:")
            print(f"  lean:    {a}")
            print(f"  clojure: {b}")
    if bad:
        print(f"{bad} of {len(lean)} cases differ")
        return 1
    print(f"all {len(lean)} cases agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
