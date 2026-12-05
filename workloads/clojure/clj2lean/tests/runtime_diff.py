#!/usr/bin/env python3
"""Compare the hand-written runtime's core value operations directly with real Clojure.

This is the real-world gate: every case is a Clojure expression whose result is printed by both
sides. A mismatch is a model bug, not a translation-differential quirk.
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "runtime-model")


def run(cmd):
    p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout)
        sys.stderr.write(p.stderr)
        raise SystemExit(f"command failed ({p.returncode}): {' '.join(cmd)}")
    return p.stdout.splitlines()


def main():
    cp = os.environ.get("CLOJURE_CP")
    if not cp:
        raise SystemExit("set CLOJURE_CP to the pinned Clojure classpath")
    if not os.path.exists(LEAN):
        raise SystemExit(f"missing {LEAN}; run lake build runtime-model in lean/")
    lean = run([LEAN])
    jvm = run(["java", "-cp", cp, "clojure.main", "tests/run_runtime.clj"])
    bad = 0
    if len(lean) != len(jvm):
        print(f"line count differs: lean {len(lean)}, clojure {len(jvm)}")
    for i, (a, b) in enumerate(zip(lean, jvm)):
        if a != b:
            bad += 1
            print(f"case {i + 1}:")
            print(f"  lean:    {a}")
            print(f"  clojure: {b}")
    if bad:
        print(f"runtime: {bad} of {len(jvm)} cases differ")
        return 1
    print(f"runtime: all {len(jvm)} cases agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
