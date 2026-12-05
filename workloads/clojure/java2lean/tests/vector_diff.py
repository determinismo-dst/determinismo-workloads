#!/usr/bin/env python3
"""Compare the transcribed small PersistentVector with the JVM's own.

    CLOJURE_CP=... python3 tests/vector_diff.py
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "..", "clj2lean", "lean", ".lake", "build", "bin", "vector-model")
TESTS = os.path.join(ROOT, "tests")
JAVA_RUN = os.path.join(TESTS, "VectorRun.java")


def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout + p.stderr)
        raise SystemExit(f"command failed ({p.returncode}): {' '.join(cmd)}")
    return p.stdout.splitlines()


def main():
    cp = os.environ.get("CLOJURE_CP")
    if not cp:
        raise SystemExit("set CLOJURE_CP to the pinned Clojure classpath")
    if not os.path.exists(LEAN):
        raise SystemExit(f"missing {LEAN}; build the vector-model target")

    lean = run([LEAN], ROOT)
    out = os.path.join(TESTS, "classes")
    os.makedirs(out, exist_ok=True)
    run(["javac", "-cp", cp, "-d", out, JAVA_RUN], ROOT)
    jvm = run(["java", "-cp", cp + os.pathsep + out, "VectorRun"], ROOT)

    if lean == jvm:
        print(f"vector: all {len(lean)} cases agree")
        return 0
    for i, (a, b) in enumerate(zip(lean, jvm)):
        if a != b:
            print(f"case {i + 1}: lean {a!r} jvm {b!r}")
    print(f"vector: {len(lean)} lean lines, {len(jvm)} jvm lines")
    return 1


if __name__ == "__main__":
    sys.exit(main())
