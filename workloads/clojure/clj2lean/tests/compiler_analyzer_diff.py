#!/usr/bin/env python3
"""Compare the first mechanically translated Compiler analyzer expressions with the JVM's own.

    CLOJURE_CP=... python3 tests/compiler_analyzer_diff.py
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "compiler-analyzer-model")
TESTS = os.path.join(ROOT, "tests")
JAVA_RUN = os.path.join(TESTS, "clojure", "lang", "CompilerAnalyzerRun.java")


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
        raise SystemExit(f"missing {LEAN}; build the compiler-analyzer-model target")
    lean = run([LEAN], ROOT)
    out = os.path.join(TESTS, "classes")
    os.makedirs(out, exist_ok=True)
    run(["javac", "-cp", cp, "-d", out, JAVA_RUN], ROOT)
    jvm = run(["java", "-cp", cp + os.pathsep + out, "clojure.lang.CompilerAnalyzerRun"], ROOT)
    if lean == jvm:
        print(f"compiler-analyzer: all {len(lean)} cases agree")
        return 0
    for i, (a, b) in enumerate(zip(lean, jvm)):
        if a != b:
            print(f"case {i + 1}: lean {a!r} jvm {b!r}")
    print(f"compiler-analyzer: {len(lean)} lean lines, {len(jvm)} jvm lines")
    return 1


if __name__ == "__main__":
    sys.exit(main())
