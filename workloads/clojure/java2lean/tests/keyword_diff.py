#!/usr/bin/env python3
"""Compare the transcribed clojure.lang.Keyword with the JVM's own.

    CLOJURE_CP=... python3 tests/keyword_diff.py
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "..", "clj2lean", "lean", ".lake", "build", "bin", "keyword-model")
TESTS = os.path.join(ROOT, "tests")
JAVA_RUN = os.path.join(TESTS, "KeywordRun.java")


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
        raise SystemExit(f"missing {LEAN}; build the keyword-model target")

    lean = run([LEAN], ROOT)
    out = os.path.join(TESTS, "classes")
    os.makedirs(out, exist_ok=True)
    run(["javac", "-cp", cp, "-d", out, JAVA_RUN], ROOT)
    jvm = run(["java", "-cp", cp + os.pathsep + out, "KeywordRun"], ROOT)

    if lean == jvm:
        print(f"keyword: all {len(lean)} cases agree")
        return 0
    for i, (a, b) in enumerate(zip(lean, jvm)):
        if a != b:
            print(f"case {i + 1}: lean {a!r} jvm {b!r}")
    print(f"keyword: {len(lean)} lean lines, {len(jvm)} jvm lines")
    return 1


if __name__ == "__main__":
    sys.exit(main())
