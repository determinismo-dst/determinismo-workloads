#!/usr/bin/env python3
"""Compare translated RT.seq/count with Clojure's RT."""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "rt-model")
JAVA_RUN = os.path.join(ROOT, "tests", "RTDiff.java")


def run(cmd):
    p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout + p.stderr)
        raise SystemExit(f"command failed ({p.returncode}): {' '.join(cmd)}")
    return p.stdout.splitlines()


def main():
    cp = os.environ.get("CLOJURE_CP")
    if not cp:
        raise SystemExit("set CLOJURE_CP")
    out = os.path.join(ROOT, "tests", "classes")
    os.makedirs(out, exist_ok=True)
    run(["javac", "-cp", cp, "-d", out, JAVA_RUN])
    lean = run([LEAN])
    jvm = run(["java", "-cp", cp + os.pathsep + out, "RTDiff"])
    bad = 0
    for i, (a, b) in enumerate(zip(lean, jvm)):
        if a != b:
            bad += 1
            print(f"case {i+1}: lean {a!r} jvm {b!r}")
    if len(lean) != len(jvm):
        print(f"line count differs: lean {len(lean)}, jvm {len(jvm)}")
        return 1
    if bad:
        print(f"rt: {bad} of {len(jvm)} cases differ")
        return 1
    print(f"rt: all {len(jvm)} cases agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
