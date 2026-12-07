#!/usr/bin/env python3
"""Run the Lean-emitted JVM class files and compare their results."""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "bytecode-model")
TESTS = os.path.join(ROOT, "tests")
JAVA_RUN = os.path.join(TESTS, "BytecodeRun.java")
EXPECTED = {"nil": "nil", "long": "42", "str": '"hi"', "emoji": '"😀"',
            "nul": '"\u0000"', "big-long": "4294967296",
            "analyzed-nil": "nil", "analyzed-long": "42",
            "analyzed-string": '"hi"', "analyzed-emoji": '"😀"',
            "analyzed-big-long": "4294967296", "fn-identity": "42",
            "fnmethod-class": "nil", "objexpr-class": "nil", "objexpr-methods": "nil", "objexpr-recorded": "nil", "const-fn": "42", "analyzed-const-fn": "42", "reify-class": "42", "reify-emit-class": "42", "deftype-emit-class": "nil", "reify-arg-class": "42", "core-identity": "42", "core-do": "2", "core-not": "false", "core-not-static": "false", "core-let": "2", "core-loop": "0", "core-loopstep": "false", "core-letif": "false", "core-add1": "43", "core-add2": "44", "core-sub2": "40", "core-lt2": "false", "core-addxy": "50", "core-subxy": "34", "core-ltxy": "false", "core-addadd": "45", "core-parseint": "42", "core-strlen": "5", "core-tostr": "\"42\"", "core-upper": "\"HELLO\"", "core-concat": "\"hi!\""}


def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout + p.stderr)
        raise SystemExit(f"command failed ({p.returncode}): {' '.join(cmd)}")
    return p.stdout


def main():
    cp = os.environ.get("CLOJURE_CP")
    if not cp:
        raise SystemExit("set CLOJURE_CP to the pinned Clojure classpath")
    if not os.path.exists(LEAN):
        raise SystemExit(f"missing {LEAN}; build the bytecode-model target")
    out = os.path.join(TESTS, "classes")
    os.makedirs(out, exist_ok=True)
    subprocess.run(["javac", "-cp", cp, "-d", out, JAVA_RUN], cwd=ROOT, check=True)

    lines = run([LEAN], ROOT).splitlines()
    for line in lines:
        label, hexbytes = line.split(" ", 1)
        got = run(["java", "-cp", cp + os.pathsep + out, "BytecodeRun", hexbytes], ROOT).strip()
        if got != EXPECTED[label]:
            print(f"{label}: got {got!r}, expected {EXPECTED[label]!r}")
            return 1
    print(f"bytecode: all {len(lines)} classes ran on the JVM")
    return 0


if __name__ == "__main__":
    sys.exit(main())
