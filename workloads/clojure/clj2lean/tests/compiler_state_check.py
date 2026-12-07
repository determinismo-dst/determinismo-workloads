#!/usr/bin/env python3
"""Check the compiler local-frame model's register/lookup/shadow/depth behavior."""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "compiler-state-model")

EXPECTED = [
    "register-x idx=0 arg=false",
    "register-y idx=1 arg=true",
    "lookup-x x@0 arg=false",
    "lookup-y y@1 arg=true",
    "lookup-z none",
    "shadow-x idx=2",
    "lookup-shadow-x x@2 arg=false",
    "next-local 3",
    "depth 1/1",
    "arun y@1",
    "ns-authoritative 7",
]


def main():
    if not os.path.exists(LEAN):
        raise SystemExit(f"missing {LEAN}; build the compiler-state-model target")
    p = subprocess.run([LEAN], cwd=ROOT, text=True, capture_output=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout + p.stderr)
        raise SystemExit("compiler-state-model failed")
    got = p.stdout.splitlines()
    if got == EXPECTED:
        print(f"compiler-state: all {len(got)} checks agree")
        return 0
    for i in range(max(len(got), len(EXPECTED))):
        a = got[i] if i < len(got) else "<missing>"
        b = EXPECTED[i] if i < len(EXPECTED) else "<missing>"
        if a != b:
            print(f"case {i + 1}: lean {a!r} expected {b!r}")
    return 1


if __name__ == "__main__":
    sys.exit(main())
