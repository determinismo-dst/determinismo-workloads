#!/usr/bin/env python3
"""Run the consolidated axiom audit and reject non-standard axioms.

    python3 audit_properties.py

The expected result is one line per `#print axioms` in `lean/Theorems.lean`, all with only
`propext`, `Classical.choice`, and `Quot.sound`.
"""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def main() -> int:
    p = subprocess.run(
        ["lake", "env", "lean", "Theorems.lean"],
        cwd=LEAN,
        capture_output=True,
        text=True,
        timeout=1800,
    )
    out = p.stdout + p.stderr
    if p.returncode != 0:
        print(out[-4000:], file=sys.stderr)
        return p.returncode

    checks = [line for line in out.splitlines()
              if "depends on axioms" in line or "does not depend" in line]
    forbidden = [line for line in out.splitlines()
                 if "sorryAx" in line or "ofReduceBool" in line or "native_decide" in line]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    bad = []
    for line in checks:
        if "depends on axioms:" not in line:
            continue
        inside = line.split("depends on axioms:", 1)[1].strip()
        axioms = {a.strip() for a in inside.strip("[]").split(",") if a.strip()}
        if not axioms <= allowed:
            bad.append(line)

    print(f"axiom checks: {len(checks)}")
    if forbidden:
        print("forbidden axioms:", *forbidden[:5], sep="\n", file=sys.stderr)
    if bad:
        print("non-standard axioms:", *bad[:5], sep="\n", file=sys.stderr)
    if forbidden or bad:
        return 1
    print("all checks use only propext, Classical.choice, Quot.sound")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
