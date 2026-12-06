#!/usr/bin/env python3
"""Audit the case-to-theorem mapping against the Lean theorem lists.

    python3 audit_theorems.py

Every `tests/cases.py` case must reference a `Diff.*` theorem, that theorem must appear in
`lean/Diff/Theorems.lean` (printed or defined there), and the fully-qualified name must be audited
by `lean/Theorems.lean`.
"""

from pathlib import Path
import sys

from cases import CASES

ROOT = Path(__file__).resolve().parents[1]


def main() -> int:
    diff = (ROOT / "lean" / "Diff" / "Theorems.lean").read_text()
    top = (ROOT / "lean" / "Theorems.lean").read_text()
    names = sorted({case["theorem"] for case in CASES})
    errors = []

    for name in names:
        short = name.removeprefix("Diff.")
        if not name.startswith("Diff."):
            errors.append(f"{name}: not a Diff.* theorem")
        if f"#print axioms {name}" not in top:
            errors.append(f"{name}: missing from lean/Theorems.lean")
        if (f"#print axioms {short}" not in diff
                and f"theorem {short}" not in diff
                and f"def {short}" not in diff):
            errors.append(f"{name}: missing from lean/Diff/Theorems.lean")

    prints = sum(1 for line in top.splitlines() if line.startswith("#print axioms "))
    print(f"cases: {len(CASES)}")
    print(f"unique case theorems: {len(names)}")
    print(f"top-level axiom checks: {prints}")

    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print("all case theorems are Diff.* and present in both theorem lists")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
