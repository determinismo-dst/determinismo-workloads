#!/usr/bin/env python3
"""Run the replica's predictions on a clang-repl binary.

    python3 run.py /path/to/clang-repl [name ...]

For each case: its lines piped to clang-repl, then its control. A case is CONFIRMED when the
documented result is not seen and its control passes; NOT REPRODUCED when the documented result
is seen; CONTROL FAILED when the control does not pass (the case says nothing then).
"""

import json
import subprocess
import sys

from cases import CASES


def run(binary, lines, timeout=120, args=None):
    try:
        p = subprocess.run([binary] + (args or []), input="\n".join(lines) + "\n%quit\n",
                           capture_output=True, text=True, errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired as e:
        # A hang is a result too: no exit code, with whatever was written so far.
        out = e.stdout or ""
        err = e.stderr or ""
        if isinstance(out, bytes):
            out = out.decode("utf-8", "replace")
        if isinstance(err, bytes):
            err = err.decode("utf-8", "replace")
        out = out.replace("clang-repl...   ", "").replace("clang-repl> ", "")
        return out, err, None
    # The line editor writes its prompts to stdout when stdin is not a terminal.
    out = p.stdout.replace("clang-repl...   ", "").replace("clang-repl> ", "")
    return out, p.stderr, p.returncode


def main():
    binary = sys.argv[1]
    only = set(sys.argv[2:])
    results = []
    for c in CASES:
        if only and c["name"] not in only:
            continue
        timeout = c.get("timeout", 120)
        args = c.get("args", [])
        out, err, rc = run(binary, c["lines"], timeout, args)
        cout, cerr, crc = run(binary, c["control"], timeout, args)
        ok = c["expect"](out, err, rc)
        cok = c.get("control_expect", c["expect"])(cout, cerr, crc)
        verdict = "CONTROL FAILED" if not cok else ("NOT REPRODUCED" if ok else "CONFIRMED")
        results.append({"name": c["name"], "verdict": verdict, "expected": c["expected"],
                        "stdout": out, "stderr": err, "exit": rc,
                        "control_stdout": cout, "control_exit": crc})
        print(f"{verdict:15} {c['name']}")
        print("  input:   " + " | ".join(c["lines"]))
        print(f"  stdout:  {out!r}")
        print(f"  stderr:  {err[-400:]!r}")
        print(f"  exit:    {rc}")
        print(f"  control: {cout!r} (exit {crc})")
    with open("results.json", "w") as f:
        json.dump(results, f, indent=1)


if __name__ == "__main__":
    main()
