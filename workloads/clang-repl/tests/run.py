#!/usr/bin/env python3
"""Run the replica's predictions on a clang-repl binary.

    python3 run.py /path/to/clang-repl [name ...]

For each case: its lines piped to clang-repl, then its control. A case is CONFIRMED when the
documented result is not seen and its control passes; NOT REPRODUCED when the documented result
is seen; CONTROL FAILED when the control does not pass (the case says nothing then).

PTY cases use the `pty`/`control_pty` byte scripts instead of `lines`/`control`, because the
behaviour only exists on a real terminal (line editing, completion, Ctrl-C).
"""

import fcntl
import json
import os
import pty
import select
import shutil
import struct
import subprocess
import sys
import tempfile
import termios
import time

from cases import CASES


def run_pty(binary, script, timeout=120, args=None):
    """Run a byte script on a real PTY and return (stdout+stderr, "", exit code).

    HOME is redirected to a fresh temporary directory so libedit's history file
    (~/.clang-repl-history) is never written outside the test sandbox.
    """
    home = tempfile.mkdtemp(prefix="clang-repl-pty-")
    master, slave = pty.openpty()
    try:
        fcntl.ioctl(slave, termios.TIOCSWINSZ,
                    struct.pack("HHHH", 24, 120, 0, 0))
        env = dict(os.environ)
        env["TERM"] = "xterm-256color"
        env["HOME"] = home
        p = subprocess.Popen([binary] + (args or []), stdin=slave,
                             stdout=slave, stderr=slave, env=env,
                             close_fds=True, preexec_fn=os.setsid)
    finally:
        os.close(slave)
    os.set_blocking(master, False)

    def drain(seconds):
        data = b""
        end = time.monotonic() + seconds
        while time.monotonic() < end:
            r, _, _ = select.select([master], [], [], 0.05)
            if not r:
                continue
            try:
                chunk = os.read(master, 4096)
            except OSError:
                break
            if not chunk:
                break
            data += chunk
        return data

    try:
        out = drain(1.0)
        for chunk in script:
            try:
                os.write(master, chunk.encode("utf-8"))
            except OSError:
                break
            out += drain(0.35)

        deadline = time.monotonic() + min(timeout, 5)
        while time.monotonic() < deadline and p.poll() is None:
            out += drain(0.05)
        if p.poll() is None:
            try:
                os.write(master, b"%quit\n")
            except OSError:
                pass
            out += drain(0.5)
        if p.poll() is None:
            p.kill()
            p.wait()
        out += drain(0.2)
        return out.decode("utf-8", "replace"), "", p.returncode
    finally:
        try:
            os.close(master)
        except OSError:
            pass
        shutil.rmtree(home, ignore_errors=True)


def run(binary, lines, timeout=120, args=None, pty_script=None):
    if pty_script is not None:
        return run_pty(binary, pty_script, timeout, args)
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
        out, err, rc = run(binary, c["lines"], timeout, args, c.get("pty"))
        cout, cerr, crc = run(binary, c["control"], timeout, args,
                              c.get("control_pty"))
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
