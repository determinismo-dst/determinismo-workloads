#!/usr/bin/env python3
"""Check the modeled DynamicClassLoader caches the assembled ObjExpr class bytes."""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "classloader-model")

p = subprocess.run([LEAN], cwd=ROOT, text=True, capture_output=True)
if p.returncode != 0:
    sys.stderr.write(p.stdout + p.stderr)
    raise SystemExit("classloader-model failed")
line = p.stdout.strip()
if not line.startswith("loaded clj/lean/Probe bytes=") or not line.endswith("classes=1"):
    print(f"classloader: unexpected output {line!r}")
    raise SystemExit(1)
print("classloader: " + line)
