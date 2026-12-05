#!/usr/bin/env python3
"""Verify the macroexpanded core.clj oracle: expand the pinned source with real Clojure and
compare the serialized forms against a fresh expansion pass."""
import os, subprocess, sys, tempfile

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
cp = os.environ.get("CLOJURE_CP")
home = os.environ.get("CLOJURE_HOME")
if not cp or not home:
    print("core-expand: set CLOJURE_CP and CLOJURE_HOME")
    sys.exit(2)
src = os.path.join(home, "src", "clj", "clojure", "core.clj")
if not os.path.exists(src):
    print(f"core-expand: missing {src}")
    sys.exit(2)
with tempfile.TemporaryDirectory() as tmp:
    out = os.path.join(tmp, "core_expanded.edn")
    subprocess.run(["java", "-cp", cp, "clojure.main",
                    os.path.join(root, "tool", "core_expand.clj"), src, out], check=True)
    r = subprocess.run(["java", "-cp", cp, "clojure.main",
                        os.path.join(root, "tests", "core_expand_check.clj"), src, out],
                       check=True, capture_output=True, text=True)
    sys.stdout.write(r.stdout)
    sys.stderr.write(r.stderr)
    if "all 736 forms agree" not in r.stdout:
        print("core-expand: check did not report agreement")
        sys.exit(1)
