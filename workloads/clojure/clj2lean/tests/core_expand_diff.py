#!/usr/bin/env python3
"""Verify the macroexpanded core.clj oracle: expand the pinned source with real Clojure and
compare the serialized forms against a fresh expansion pass."""
import os, re, subprocess, sys, tempfile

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
    lean = os.path.join(root, "lean", ".lake", "build", "bin", "core-reader")
    if not os.path.exists(lean):
        print(f"core-expand: missing {lean}; build core-reader")
        sys.exit(2)
    q = subprocess.run([lean, out], check=True, capture_output=True, text=True)
    sys.stdout.write(q.stdout)
    if "read 736 forms" not in q.stdout:
        print("core-expand: Lean reader did not read all forms")
        sys.exit(1)
    analyze_bin = os.path.join(root, "lean", ".lake", "build", "bin", "core-analyze")
    eval_bin = os.path.join(root, "lean", ".lake", "build", "bin", "core-eval")
    for b in (analyze_bin, eval_bin):
        if not os.path.exists(b):
            print(f"core-expand: missing {b}; build core-analyze/core-eval")
            sys.exit(2)
    a = subprocess.Popen([analyze_bin, out], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    e = subprocess.Popen([eval_bin, out, "735", "1"], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    aout, _ = a.communicate()
    eout, _ = e.communicate()
    sys.stdout.write(aout)
    sys.stdout.write(eout)
    if a.returncode != 0 or "736/736 forms analyzed, 0 failed" not in aout:
        print("core-expand: core-analyze did not cover all forms")
        sys.exit(1)
    if e.returncode != 0 or "analyzed 735/735" not in eout:
        print("core-expand: core-eval did not analyze all ordinary forms")
        sys.exit(1)
    m = re.search(r"evaluated (\d+)/735", eout)
    if not m or int(m.group(1)) < 732:
        print("core-expand: core-eval coverage regressed below 732/735")
        sys.exit(1)
