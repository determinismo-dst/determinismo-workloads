#!/usr/bin/env python3
"""Compare the model protocol lookup/apply path with real Clojure."""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "protocol-model")


def main():
    cp = os.environ.get("CLOJURE_CP")
    if not cp:
        raise SystemExit("set CLOJURE_CP to the pinned Clojure classpath")
    if not os.path.exists(LEAN):
        raise SystemExit(f"missing {LEAN}; build the protocol-model target")

    lean = subprocess.run([LEAN], text=True, capture_output=True, check=True).stdout.strip()
    form = ('(do (defprotocol P (proto-m [x])) '
            '(extend-type String P (proto-m [x] 42)) '
            '(print (proto-m "x")))')
    jvm = subprocess.run(["java", "-cp", cp, "clojure.main", "-e", form],
                         text=True, capture_output=True, check=True).stdout.strip()
    if lean != jvm:
        print(f"protocol: lean {lean!r}, jvm {jvm!r}")
        return 1
    print(f"protocol: extend + protocol call agree ({lean})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
