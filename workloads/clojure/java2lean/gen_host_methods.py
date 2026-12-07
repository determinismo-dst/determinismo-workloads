#!/usr/bin/env python3
"""Generate a Lean descriptor table for selected JVM host classes from `javap -s` metadata.

The bytecode emitter uses this table instead of hand-coded member-name switches.
"""
import os
import re
import subprocess
import sys

CLASSES = [
    "java.lang.Object",
    "java.lang.String",
    "java.lang.Integer",
    "java.lang.Long",
    "java.lang.Boolean",
    "clojure.lang.Numbers",
]


def arity(desc):
    params = desc[1:desc.index(")")]
    n = 0
    i = 0
    while i < len(params):
        if params[i] == "[":
            i += 1
            while i < len(params) and params[i] == "[":
                i += 1
            if i < len(params) and params[i] == "L":
                i = params.index(";", i) + 1
            else:
                i += 1
            n += 1
        elif params[i] == "L":
            i = params.index(";", i) + 1
            n += 1
        else:
            i += 1
            n += 1
    return n


def methods_for(cp, cls):
    out = subprocess.run(["javap", "-s", "-public", "-classpath", cp, cls],
                         text=True, capture_output=True, check=True).stdout
    owner = cls.replace(".", "/")
    result = []
    lines = out.splitlines()
    for i, line in enumerate(lines):
        if not line.startswith("  public "):
            continue
        if "(" not in line or " descriptor:" in line:
            continue
        sig = line.strip()
        if "<" in sig or sig.startswith("public class") or sig.startswith("public interface"):
            continue
        # Remove 'public ' and optional 'static ', then take name before '('.
        rest = sig[len("public "):]
        is_static = rest.startswith("static ")
        if is_static:
            rest = rest[len("static "):]
        name = rest.split("(")[0].strip().split()[-1]
        if name in ("<init>", "<clinit>"):
            continue
        desc = None
        for j in range(i + 1, min(i + 4, len(lines))):
            m = re.search(r"descriptor:\s*(\S+)", lines[j])
            if m:
                desc = m.group(1)
                break
        if desc is None:
            continue
        ret = desc[desc.index(")") + 1:]
        result.append((owner, name, desc, is_static, ret, arity(desc)))
    return result


def main():
    cp = os.environ.get("CLOJURE_CP")
    if not cp:
        raise SystemExit("set CLOJURE_CP")
    out = sys.argv[1] if len(sys.argv) > 1 else "HostMethods.lean"
    rows = []
    for cls in CLASSES:
        rows.extend(methods_for(cp, cls))
    lines = ["/- Generated from `javap -s -public` method metadata. -/",
             "namespace Clj", "",
             "structure HostMethodMeta where",
             "  owner : String", "  name : String", "  desc : String",
             "  isStatic : Bool", "  ret : String", "  arity : Nat",
             "  deriving Repr, Inhabited", "",
             "def hostMethodTable : List HostMethodMeta := ["]
    for owner, name, desc, static, ret, ar in rows:
        lines.append(
            f'  {{ owner := "{owner}", name := "{name}", desc := "{desc}", '
            f'isStatic := {str(static).lower()}, ret := "{ret}", arity := {ar} }},')
    lines += ["]", "", "end Clj", ""]
    with open(out, "w") as f:
        f.write("\n".join(lines))
    print(f"host methods: {len(rows)} entries from {len(CLASSES)} classes")


if __name__ == "__main__":
    main()
