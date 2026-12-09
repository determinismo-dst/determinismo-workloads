#!/bin/bash
# The Java corpus (tests/src) run on the JVM and translated (gen.py) and run in Lean; the outputs
# must agree line for line.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
lean=$(cd "$root/../clj2lean/lean" && pwd)
out=$(mktemp -d)
srcs=$(ls "$here"/src/*.java)
javac -d "$out/classes" $srcs "$here/Runner.java"
"$root/tool/run.sh" "$out/ir.json" "" $srcs
names=$(python3 -c "
import json,sys
d=json.load(open('$out/ir.json'))
print(' '.join(sorted(c['name'] for c in d['classes'] if any(m['sig']=='run()' and m['static'] for m in c['methods']))))")
java -cp "$out/classes" Runner $names > "$out/jvm.txt"
python3 "$root/gen.py" --ir "$out/ir.json" --out "$lean" --name Tests --main
if ! (cd "$lean" && lake build jtests-model > "$out/build.log" 2>&1); then
  grep -A12 "error" "$out/build.log" | head -80; exit 1
fi
(cd "$lean" && .lake/build/bin/jtests-model) > "$out/lean.txt"
if diff "$out/jvm.txt" "$out/lean.txt"; then
  echo "java2lean: $(wc -l < "$out/jvm.txt") classes agree with the JVM"
else
  echo "java2lean: the model and the JVM disagree"; exit 1
fi
