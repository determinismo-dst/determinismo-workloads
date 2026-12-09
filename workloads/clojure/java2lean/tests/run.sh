#!/bin/bash
# A Java suite run on the JVM, then translated (gen.py) and run in Lean; the outputs must agree
# line for line. Each class with a `static String run()` is one case.
#
#   tests/run.sh             the core corpus (tests/src)
#   BIFURCAN_SRC=... tests/run.sh bifurcan
#                            tests/bifurcan with bifurcan's sources (lacuna/bifurcan at fd02488)
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
lean=$(cd "$root/../clj2lean/lean" && pwd)
suite=${1:-core}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
case "$suite" in
  core)
    name=Tests; exe=jtests-model
    tests=$(ls "$here"/src/*.java); lib="" ;;
  bifurcan)
    name=Bifurcan; exe=bifurcan-model
    : "${BIFURCAN_SRC:?set BIFURCAN_SRC to a checkout of bifurcan at fd02488}"
    tests=$(ls "$here"/bifurcan/*.java)
    lib=$(cd "$BIFURCAN_SRC" && find src -name "*.java" | LC_ALL=C sort | sed "s|^|$BIFURCAN_SRC/|") ;;
  *) echo "unknown suite $suite"; exit 2 ;;
esac
if ! javac -nowarn -d "$out/classes" $lib $tests "$here/Runner.java" > "$out/javac.log" 2>&1; then
  cat "$out/javac.log"; exit 1
fi
"$root/tool/run.sh" "$out/ir.json" "" $lib $tests
names=$(python3 "$here/names.py" "$out/ir.json" $tests)
java -cp "$out/classes" Runner $names > "$out/jvm.txt"
# bifurcan's translation is also what Clojure code links with (clj2lean's --java): its ids apart
# from Clojure's, and its link table committed beside it
link=()
if [ "$suite" = bifurcan ]; then link=(--id-base 1000000 --link-out "$lean/link-bifurcan.json"); fi
python3 "$root/gen.py" --ir "$out/ir.json" --out "$lean" --name "$name" --main --runs $names "${link[@]}"
if ! (cd "$lean" && lake build "$exe" > "$out/build.log" 2>&1); then
  grep -A12 "error" "$out/build.log" | head -80; exit 1
fi
(cd "$lean" && ".lake/build/bin/$exe") > "$out/lean.txt"
if diff "$out/jvm.txt" "$out/lean.txt"; then
  echo "java2lean $suite: $(wc -l < "$out/jvm.txt") classes agree with the JVM"
else
  echo "java2lean $suite: the model and the JVM disagree"; exit 1
fi
