import Clj.Reader

open Clj

/-- Read the macroexpanded core corpus produced by `tool/core_expand.clj`.
The point of this executable is that the same serialized forms the real Clojure
macroexpander produced are also accepted by the Lean reader. -/
def main (args : List String) : IO Unit := do
  let path := args.headD ""
  if path.isEmpty then
    IO.println "core-reader: usage: core-reader <expanded.edn>"
  else
    let src ← IO.FS.readFile path
    match readForms src with
    | .ok forms => IO.println s!"core-reader: read {forms.length} forms"
    | .error e => IO.println s!"core-reader: ERR {repr e}"
