import Clj.Bytecode
import Clj.DynamicClassLoader

open Clj

def main : IO Unit := do
  let bytes := objExprClassBytes "clj/lean/Probe"
  match ({} : DynamicClassLoader).defineClass "clj/lean/Probe" bytes with
  | .ok (loader, name) =>
      IO.println s!"loaded {name} bytes={bytes.length} classes={loader.classes.length}"
  | .error e => IO.println s!"error {e}"
