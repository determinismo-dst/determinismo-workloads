import Clj.ExprEval

open Clj

/-- Model-level protocol check: `extend` records an implementation map, and the
`protocol-call` host path looks it up by protocol/type/method and applies the implementation.
The `protocol_diff.py` script compares this result with real Clojure. -/
def main : IO Unit := do
  let extendFn := Value.jobj "clj.lean.HostBoundaryFn" [("name", Value.str "extend")]
  let callFn := Value.jobj "clj.lean.HostBoundaryFn" [("name", Value.str "protocol-call")]
  let protocol := Value.sym "user.P"
  let atype := Value.sym "java.lang.String"
  let method := Value.kw "proto-m"
  let impl := Value.jobj "clj.lean.HostBoundaryFn" [("name", Value.str "const42")]
  match ARun.run (do
      let _ ← xEvalTopApply extendFn [atype, protocol, .mapv [(method, impl)]]
      let v ← xEvalTopApply callFn [protocol, atype, method, Value.str "x"]
      pure v) {} with
  | .ok v => IO.println (argString v)
  | .error e => IO.println ("ERR " ++ Err.brief e)
