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
  let _ := callFn
  match ARun.run (do
      let protoVar := varNew (symbolNew none "user") (symbolNew none "P")
      let methodVar0 := varNew (symbolNew none "user") (symbolNew none "proto-m")
      let methodVar ← Clj.jset methodVar0 "_meta"
        (.mapv [(Value.kw "protocol", protoVar)])
      let _ ← xEvalTopApply extendFn [atype, protoVar, .mapv [(method, impl)]]
      xEvalTopApply methodVar [Value.str "x"]) {} with
  | .ok v => IO.println (argString v)
  | .error e => IO.println ("ERR " ++ Err.brief e)
