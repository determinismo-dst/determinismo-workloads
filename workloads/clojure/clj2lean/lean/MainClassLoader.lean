import Clj.Bytecode
import Clj.DynamicClassLoader
import CompilerAnalyzeGen

open Clj

def main : IO Unit := do
  let call := CompilerAnalyzeGen.javaCall 1000
  let obj := Value.jobj "clojure.lang.Compiler.ObjExpr"
    [("name", Value.str "clj.lean.Probe"), ("internalName", Value.str "clj/lean/Probe"),
     ("objtype", Value.str "clj/lean/Probe"), ("line", Value.long 1), ("column", Value.long 1),
     ("closes", Value.mapv []), ("closesExprs", Value.vec []), ("fields", Value.nil),
     ("constants", Value.vec []), ("usedConstants", Value.setv []),
     ("keywordCallsites", Value.vec []), ("protocolCallsites", Value.vec []),
     ("opts", Value.mapv []), ("src", Value.nil), ("classMeta", Value.nil),
     ("altCtorDrops", Value.long 0), ("letfn", Value.bool false),
     ("onceOnly", Value.bool false), ("isStatic", Value.bool false),
     ("hasMeta", Value.bool false)]
  match ARun.run (do
      let _ ← CompilerAnalyzeGen.ObjExpr_compile call obj
        [Value.str "java/lang/Object", Value.jarray [], Value.bool false]
      let visits ← Clj.ARun.classVisits
      let calls ← Clj.ARun.asmCalls
      pure (visits, calls)) with
  | .ok (visits, calls) =>
      let name := classNameFromVisits visits
      let bytes := objExprClassBytesFromCalls name calls
      match ({} : DynamicClassLoader).defineClass name bytes with
      | .ok (loader, loaded) =>
          IO.println s!"loaded {loaded} bytes={bytes.length} classes={loader.classes.length}"
      | .error e => IO.println s!"error {e}"
  | .error _ => IO.println "error compile"
