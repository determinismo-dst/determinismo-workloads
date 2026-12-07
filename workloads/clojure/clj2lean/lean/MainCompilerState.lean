import Clj.CompilerState

open Clj

def bindingText : Option LocalBinding → String
  | some b => s!"{b.sym}@{b.idx} arg={b.isArg}"
  | none => "none"

def main : IO Unit := do
  let (x, st1) := CState.empty.registerLocal "x" false
  IO.println s!"register-x idx={x.idx} arg={x.isArg}"
  let (y, st2) := st1.registerLocal "y" true
  IO.println s!"register-y idx={y.idx} arg={y.isArg}"
  IO.println s!"lookup-x {bindingText (st2.lookup "x")}"
  IO.println s!"lookup-y {bindingText (st2.lookup "y")}"
  IO.println s!"lookup-z {bindingText (st2.lookup "z")}"
  let (x2, st3) := st2.registerLocal "x" false
  IO.println s!"shadow-x idx={x2.idx}"
  IO.println s!"lookup-shadow-x {bindingText (st3.lookup "x")}"
  IO.println s!"next-local {st3.nextLocal}"
  let st4 := st3.pushMethod.pushLoop
  IO.println s!"depth {st4.methodDepth}/{st4.loopDepth}"
  let ar := ARun.run (do
    let _ ← ARun.registerLocal "x" false
    let _ ← ARun.registerLocal "y" true
    ARun.lookupLocal "y")
  IO.println (match ar with
    | .ok (some b) => s!"arun y@{b.idx}"
    | _ => "arun none")
  let nsAr := ARun.run (do
    let _ ← ARun.defineVarIn "clojure.core" "x" (.long 7)
    let ns ← ARun.findNamespace (.sym "clojure.core")
    let v ← ARun.namespaceGetMappingV ns (symbolNew none "x")
    pure (match v with | .jobj "clojure.lang.Var" _ => (jget? v "root").getD .nil | v => v)) { currentNSName := "user" }
  IO.println (match nsAr with
    | .ok (.long n) => s!"ns-authoritative {n}"
    | _ => "ns-authoritative ERR")
