import CompilerAnalyzeGen
import Clj.Reader

open Clj

/-- Sequential top-level analysis of the macroexpanded core corpus. The state is threaded the
way a compile-then-eval loop threads its compiler state: a `def` interns its Var, so later forms
resolve it. A failed form is counted and the previous state is kept; this is a coverage probe,
not a claim that the whole of core.clj compiles yet. -/
partial def collectDefs : Value → List Value
  | Value.lst (Value.sym "quote" :: _) => []
  | Value.lst xs =>
      match xs with
      | Value.sym "def" :: name :: _ => name :: (xs.drop 3).flatMap collectDefs
      | _ => xs.flatMap collectDefs
  | Value.vec xs => xs.flatMap collectDefs
  | Value.setv xs => xs.flatMap collectDefs
  | Value.mapv xs => xs.flatMap (fun (k, v) => collectDefs k ++ collectDefs v)
  | _ => []

def main (args : List String) : IO Unit := do
  let path := args.headD ""
  if path.isEmpty then
    IO.println "core-analyze: usage: core-analyze <expanded.edn>"
    return
  let src ← IO.FS.readFile path
  match readForms src with
  | .error e => IO.println s!"core-analyze: read ERR {repr e}"
  | .ok forms =>
    let call := CompilerAnalyzeGen.javaCall 1000000
    let analyze (f : Value) : ARun Value :=
      CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", f]
    let stInit : CState :=
      match StateT.run Clj.ARun.getCurrentNS ({ currentNSName := "clojure.core" } : CState) with
      | .ok (_, s) => s
      | .error _ => { currentNSName := "clojure.core" }
    let stImported : CState :=
      match StateT.run Clj.ARun.importJavaLang stInit with
      | .ok (_, s) => s
      | .error _ => stInit
    let stBoot : CState :=
      match StateT.run Clj.ARun.bootstrapRT stImported with
      | .ok (_, s) => s
      | .error _ => stImported
    let defNames := (forms.flatMap collectDefs).map (fun v => valueString (symbolField v "name"))
    let stDeclared : CState :=
      match StateT.run (do
        for n in defNames do
          let _ ← Clj.ARun.defineVar n .nil
          pure ()) stBoot with
      | .ok (_, s) => s
      | .error _ => stBoot
    let stStubbed : CState :=
      match StateT.run Clj.ARun.installHostStubs stDeclared with
      | .ok (_, s) => s
      | .error _ => stDeclared
    let mut st : CState := stStubbed
    let mut ok := 0
    let mut fail := 0
    let mut failures : List String := []
    let mut reasons : List (String × Nat) := []
    let limit := match args[1]? with
      | some n => match n.toNat? with | some k => k | none => forms.length
      | none => forms.length
    let mut i := 0
    for f in forms.take limit do
      match StateT.run (analyze f) st with
      | .ok (_, st') =>
          st := st'
          ok := ok + 1
      | .error e =>
          fail := fail + 1
          let msg := (repr e).pretty
          if failures.length < 120 then
            failures := failures ++ [s!"{i}: {msg}"]
          match reasons.find? (fun (m, _) => m == msg) with
          | some (m, n) => reasons := reasons.map (fun (m', n') => if m' == m then (m', n' + 1) else (m', n'))
          | none => reasons := reasons ++ [(msg, 1)]
      i := i + 1
    IO.println s!"core-analyze: {ok}/{forms.take limit |>.length} forms analyzed, {fail} failed (of {forms.length})"
    for msg in failures do
      IO.println ("  first: " ++ msg)
    let top := reasons.mergeSort (fun a b => a.2 > b.2)
    for (msg, n) in top.take 12 do
      IO.println s!"  {n}x {msg}"
