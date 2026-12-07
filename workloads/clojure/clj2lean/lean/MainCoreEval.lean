import CompilerAnalyzeGen
import Clj.Reader
import Clj.ExprEval

open Clj

/-- Sequential analyze-then-evaluate probe over the macroexpanded core corpus. The bootstrap
form (`in-ns`/`resetMeta`/thread bindings) is host initialization and is skipped by starting at
index 1; every ordinary core definition is analyzed and evaluated in order, with the state
threaded so later definitions see earlier roots. -/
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

partial def mentionsInNs : Value → Bool
  | .sym s => s == "in-ns" || s == "clojure.core/in-ns"
  | .lst xs => xs.any mentionsInNs
  | .vec xs => xs.any mentionsInNs
  | .setv xs => xs.any mentionsInNs
  | .mapv xs => xs.any (fun (k, v) => mentionsInNs k || mentionsInNs v)
  | _ => false

def formLabel (f : Value) : String :=
  match f with
  | .lst (.sym "def" :: name :: _) => valueString (symbolField name "name")
  | _ => ((repr f).pretty.take 80).toString

def main (args : List String) : IO Unit := do
  let path := args.headD ""
  if path.isEmpty then
    IO.println "core-eval: usage: core-eval <expanded.edn> [limit] [start]"
    return
  let src ← IO.FS.readFile path
  match readForms src with
  | .error e => IO.println s!"core-eval: read ERR {repr e}"
  | .ok forms =>
    let call := CompilerAnalyzeGen.javaCall 1000000
    let analyze (f : Value) : ARun Value :=
      Clj.ARun.withSavedLocals (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", f])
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
    let start := match args[2]? with
      | some n => match n.toNat? with | some k => k | none => 0
      | none => 0
    let limit := match args[1]? with
      | some n => match n.toNat? with | some k => k | none => forms.length
      | none => forms.length
    let selected := (forms.drop start).take limit
    let mut st : CState := stStubbed
    let mut analyzed := 0
    let mut evaluated := 0
    let mut fail := 0
    let mut failures : List String := []
    let mut reasons : List (String × Nat) := []
    let mut i := start
    for f in selected do
      match StateT.run (analyze f) st with
      | .error e =>
          fail := fail + 1
          let msg := Err.brief e
          if failures.length < 80 then
            failures := failures ++ [s!"{i} {formLabel f}: analyze: {msg}"]
          match reasons.find? (fun (m, _) => m == msg) with
          | some (m, n) => reasons := reasons.map (fun (m', n') => if m' == m then (m', n' + 1) else (m', n'))
          | none => reasons := reasons ++ [(msg, 1)]
      | .ok (e, st1) =>
          analyzed := analyzed + 1
          if start == 0 && i == 0 && mentionsInNs f then
            match StateT.run Clj.ARun.bootstrapHost st1 with
            | .ok (_, st2) =>
                st := st2
                evaluated := evaluated + 1
            | .error err =>
                fail := fail + 1
                let msg := Err.brief err
                failures := failures ++ [s!"{i}: bootstrap host: {msg}"]
          else
          match StateT.run (Clj.xEvalTop e) st1 with
          | .ok (_, st2) =>
              st := st2
              evaluated := evaluated + 1
          | .error err =>
              fail := fail + 1
              let msg := Err.brief err
              if failures.length < 80 then
                failures := failures ++ [s!"{i} {formLabel f} [{Clj.argString (Clj.classOfV e)}]: eval: {msg}"]
              match reasons.find? (fun (m, _) => m == msg) with
              | some (m, n) => reasons := reasons.map (fun (m', n') => if m' == m then (m', n' + 1) else (m', n'))
              | none => reasons := reasons ++ [(msg, 1)]
      i := i + 1
    IO.println s!"core-eval: analyzed {analyzed}/{selected.length}, evaluated {evaluated}/{selected.length}, failed {fail} (of {forms.length}, start {start})"
    if !st.loadedResources.isEmpty then
      IO.println s!"core-eval: host load boundary {st.loadedResources}"
    for msg in failures do
      IO.println ("  first: " ++ msg)
    let top := reasons.mergeSort (fun a b => a.2 > b.2)
    for (msg, n) in top.take 12 do
      IO.println s!"  {n}x {msg}"
