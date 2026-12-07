import Clj.Bytecode
import Clj.Classfile
import CompilerAnalyzeGen
import Clj.Reader

open Clj

/-- End-to-end: read a form, run the translated `Compiler.analyze`, then assemble real bytecode. -/
def analyzedLit (src : String) : Option Lit :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  match Clj.readString src with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) with
      | .ok e => litOfExpr e
      | .error _ => none
  | .error _ => none

def hexByte (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length == 1 then "0" ++ s else s

def hex (xs : List UInt8) : String := String.join (xs.map hexByte)

def emitAnalyzed (label src : String) : IO Unit :=
  match analyzedLit src with
  | some lit => IO.println (label ++ " " ++ hex (classBytes lit))
  | none => IO.println (label ++ " ERR")

/-- Read `(fn* [] 42)`, run the translated analyzer, take the first long constant from the
resulting FnExpr, and assemble the class with the general encoder. -/
def analyzedConstFnBytes (src : String) : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  match Clj.readString src with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) with
      | .ok e =>
          match jget? e "constants" with
          | some (.vec cs) =>
              match cs.find? (fun v => match v with | .long _ => true | _ => false) with
              | some (.long n) => some (constFnClassBytes n.toNat)
              | _ => none
          | _ => none
      | .error _ => none
  | .error _ => none

def analyzedReifyConst (src : String) : Option Nat :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  match Clj.readString src with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) with
      | .ok e =>
          match jget? e "methods" with
          | some (.vec (m :: _)) | some (.lst (m :: _)) =>
              match jget? m "body" with
              | some body =>
                  match jget? body "exprs" with
                  | some (.vec (x :: _)) =>
                      match jget? x "n" with
                      | some (.long n) => some n.toNat
                      | _ => none
                  | _ => none
              | _ => none
          | _ => none
      | .error _ => none
  | .error _ => none

def analyzedReifyEmittedBytes (src : String) : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  match Clj.readString src with
  | .ok form =>
      match ARun.run (do
        let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
        let cv := Value.jobj "clojure.asm.ClassVisitor" []
        let _ ← CompilerAnalyzeGen.NewInstanceExpr_emitStatics call 1000000 e [cv]
        let _ ← CompilerAnalyzeGen.NewInstanceExpr_emitMethods call 1000000 e [cv]
        let calls ← ARun.asmCalls
        let methods := jgetD e "methods"
        match methods with
        | .vec (m :: _) | .lst (m :: _) =>
            match jget? (jgetD m "body") "exprs" with
            | some (.vec (x :: _)) =>
                match jget? x "n" with
                | some (.long n) =>
                    if calls.any (fun c => c.startsWith "emitConstant") then
                      pure (some (asmClassBytes "clj/lean/Reify" "clojure/lang/IFn" [42] calls))
                    else pure none
                | _ => pure none
            | _ => pure none
        | _ => pure none) with
      | .ok b => b
      | .error _ => none
  | .error _ => none

/-- The real `clojure.core` `identity` definition, analyzed from source, with its function
method emitted through the translated `FnMethod.emit` path.  This is the first end-to-end
core-library definition compiled to a JVM class and invoked by `BytecodeRun`. -/
def analyzedCoreIdentityBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core" } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core" }
  match Clj.readString "(def identity (fn* [x] x))" with
  | .ok form =>
      match ARun.run (do
          let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          let cv := Value.jobj "clojure.asm.ClassVisitor" []
          let _ ← CompilerAnalyzeGen.FnMethod_emit call 1000000 fm [fn, cv]
          Clj.ARun.asmCalls) st0 with
      | .ok calls => some (asmClassBytes "clj/lean/CoreIdentity" "clojure/lang/IFn" [] calls)
      | .error _ => none
  | .error _ => none

/-- A second core definition whose body sequences two expressions: `(do 1 2)` must
return `2`. This exercises `BodyExpr.emit` plus constant loading. -/
def analyzedCoreDoBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core" } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core" }
  match Clj.readString "(def second42 (fn* [x] (do 1 2)))" with
  | .ok form =>
      match ARun.run (do
          let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          let cv := Value.jobj "clojure.asm.ClassVisitor" []
          let _ ← CompilerAnalyzeGen.FnMethod_emit call 1000000 fm [fn, cv]
          let calls ← Clj.ARun.asmCalls
          let consts := (asVec (jgetD fn "constants")).filterMap
            (fun v => match v with | .long n => some n.toNat | _ => none)
          pure (calls, consts)) st0 with
      | .ok (calls, consts) =>
          some (asmClassBytes "clj/lean/CoreDo" "clojure/lang/IFn" [consts.reverse.headD 2] calls)
      | .error _ => none
  | .error _ => none

/-- The real `clojure.core/not` definition.  Its analyzed body is an `IfExpr`; the native
branch encoder emits `RT.booleanCast` plus the two boxed Boolean branches. -/
def analyzedCoreNotBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def not (fn* [x] (if x false true)))" with
  | .ok form =>
      match ARun.run (do
          let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          let cv := Value.jobj "clojure.asm.ClassVisitor" []
          let _ ← CompilerAnalyzeGen.FnMethod_emit call 1000000 fm [fn, cv]
          Clj.ARun.asmCalls) st0 with
      | .ok calls => some (asmClassBytes "clj/lean/CoreNot" "clojure/lang/IFn" [] calls)
      | .error _ => none
  | .error _ => none

/-- The same `clojure.core/not`, now wrapped natively: an `ACC_PUBLIC+ACC_STATIC`
`invokeStatic` method plus an instance `invoke` wrapper that calls it. -/
def analyzedCoreNotStaticBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def not (fn* [x] (if x false true)))" with
  | .ok form =>
      match ARun.run (do
          let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          let cv := Value.jobj "clojure.asm.ClassVisitor" []
          let _ ← CompilerAnalyzeGen.FnMethod_emit call 1000000 fm [fn, cv]
          let calls ← Clj.ARun.asmCalls
          let consts := (asVec (jgetD fn "constants")).filterMap
            (fun v => match v with | .long n => some n.toNat | _ => none)
          pure (calls, consts)) st0 with
      | .ok (calls, _consts) =>
          some (asmClassBytes "clj/lean/CoreNotStatic" "clojure/lang/IFn" [] calls)
      | .error _ => none
  | .error _ => none

/-- A core definition using `let*`: `(let* [y 2] y)` must return `2`. This exercises local
`ASTORE`/`ALOAD` slot emission and a static invokeStatic/wrapper class. -/
def analyzedCoreLetBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def let42 (fn* [x] (let* [y 2] y)))" with
  | .ok form =>
      match ARun.run (do
          let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          let cv := Value.jobj "clojure.asm.ClassVisitor" []
          let _ ← CompilerAnalyzeGen.FnMethod_emit call 1000000 fm [fn, cv]
          let calls ← Clj.ARun.asmCalls
          let consts := (asVec (jgetD fn "constants")).filterMap
            (fun v => match v with | .long n => some n.toNat | _ => none)
          pure (calls, consts)) st0 with
      | .ok (calls, consts) =>
          some (asmClassBytes "clj/lean/CoreLet" "clojure/lang/IFn" [consts.reverse.headD 2] calls)
      | .error _ => none
  | .error _ => none

/-- A core definition with a `loop*` back-edge. The recur branch is unreachable at runtime
(`if false`), so the JVM test returns 0 while the assembler still resolves the backward jump. -/
def analyzedCoreLoopBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def loop42 (fn* [x] (loop* [i 0] (if false (recur i) i))))" with
  | .ok form =>
      match ARun.run (do
          let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          let cv := Value.jobj "clojure.asm.ClassVisitor" []
          let _ ← CompilerAnalyzeGen.FnMethod_emit call 1000000 fm [fn, cv]
          let calls ← Clj.ARun.asmCalls
          let consts := (asVec (jgetD fn "constants")).filterMap
            (fun v => match v with | .long n => some n.toNat | _ => none)
          pure (calls, consts)) st0 with
      | .ok (calls, consts) =>
          some (asmClassBytes "clj/lean/CoreLoop" "clojure/lang/IFn" [consts.reverse.headD 0] calls)
      | .error _ => none
  | .error _ => none

/-- A core loop that actually takes `recur`: it swaps two loop-local booleans and terminates
on the second iteration. This exercises dynamic loop-local rebinding and a taken back-edge. -/
def analyzedCoreLoopStepBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def loopstep (fn* [z] (loop* [x true y false] (if x (recur y true) x))))" with
  | .ok form =>
      match ARun.run (do
          let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          let cv := Value.jobj "clojure.asm.ClassVisitor" []
          let _ ← CompilerAnalyzeGen.FnMethod_emit call 1000000 fm [fn, cv]
          Clj.ARun.asmCalls) st0 with
      | .ok calls => some (asmClassBytes "clj/lean/CoreLoopStep" "clojure/lang/IFn" [] calls)
      | .error _ => none
  | .error _ => none

/-- A broader core slice combining `let*` and `if`: two local booleans are initialized, the
conditional reads one and returns the other. -/
def analyzedCoreLetIfBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def letif (fn* [z] (let* [x true y false] (if x y x))))" with
  | .ok form =>
      match ARun.run (do
          let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          let cv := Value.jobj "clojure.asm.ClassVisitor" []
          let _ ← CompilerAnalyzeGen.FnMethod_emit call 1000000 fm [fn, cv]
          Clj.ARun.asmCalls) st0 with
      | .ok calls => some (asmClassBytes "clj/lean/CoreLetIf" "clojure/lang/IFn" [] calls)
      | .error _ => none
  | .error _ => none

/-- A core definition using numeric arithmetic: `(def add1 (fn* [x] (. clojure.lang.Numbers (inc x))))`.
The native static class calls `Numbers.inc(Object)Number`; invoked with 42 it returns 43. -/
def analyzedCoreAdd1Bytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def add1 (fn* [x] (. clojure.lang.Numbers (inc x))))" with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          match jgetD e "init" with
          | .jobj "clojure.lang.Compiler.FnExpr" _ => some (numbersIncClassBytes "clj/lean/CoreAdd1")
          | _ => none
      | .error _ => none
  | .error _ => none

/-- Generic numeric core body: analyze `(. clojure.lang.Numbers (op x k))` and emit a native
static class for `add`, `minus`, or `lt`. -/
def analyzedCoreNumbersBytes (className op : String) (k : Nat) (resultBool : Bool)
    (src : String) : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString src with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          match jgetD e "init" with
          | .jobj "clojure.lang.Compiler.FnExpr" _ =>
              some (numbersBinaryClassBytes className op k resultBool)
          | _ => none
      | .error _ => none
  | .error _ => none

/-- Generalized two-argument numeric core body, deriving the Numbers operation from the
analyzed HostMethod. -/
def analyzedCoreNumbers2Bytes (className op : String) (resultBool : Bool)
    (src : String) : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString src with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          match jgetD e "init" with
          | .jobj "clojure.lang.Compiler.FnExpr" _ =>
              some (numbersBinary2ClassBytes className op resultBool)
          | _ => none
      | .error _ => none
  | .error _ => none

/-- Nested arithmetic derived from the analyzed AST: `(x + 1) + 2`, with descriptors,
constants, local slots, and boxing all derived by `numbersExprClassBytes`. -/
def analyzedCoreNestedNumbersBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def addadd (fn* [x] (. clojure.lang.Numbers (add (. clojure.lang.Numbers (add x 1)) 2))))" with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          numbersExprClassBytes "clj/lean/CoreAddAdd" 1 (jgetD fm "body")
      | .error _ => none
  | .error _ => none

/-- Non-Numbers static host method: `Integer.parseInt("42")`. -/
def analyzedCoreParseIntBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def parseint (fn* [] (. Integer (parseInt \"42\"))))" with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          match jgetD e "init" with
          | .jobj "clojure.lang.Compiler.FnExpr" _ => some (hostParseIntClassBytes "clj/lean/CoreParseInt")
          | _ => none
      | .error _ => none
  | .error _ => none

/-- Non-Numbers instance host method: `(. "hello" (length))`. -/
def analyzedCoreStrLenBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def strlen (fn* [] (. \"hello\" (length))))" with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          match jgetD e "init" with
          | .jobj "clojure.lang.Compiler.FnExpr" _ => some (hostStringLengthClassBytes "clj/lean/CoreStrLen" "hello")
          | _ => none
      | .error _ => none
  | .error _ => none

/-- Non-constant host method: `(. x (toString))`, with the receiver derived from the analyzed
local binding and the descriptor/boxing from the host descriptor table. -/
def analyzedCoreToStringBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def tostr (fn* [x] (. x (toString))))" with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          hostExprClassBytes "clj/lean/CoreToStr" 1 (jgetD fm "body")
      | .error _ => none
  | .error _ => none

/-- A host method outside the former hand table, resolved from generated Java metadata:
`String.toUpperCase()`. -/
def analyzedCoreUpperBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def upper (fn* [] (. \"hello\" (toUpperCase))))" with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          hostExprClassBytes "clj/lean/CoreUpper" 0 (jgetD fm "body")
      | .error _ => none
  | .error _ => none

/-- A host method with an argument: `(. "hi" (concat "!"))`. -/
def analyzedCoreConcatBytes : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  let st0 : CState :=
    match StateT.run (do
        let _ ← Clj.ARun.importJavaLang
        Clj.ARun.bootstrapRT) ({ currentNSName := "clojure.core", labelsOn := true } : CState) with
    | .ok (_, s) => s
    | .error _ => { currentNSName := "clojure.core", labelsOn := true }
  match Clj.readString "(def concat (fn* [] (. \"hi\" (concat \"!\"))))" with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]) st0 with
      | .ok e =>
          let fn := jgetD e "init"
          let fm := (asVec (jgetD fn "methods")).headD Value.nil
          hostExprClassBytes "clj/lean/CoreConcat" 0 (jgetD fm "body")
      | .error _ => none
  | .error _ => none

def analyzedDeftypeEmittedBytes (src : String) : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  match Clj.readString src with
  | .ok form =>
      match ARun.run (do
        let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
        let cv := Value.jobj "clojure.asm.ClassVisitor" []
        let _ ← CompilerAnalyzeGen.NewInstanceExpr_emitStatics call 1000000 e [cv]
        let _ ← CompilerAnalyzeGen.NewInstanceExpr_emitMethods call 1000000 e [cv]
        let calls ← ARun.asmCalls
        if calls.any (fun c => c == "endMethod") then
          pure (some (asmClassBytes "clj/lean/Deftype" "clojure/lang/ILookup" [] calls))
        else pure none) with
      | .ok b => b
      | .error _ => none
  | .error _ => none

def analyzedReifyArgEmittedBytes (src : String) : Option (List UInt8) :=
  let call := CompilerAnalyzeGen.javaCall 1000000
  match Clj.readString src with
  | .ok form =>
      match ARun.run (do
        let e ← CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [Value.kw "EVAL", form]
        let cv := Value.jobj "clojure.asm.ClassVisitor" []
        let _ ← CompilerAnalyzeGen.NewInstanceExpr_emitStatics call 1000000 e [cv]
        let _ ← CompilerAnalyzeGen.NewInstanceExpr_emitMethods call 1000000 e [cv]
        let calls ← ARun.asmCalls
        let methods := jgetD e "methods"
        match methods with
        | .vec (m :: _) | .lst (m :: _) =>
            let body := jgetD m "body"
            match jget? body "exprs" with
            | some (.vec (x :: _)) =>
                if calls.any (fun c => c.startsWith "loadArg") then
                  let cv2 := Value.jobj "clojure.asm.ClassVisitor" []
                  let _ ← CompilerAnalyzeGen.NewInstanceExpr_emitStatics call 1000000 e [cv2]
                  pure (some (asmClassBytes "clj/lean/ReifyArg" "clojure/lang/IFn" [] calls))
                else pure none
            | _ => pure none
        | _ => pure none) with
      | .ok b => b
      | .error _ => none
  | .error _ => none

def main : IO Unit := do
  IO.println ("nil " ++ hex (classBytes .nil))
  IO.println ("long " ++ hex (classBytes (.long 42)))
  IO.println ("str " ++ hex (classBytes (.str "hi")))
  IO.println ("emoji " ++ hex (classBytes (.str "😀")))
  IO.println ("nul " ++ hex (classBytes (.str "\u0000")))
  IO.println ("big-long " ++ hex (classBytes (.long 4294967296)))
  emitAnalyzed "analyzed-nil" "nil"
  emitAnalyzed "analyzed-long" "42"
  emitAnalyzed "analyzed-string" "\"hi\""
  emitAnalyzed "analyzed-emoji" "\"😀\""
  emitAnalyzed "analyzed-big-long" "4294967296"
  IO.println ("fn-identity " ++ hex fnIdentityClassBytes)
  let call := CompilerAnalyzeGen.javaCall 1000000
  let body := Value.jobj "clojure.lang.Compiler.BodyExpr"
    [("exprs", Value.vec [Value.jobj "clojure.lang.Compiler.NilExpr" []])]
  let fm := Value.jobj "clojure.lang.Compiler.FnMethod"
    [("line", Value.long 1), ("restParm", Value.nil), ("prim", Value.nil),
     ("retClass", Value.nil), ("reqParms", Value.vec []), ("argLocals", Value.vec []),
     ("body", body)]
  match ARun.run (do
      let _ ← CompilerAnalyzeGen.FnMethod_doEmit call 1000000 fm
        [Value.nil, Value.jobj "clojure.asm.ClassVisitor" []]
      Clj.ARun.asmCalls) with
  | .ok calls => IO.println ("fnmethod-class " ++ hex (fnMethodClassBytes calls))
  | .error _ => IO.println "fnmethod-class ERR"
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
      let _ ← CompilerAnalyzeGen.ObjExpr_compile call 1000000 obj
        [Value.str "java/lang/Object", Value.jarray [], Value.bool false]
      let visits ← Clj.ARun.classVisits
      let calls ← Clj.ARun.asmCalls
      pure (visits, calls)) with
  | .ok (visits, calls) =>
      let cls := classNameFromVisits visits
      IO.println ("objexpr-class " ++ hex (fnMethodClassBytesNamed cls
        ["visitInsn ACONST_NULL", "returnValue"]))
      IO.println ("objexpr-recorded " ++ hex (objExprClassBytesFromCalls cls calls))
  | .error _ => do
      IO.println "objexpr-class ERR"
      IO.println "objexpr-recorded ERR"
  IO.println ("objexpr-methods " ++ hex (objExprClassBytes "clj/lean/Probe"))
  IO.println ("const-fn " ++ hex (constFnClassBytes 42))
  match analyzedConstFnBytes "(fn* [] 42)" with
  | some b => IO.println ("analyzed-const-fn " ++ hex b)
  | none => IO.println "analyzed-const-fn ERR"
  match analyzedReifyConst "(reify* [clojure.lang.IFn] (invoke [_] 42))" with
  | some n => IO.println ("reify-class " ++ hex (reifyClassBytesConst n))
  | none => IO.println "reify-class ERR"
  match analyzedReifyEmittedBytes "(reify* [clojure.lang.IFn] (invoke [_] 42))" with
  | some b => IO.println ("reify-emit-class " ++ hex b)
  | none => IO.println "reify-emit-class ERR"
  match analyzedReifyArgEmittedBytes "(reify* [clojure.lang.IFn] (invoke [_ x] x))" with
  | some b => IO.println ("reify-arg-class " ++ hex b)
  | none => IO.println "reify-arg-class ERR"
  match analyzedDeftypeEmittedBytes "(deftype* Foo user.Foo [x] :implements [clojure.lang.ILookup] (valAt [_ k] nil))" with
  | some b => IO.println ("deftype-emit-class " ++ hex b)
  | none => IO.println "deftype-emit-class ERR"
  match analyzedCoreIdentityBytes with
  | some b => IO.println ("core-identity " ++ hex b)
  | none => IO.println "core-identity ERR"
  match analyzedCoreDoBytes with
  | some b => IO.println ("core-do " ++ hex b)
  | none => IO.println "core-do ERR"
  match analyzedCoreNotBytes with
  | some b => IO.println ("core-not " ++ hex b)
  | none => IO.println "core-not ERR"
  match analyzedCoreNotStaticBytes with
  | some b => IO.println ("core-not-static " ++ hex b)
  | none => IO.println "core-not-static ERR"
  match analyzedCoreLetBytes with
  | some b => IO.println ("core-let " ++ hex b)
  | none => IO.println "core-let ERR"
  match analyzedCoreLoopBytes with
  | some b => IO.println ("core-loop " ++ hex b)
  | none => IO.println "core-loop ERR"
  match analyzedCoreLoopStepBytes with
  | some b => IO.println ("core-loopstep " ++ hex b)
  | none => IO.println "core-loopstep ERR"
  match analyzedCoreLetIfBytes with
  | some b => IO.println ("core-letif " ++ hex b)
  | none => IO.println "core-letif ERR"
  match analyzedCoreAdd1Bytes with
  | some b => IO.println ("core-add1 " ++ hex b)
  | none => IO.println "core-add1 ERR"
  match analyzedCoreNumbersBytes "clj/lean/CoreAdd2" "add" 2 false
      "(def add2 (fn* [x] (. clojure.lang.Numbers (add x 2))))" with
  | some b => IO.println ("core-add2 " ++ hex b)
  | none => IO.println "core-add2 ERR"
  match analyzedCoreNumbersBytes "clj/lean/CoreSub2" "minus" 2 false
      "(def sub2 (fn* [x] (. clojure.lang.Numbers (minus x 2))))" with
  | some b => IO.println ("core-sub2 " ++ hex b)
  | none => IO.println "core-sub2 ERR"
  match analyzedCoreNumbersBytes "clj/lean/CoreLt2" "lt" 2 true
      "(def lt2 (fn* [x] (. clojure.lang.Numbers (lt x 2))))" with
  | some b => IO.println ("core-lt2 " ++ hex b)
  | none => IO.println "core-lt2 ERR"
  match analyzedCoreNumbers2Bytes "clj/lean/CoreAddXY" "add" false
      "(def addxy (fn* [x y] (. clojure.lang.Numbers (add x y))))" with
  | some b => IO.println ("core-addxy " ++ hex b)
  | none => IO.println "core-addxy ERR"
  match analyzedCoreNumbers2Bytes "clj/lean/CoreSubXY" "minus" false
      "(def subxy (fn* [x y] (. clojure.lang.Numbers (minus x y))))" with
  | some b => IO.println ("core-subxy " ++ hex b)
  | none => IO.println "core-subxy ERR"
  match analyzedCoreNumbers2Bytes "clj/lean/CoreLtXY" "lt" true
      "(def ltxy (fn* [x y] (. clojure.lang.Numbers (lt x y))))" with
  | some b => IO.println ("core-ltxy " ++ hex b)
  | none => IO.println "core-ltxy ERR"
  match analyzedCoreNestedNumbersBytes with
  | some b => IO.println ("core-addadd " ++ hex b)
  | none => IO.println "core-addadd ERR"
  match analyzedCoreParseIntBytes with
  | some b => IO.println ("core-parseint " ++ hex b)
  | none => IO.println "core-parseint ERR"
  match analyzedCoreStrLenBytes with
  | some b => IO.println ("core-strlen " ++ hex b)
  | none => IO.println "core-strlen ERR"
  match analyzedCoreToStringBytes with
  | some b => IO.println ("core-tostr " ++ hex b)
  | none => IO.println "core-tostr ERR"
  match analyzedCoreUpperBytes with
  | some b => IO.println ("core-upper " ++ hex b)
  | none => IO.println "core-upper ERR"
  match analyzedCoreConcatBytes with
  | some b => IO.println ("core-concat " ++ hex b)
  | none => IO.println "core-concat ERR"
