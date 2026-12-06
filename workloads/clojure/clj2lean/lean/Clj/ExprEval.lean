import Clj.Rt
import Clj.CompilerState

/-! Evaluation of the analyzed expression AST with explicit local frames.

`Compiler.java`'s `LetExpr.eval`/`LocalBindingExpr.eval` throw because locals only exist in
emitted bytecode. This module is the local-frame execution boundary for the translated
analyzer: it reads the analyzed `Expr` objects (`BodyExpr`, `IfExpr`, `LetExpr`,
`InvokeExpr`, `FnExpr`, `FnMethod`, `LocalBindingExpr`, ...), binds `LocalBinding.idx` slots in
an explicit environment, and applies `FnExpr` methods by arity. It replaces the raw-form
`EvalForm` interpreter for the analyzer differential; bytecode/ASM emission is still separate.
-/
namespace Clj

abbrev LocalEnv := List (Nat × Value)

def jgetD (o : Value) (name : String) (default : Value := .nil) : Value :=
  match o with
  | .jobj _ fs => (fs.find? (fun (n, _) => n == name)).map (fun (_, v) => v) |>.getD default
  | _ => default

def asVec (v : Value) : List Value :=
  match v with
  | .vec xs => xs
  | .lst xs => xs
  | _ => []

def asIdx (v : Value) : Nat :=
  match v with
  | .long n => n.toNat
  | _ => 0

def paramIdx (p : Value) : Nat := asIdx (jgetD p "idx")

def insertParam (p : Value) : List Value → List Value
  | [] => [p]
  | q :: qs => if paramIdx p <= paramIdx q then p :: q :: qs else q :: insertParam p qs

def sortParams (ps : List Value) : List Value :=
  ps.foldr (fun p acc => insertParam p acc) []

def lxLookup (env : LocalEnv) (idx : Nat) : Option Value :=
  env.reverse.find? (fun (i, _) => i == idx) |>.map Prod.snd

def lxExtend (env : LocalEnv) (idx : Nat) (v : Value) : LocalEnv :=
  env ++ [(idx, v)]

def lxEnvToValue (env : LocalEnv) : Value :=
  .vec (env.map (fun (i, v) => .vec [.long i, v]))

def lxEnvFromValue (v : Value) : LocalEnv :=
  (asVec v).filterMap fun x =>
    match x with
    | .vec [.long i, v] => some (i.toNat, v)
    | _ => none

mutual
  partial def xEvalExpr (e : Value) (env : LocalEnv) : Run Value := do
    let cls := match e with | .jobj c _ => c | _ => ""
    match cls with
    | "clojure.lang.Compiler.NilExpr" => pure .nil
    | "clojure.lang.Compiler.BooleanExpr" => pure (jgetD e "val")
    | "clojure.lang.Compiler.StringExpr" => pure (jgetD e "str")
    | "clojure.lang.Compiler.NumberExpr" => pure (jgetD e "n")
    | "clojure.lang.Compiler.KeywordExpr" => pure (jgetD e "k")
    | "clojure.lang.Compiler.ConstantExpr" => pure (jgetD e "v")
    | "clojure.lang.Compiler.EmptyExpr" => pure (jgetD e "coll")
    | "clojure.lang.Compiler.MetaExpr" => xEvalExpr (jgetD e "expr") env
    | "clojure.lang.Compiler.TheVarExpr" => pure (jgetD e "var")
    | "clojure.lang.Compiler.VarExpr" => pure (jgetD (jgetD e "var") "root")
    | "clojure.lang.Compiler.LocalBindingExpr" =>
        let idx := asIdx (jgetD (jgetD e "b") "idx")
        match lxLookup env idx with
        | some v => pure v
        | none => .error (.external s!"unbound local {idx}")
    | "clojure.lang.Compiler.BodyExpr" =>
        xEvalBody (asVec (jgetD e "exprs")) env
    | "clojure.lang.Compiler.IfExpr" => do
        let t ← xEvalExpr (jgetD e "testExpr") env
        if truthy t then xEvalExpr (jgetD e "thenExpr") env
        else xEvalExpr (jgetD e "elseExpr") env
    | "clojure.lang.Compiler.LetExpr" =>
        xEvalLet (match jgetD e "isLoop" with | .bool b => b | _ => false)
          (asVec (jgetD e "bindingInits")) (jgetD e "body") env
    | "clj.lean.SetMacroExpr" => xEvalExpr (jgetD e "target") env
    | "clojure.lang.Compiler.RecurExpr" => do
        let argv ← (asVec (jgetD e "args")).mapM (xEvalExpr · env)
        .error (.recur argv)
    | "clojure.lang.Compiler.InvokeExpr" => do
        let f ← xEvalExpr (jgetD e "fexpr") env
        let argv ← (asVec (jgetD e "args")).mapM (xEvalExpr · env)
        xApplyExpr f argv
    | "clojure.lang.Compiler.FnExpr" =>
        pure (.jobj "clj.lean.FnExprClosure" [("expr", e), ("env", lxEnvToValue env)])
    | _ => .error (.external s!"xEvalExpr: {cls}")

  partial def xEvalBody (xs : List Value) (env : LocalEnv) : Run Value :=
    match xs with
    | [] => pure .nil
    | [x] => xEvalExpr x env
    | x :: rest => do
        let _ ← xEvalExpr x env
        xEvalBody rest env

  partial def xEvalBindings (bis : List Value) (env : LocalEnv) :
      Run (LocalEnv × List Nat) :=
    match bis with
    | [] => pure (env, [])
    | bi :: rest => do
        let init ← xEvalExpr (jgetD bi "init") env
        let idx := asIdx (jgetD (jgetD bi "binding") "idx")
        let (env', idxs) ← xEvalBindings rest (lxExtend env idx init)
        pure (env', idx :: idxs)

  partial def xEvalLet (isLoop : Bool) (bis : List Value) (body : Value)
      (env : LocalEnv) : Run Value := do
    let (env', idxs) ← xEvalBindings bis env
    if !isLoop then xEvalExpr body env'
    else
      let rec run (env : LocalEnv) : Run Value := do
        let r := xEvalExpr body env
        match r with
        | Except.ok v => pure v
        | Except.error (.recur args) =>
            if args.length == idxs.length then
              let rec rebind (e : LocalEnv) (is : List Nat) (vs : List Value) : LocalEnv :=
                match is, vs with
                | i :: is', v :: vs' => rebind (lxExtend e i v) is' vs'
                | _, _ => e
              run (rebind env idxs args)
            else .error (.arity "loop recur" args.length)
        | Except.error e => .error e
      run env' 

  partial def xApplyExpr (f : Value) (args : List Value) : Run Value := do
    match f with
    | .jobj "clojure.lang.Var" _ =>
        let exp0 := jgetD f "expansion"
        let exp := if identicalV exp0 .nil then jgetD f "root" else exp0
        if identicalV exp .nil then .error (.external "apply on Var without expansion or root")
        else match exp with
          | .jobj "clj.lean.FnExprClosure" _ => xApplyExpr exp args
          | .jobj "clojure.lang.Compiler.FnExpr" _ =>
              xEvalExpr exp [] >>= fun c => xApplyExpr c args
          | _ => pure exp
    | .jobj "clj.lean.FnExprClosure" fs =>
        let fexpr := jgetD f "expr"
        let env := lxEnvFromValue (jgetD f "env")
        let methods := asVec (jgetD fexpr "methods")
        let candidates := methods.filter fun m =>
          (asVec (jgetD m "reqParms")).length == args.length
            && (match jgetD m "restParm" with | .nil => true | _ => false)
        match candidates with
        | m :: _ =>
            let params := sortParams (asVec (jgetD m "reqParms"))
            let rec bind (env : LocalEnv) : List Value → List Value → Run LocalEnv
              | [], [] => pure env
              | p :: ps, v :: vs => bind (lxExtend env (asIdx (jgetD p "idx")) v) ps vs
              | _, _ => .error (.arity "fn parameters" args.length)
            let env' ← bind env params args
            xEvalExpr (jgetD m "body") env'
        | [] => .error (.arity "fn invocation" args.length)
    | _ =>
        match applyValue f args with
        | some r => r
        | none => .error (.external "apply on unmodeled function")
end

def xInvokeAnalyzed (f : Value) (args : Value) : Run Value := do
  let xs ← seqList args
  xApplyExpr f xs

def evalAnalyzed (e : Value) : Run Value := xEvalExpr e []

/-- Stateful evaluation of an analyzed top-level form.

`xEvalExpr` is pure, but `def` and `(. (var m) (setMacro))` mutate Var state, so the top-level
form is evaluated in `ARun`. `BodyExpr` sequences the state updates, `DefExpr` evaluates its init
and binds the root through `ARun.bindRoot`, and the normalized `set-macro!` form marks the Var
after its root exists (matching the runtime order of the real host call). -/
partial def xEvalTop (e : Value) : ARun Value :=
  match e with
  | .jobj "clojure.lang.Compiler.BodyExpr" _ =>
      let rec go : List Value → ARun Value
        | [] => pure .nil
        | [x] => xEvalTop x
        | x :: xs => do
            let _ ← xEvalTop x
            go xs
      go (asVec (jgetD e "exprs"))
  | .jobj "clojure.lang.Compiler.DefExpr" _ => do
      let provided := match jgetD e "initProvided" with
        | .bool b => b
        | _ => false
      if provided then
        let root ← ARun.liftRun (xEvalExpr (jgetD e "init") [])
        ARun.bindRoot (jgetD e "var") root
      else pure (jgetD e "var")
  | .jobj "clj.lean.SetMacroExpr" _ => do
      let v ← xEvalTop (jgetD e "target")
      ARun.markMacroVar v
  | _ => ARun.liftRun (xEvalExpr e [])

end Clj
