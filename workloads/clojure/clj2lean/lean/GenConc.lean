import Clj

set_option linter.unusedVariables false

namespace GenConc

open Clj

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure (Value.closure 3 []))
    Clj.swapV call a0 a1 [] 1000

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_101_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$atomic_incs$fn {args.length}")

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.atomV a0)
    let x1 ← (do
      let a0 ← (pure (Value.closure 101 [x0]))
      Clj.futureCallV a0)
    do
      let _ ← (do
        let a0 ← (pure x0)
        let a1 ← (pure (Value.closure 3 []))
        Clj.swapV call a0 a1 [] 1000)
      let _ ← (do
        let a0 ← (pure x1)
        Clj.derefV a0)
      do
        let a0 ← (pure x0)
        Clj.derefV a0

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_100_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc/atomic-incs {args.length}")

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (do
      let a0 ← (do
        let a0 ← (pure c0)
        Clj.derefV a0)
      liftRun (Clj.inc a0))
    Clj.resetV a0 a1

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_103_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$racy_incs$fn {args.length}")

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.atomV a0)
    let x1 ← (do
      let a0 ← (pure (Value.closure 103 [x0]))
      Clj.futureCallV a0)
    do
      let _ ← (do
        let a0 ← (pure x0)
        let a1 ← (do
          let a0 ← (do
            let a0 ← (pure x0)
            Clj.derefV a0)
          liftRun (Clj.inc a0))
        Clj.resetV a0 a1)
      let _ ← (do
        let a0 ← (pure x1)
        Clj.derefV a0)
      do
        let a0 ← (pure x0)
        Clj.derefV a0

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc/racy-incs {args.length}")

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure (Value.long 42))
    Clj.deliverV a0 a1

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$handoff$fn {args.length}")

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      Clj.promiseV)
    let x1 ← (do
      let a0 ← (pure (Value.closure 105 [x0]))
      Clj.futureCallV a0)
    do
      let a0 ← (pure x0)
      Clj.derefV a0

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_104_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc/handoff {args.length}")

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 101 => some (fn_101 call env args)
  | 100 => some (fn_100 call env args)
  | 103 => some (fn_103 call env args)
  | 102 => some (fn_102 call env args)
  | 105 => some (fn_105 call env args)
  | 104 => some (fn_104 call env args)
  | _ => none

def call (fuel : Nat) (f : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
    match f with
    | .closure id env =>
        match Clj.applyCore (call n) id args with
        | some r => r
        | none =>
            match applyGenerated (call n) id env args with
            | some r => r
            | none => .error (.external s!"no generated function with id {id}")
    | f =>
        match Clj.applyValue f args with
        | some r => r
        | none => .error (.type "apply on a non-function")

def defNames : List (String × Nat) := [("conc/atomic-incs", 100), ("conc/handoff", 104), ("conc/racy-incs", 102)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenConc
