import Clj

set_option linter.unusedVariables false

namespace GenTotal

open Clj

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (pure x0)
    let a2r ← Clj.realizeColl call a2
    Clj.reduceV call a0 a1 a2r

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_100_m0 call env args
  | _ => .error (.arity "total/sum" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure x1)
    let a0r ← Clj.realizeColl call a0
    let a1r ← Clj.realizeColl call a1
    liftRun (Clj.multiply a0r a1r)

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_102_m0 call env args
  | _ => .error (.arity "total$sum_squares$fn" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (do
      let a0 ← (pure (Value.closure 102 []))
      let a1 ← (pure x0)
      let a1r ← Clj.realizeColl call a1
      Clj.mapV call a0 a1r)
    let a2r ← Clj.realizeColl call a2
    Clj.reduceV call a0 a1 a2r

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_101_m0 call env args
  | _ => .error (.arity "total/sum-squares" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure (Value.long 0))
    let a0r ← Clj.realizeColl call a0
    let a1r ← Clj.realizeColl call a1
    liftRun (Clj.gt a0r a1r)

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_104_m0 call env args
  | _ => .error (.arity "total$count_positives$fn" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 104 []))
      let a1 ← (pure x0)
      let a1r ← Clj.realizeColl call a1
      Clj.filterV call a0 a1r)
    let a0r ← Clj.realizeColl call a0
    liftRun (Clj.countV a0r)

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_103_m0 call env args
  | _ => .error (.arity "total/count-positives" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (pure x0)
    if truthy t then
      do
        let a0 ← (pure x1)
        let a1 ← (pure x2)
        let a0r ← Clj.realizeColl call a0
        let a1r ← Clj.realizeColl call a1
        liftRun (Clj.add a0r a1r)
    else
      pure x1
  )

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_105_m0 call env args
  | _ => .error (.arity "total/add-if" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a0r ← Clj.realizeColl call a0
      let a1r ← Clj.realizeColl call a1
      liftRun (Clj.minus a0r a1r))
    do
      let a0 ← (pure x1)
      let a1 ← (pure x1)
      let a0r ← Clj.realizeColl call a0
      let a1r ← Clj.realizeColl call a1
      liftRun (Clj.multiply a0r a1r)

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_106_m0 call env args
  | _ => .error (.arity "total/normalize" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    pure (Value.vec [a0, a1])

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_107_m0 call env args
  | _ => .error (.arity "total/pair" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x1)
      Clj.firstM call a0)
    let a1 ← (do
      let a0 ← (pure x1)
      Clj.secondM call a0)
    let a0r ← Clj.realizeColl call a0
    let a1r ← Clj.realizeColl call a1
    liftRun (Clj.add a0r a1r)

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_109_m0 call env args
  | _ => .error (.arity "total$sum_pairs$fn" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (do
      let a0 ← (pure (Value.closure 109 []))
      let a1 ← (pure x0)
      let a1r ← Clj.realizeColl call a1
      Clj.mapV call a0 a1r)
    let a2r ← Clj.realizeColl call a2
    Clj.reduceV call a0 a1 a2r

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_108_m0 call env args
  | _ => .error (.arity "total/sum-pairs" args.length)

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 100 => some (fn_100 call env args)
  | 102 => some (fn_102 call env args)
  | 101 => some (fn_101 call env args)
  | 104 => some (fn_104 call env args)
  | 103 => some (fn_103 call env args)
  | 105 => some (fn_105 call env args)
  | 106 => some (fn_106 call env args)
  | 107 => some (fn_107 call env args)
  | 109 => some (fn_109 call env args)
  | 108 => some (fn_108 call env args)
  | _ => none

def call (fuel : Nat) (f : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
    match f with
    | .closure id env =>
        match Clj.applyCore (call n) id (env ++ args) with
        | some r => r
        | none =>
            match applyGenerated (call n) id env args with
            | some r => r
            | none => .error (.external s!"no generated function with id {id}")
    | f =>
        match Clj.applyValue f args with
        | some r => r
        | none => .error (.type "apply on a non-function")

def defNames : List (String × Nat) := [("total/add-if", 105), ("total/count-positives", 103), ("total/normalize", 106), ("total/pair", 107), ("total/sum", 100), ("total/sum-pairs", 108), ("total/sum-squares", 101)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenTotal
