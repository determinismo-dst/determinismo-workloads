import Clj

set_option linter.unusedVariables false

namespace GenCtl

open Clj

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let t ← (do
        let k0 ← (pure (Value.kw "a"))
        let v0 ← (pure (Value.long 1))
        pure (Value.mapv [(k0, v0)]))
      liftRun (Clj.getV t (.kw "a")))
    let a1 ← (do
      let t ← (do
        let k0 ← (pure (Value.kw "a"))
        let v0 ← (pure (Value.long 1))
        pure (Value.mapv [(k0, v0)]))
      liftRun (Clj.getV t (.kw "b")))
    let a2 ← (do
      let t ← (pure Value.nil)
      liftRun (Clj.getV t (.kw "a")))
    pure (Value.vec [a0, a1, a2])

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_100_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/kw-get {args.length}")

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (pure x0)
    do
      let cx ← (pure x1)
      (do
        let ct ← (pure (Value.long 1))
        if Clj.equiv cx ct then
          pure (Value.kw "one")
        else
          (do
            let ct ← (pure (Value.long 2))
            if Clj.equiv cx ct then
              pure (Value.kw "two-or-three")
            else
              (do
                let ct ← (pure (Value.long 3))
                if Clj.equiv cx ct then
                  pure (Value.kw "two-or-three")
                else
                  (do
                    let ct ← (do
                    let a0 ← (pure (Value.long 1))
                    let a1 ← (pure (Value.long 2))
                    pure (Value.vec [a0, a1]))
                    if Clj.equiv cx ct then
                      pure (Value.kw "vector")
                    else
                      (do
                        let ct ← (pure (Value.kw "k"))
                        if Clj.equiv cx ct then
                          pure (Value.kw "keyword")
                        else
                          (do
                            let ct ← (pure (Value.str "s"))
                            if Clj.equiv cx ct then
                              pure (Value.kw "string")
                            else
                              pure (Value.kw "other")
                          )
                      )
                  )
              )
          )
      )

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_101_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/classify {args.length}")

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 101 []))
    let a1 ← (do
      let a0 ← (pure (Value.long 1))
      let a1 ← (pure (Value.long 2))
      let a2 ← (pure (Value.long 3))
      let a3 ← (pure (Value.kw "k"))
      let a4 ← (pure (Value.str "s"))
      let a5 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        pure (Value.vec [a0, a1]))
      let a6 ← (pure (Value.long 9))
      let a7 ← (pure Value.nil)
      pure (Value.vec [a0, a1, a2, a3, a4, a5, a6, a7]))
    Clj.mapvV call a0 a1

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/classify-all {args.length}")

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  Clj.tryV
    (
      do
        let a0 ← (pure (Value.long 10))
        let a1 ← (pure x0)
        liftRun (Clj.quotV a0 a1)
    )
    [
      ("java.lang.ArithmeticException", fun x1 => (
        do
          let a0 ← (pure (Value.str "div: "))
          let a1 ← (do
            let a0 ← (pure x1)
            liftRun (Clj.exMessageV a0))
          liftRun (Clj.strV [a0, a1])
      ))
    ]
    none

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_103_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/safe-div {args.length}")

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (pure (Value.long 2))
      fn_103 call [] [a0])
    let a1 ← (do
      let a0 ← (pure (Value.long 0))
      fn_103 call [] [a0])
    pure (Value.vec [a0, a1])

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_104_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/divs {args.length}")

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  Clj.tryV
    (
      do
        let x ← (do
          let a0 ← (pure (Value.str "boom"))
          let a1 ← (do
            let k0 ← (pure (Value.kw "a"))
            let v0 ← (pure (Value.long 1))
            pure (Value.mapv [(k0, v0)]))
          liftRun (Clj.exInfoV [a0, a1]))
        Clj.throwV x
    )
    [
      ("clojure.lang.ExceptionInfo", fun x0 => (
        do
          let a0 ← (do
            let a0 ← (pure x0)
            liftRun (Clj.exMessageV a0))
          let a1 ← (do
            let a0 ← (pure x0)
            liftRun (Clj.exDataV a0))
          pure (Value.vec [a0, a1])
      ))
    ]
    none

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/info-data {args.length}")

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  Clj.tryV
    (
      do
        let x ← (do
          let a0 ← (pure (Value.str "x"))
          let a1 ← (pure (Value.mapv []))
          liftRun (Clj.exInfoV [a0, a1]))
        Clj.throwV x
    )
    [
      ("java.lang.ArithmeticException", fun x0 => (
        pure (Value.kw "arith")
      )),
      ("java.lang.RuntimeException", fun x1 => (
        pure (Value.kw "runtime")
      )),
      ("java.lang.Exception", fun x2 => (
        pure (Value.kw "exception")
      ))
    ]
    none

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_106_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/first-catch-wins {args.length}")

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  Clj.tryV
    (
      Clj.tryV
        (
          do
            let _ ← (do
              let a0 ← (pure c0)
              let a1 ← (pure (Value.closure 15 []))
              let a2 ← (pure (Value.kw "body"))
              Clj.swapV call a0 a1 [a2] 1000)
            do
              let x ← (do
                let a0 ← (pure (Value.str "inner"))
                let a1 ← (pure (Value.mapv []))
                liftRun (Clj.exInfoV [a0, a1]))
              Clj.throwV x
        )
        []
        (some (
          do
            let a0 ← (pure c0)
            let a1 ← (pure (Value.closure 15 []))
            let a2 ← (pure (Value.kw "finally"))
            Clj.swapV call a0 a1 [a2] 1000
        ))
    )
    [
      ("java.lang.Exception", fun x1 => (
        do
          let a0 ← (pure c0)
          let a1 ← (pure (Value.closure 15 []))
          let a2 ← (do
            let a0 ← (pure x1)
            liftRun (Clj.exMessageV a0))
          Clj.swapV call a0 a1 [a2] 1000
      ))
    ]
    none

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_108_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl$finally_runs$fn {args.length}")

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.vec []))
      Clj.atomV a0)
    do
      let _ ← (do
        fn_108 call [x0] [])
      do
        let a0 ← (pure x0)
        Clj.derefV a0

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/finally-runs {args.length}")

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x ← (do
      let a0 ← (pure (Value.str "out"))
      let a1 ← (do
        let k0 ← (pure (Value.kw "k"))
        let v0 ← (pure (Value.long 2))
        pure (Value.mapv [(k0, v0)]))
      liftRun (Clj.exInfoV [a0, a1]))
    Clj.throwV x

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_109_m0 call env args
  | _ => .error (.external s!"unsupported arity: ctl/uncaught {args.length}")

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 100 => some (fn_100 call env args)
  | 101 => some (fn_101 call env args)
  | 102 => some (fn_102 call env args)
  | 103 => some (fn_103 call env args)
  | 104 => some (fn_104 call env args)
  | 105 => some (fn_105 call env args)
  | 106 => some (fn_106 call env args)
  | 108 => some (fn_108 call env args)
  | 107 => some (fn_107 call env args)
  | 109 => some (fn_109 call env args)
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

def defNames : List (String × Nat) := [("ctl/classify", 101), ("ctl/classify-all", 102), ("ctl/divs", 104), ("ctl/finally-runs", 107), ("ctl/first-catch-wins", 106), ("ctl/info-data", 105), ("ctl/kw-get", 100), ("ctl/safe-div", 103), ("ctl/uncaught", 109)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenCtl
