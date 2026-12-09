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

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let _ ← (do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.closure 1 []))
      let a2 ← (pure (Value.long 3))
      Clj.alterV call a0 a1 [a2])
    do
      let a0 ← (pure c1)
      let a1 ← (pure (Value.closure 0 []))
      let a2 ← (pure (Value.long 3))
      Clj.alterV call a0 a1 [a2]

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_108_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$transfer_total$fn$fn {args.length}")

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 108 [c0, c1]))
    Clj.txRunV a0

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$transfer_total$fn {args.length}")

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure c0)
      Clj.derefV a0)
    let a1 ← (do
      let a0 ← (pure c1)
      Clj.derefV a0)
    liftRun (Clj.add a0 a1)

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_109_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$transfer_total$fn {args.length}")

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 10))
      Clj.refV a0)
    let x1 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.refV a0)
    let x2 ← (do
      let a0 ← (pure (Value.closure 107 [x0, x1]))
      Clj.futureCallV a0)
    let x3 ← (do
      let a0 ← (pure (Value.closure 109 [x0, x1]))
      Clj.txRunV a0)
    do
      let _ ← (do
        let a0 ← (pure x2)
        Clj.derefV a0)
      pure x3

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_106_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc/transfer-total {args.length}")

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let _ ← (do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.closure 3 []))
      Clj.alterV call a0 a1 [])
    do
      let a0 ← (pure c1)
      let a1 ← (pure (Value.closure 3 []))
      Clj.alterV call a0 a1 []

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_112_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$commute_view$fn$fn {args.length}")

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 112 [c0, c1]))
    Clj.txRunV a0

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_111_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$commute_view$fn {args.length}")

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let x4 ← (do
      let a0 ← (pure c0)
      Clj.derefV a0)
    let x5 ← (do
      let a0 ← (pure c1)
      let a1 ← (pure (Value.closure 3 []))
      Clj.commuteV call a0 a1 [])
    do
      let a0 ← (pure x4)
      let a1 ← (do
        let a0 ← (pure x5)
        liftRun (Clj.dec a0))
      pure (Value.vec [a0, a1])

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_113_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$commute_view$fn {args.length}")

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.refV a0)
    let x1 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.refV a0)
    let x2 ← (do
      let a0 ← (pure (Value.closure 111 [x0, x1]))
      Clj.futureCallV a0)
    let x3 ← (do
      let a0 ← (pure (Value.closure 113 [x0, x1]))
      Clj.txRunV a0)
    do
      let _ ← (do
        let a0 ← (pure x2)
        Clj.derefV a0)
      pure x3

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_110_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc/commute-view {args.length}")

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let _ ← (do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.long 1))
      Clj.putBlockingV a0 a1)
    do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.long 2))
      Clj.putBlockingV a0 a1

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_115_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$pingpong$fn {args.length}")

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      Clj.chanV [])
    do
      let _ ← (do
        let a0 ← (pure (Value.closure 115 [x0]))
        let a1 ← (pure (Value.kw "mixed"))
        Clj.threadCallV [a0, a1])
      do
        let a0 ← (do
          let a0 ← (pure x0)
          Clj.takeBlockingV a0)
        let a1 ← (do
          let a0 ← (pure x0)
          Clj.takeBlockingV a0)
        pure (Value.vec [a0, a1])

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_114_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc/pingpong {args.length}")

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 2))
      Clj.chanV [a0])
    do
      let _ ← (do
        let a0 ← (pure x0)
        let a1 ← (pure (Value.long 1))
        Clj.putBlockingV a0 a1)
      let _ ← (do
        let a0 ← (pure x0)
        let a1 ← (pure (Value.long 2))
        Clj.putBlockingV a0 a1)
      let _ ← (do
        let a0 ← (pure x0)
        Clj.closeChanV a0)
      do
        let a0 ← (do
          let a0 ← (pure x0)
          Clj.takeBlockingV a0)
        let a1 ← (do
          let a0 ← (pure x0)
          Clj.takeBlockingV a0)
        let a2 ← (do
          let a0 ← (pure x0)
          Clj.takeBlockingV a0)
        pure (Value.vec [a0, a1, a2])

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_116_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc/closed-drain {args.length}")

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure (Value.long 42))
    Clj.putBlockingV a0 a1

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_118_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc$alts_closed_put$fn {args.length}")

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 1))
      Clj.chanV [a0])
    let x1 ← (do
      Clj.chanV [])
    do
      let _ ← (do
        let a0 ← (pure x1)
        Clj.closeChanV a0)
      do
        let x2 ← (do
          let a0 ← (pure (Value.closure 118 [x0]))
          Clj.futureCallV a0)
        let x3 ← (do
          let a0 ← (do
            let a0 ← (pure x0)
            let a1 ← (do
              let a0 ← (pure x1)
              let a1 ← (pure (Value.kw "x"))
              pure (Value.vec [a0, a1]))
            pure (Value.vec [a0, a1]))
          let a1 ← (pure (Value.kw "priority"))
          let a2 ← (pure (Value.bool true))
          Clj.altsV a0 [a1, a2])
        let x4 ← (do
          let a0 ← (pure x3)
          let a1 ← (pure (Value.long 0))
          let a2 ← (pure Value.nil)
          liftRun (Clj.nthOrV a0 a1 a2))
        let x5 ← (do
          let a0 ← (pure x3)
          let a1 ← (pure (Value.long 1))
          let a2 ← (pure Value.nil)
          liftRun (Clj.nthOrV a0 a1 a2))
        let x6 ← (do
          let a0 ← (pure x2)
          Clj.derefV a0)
        do
          let a0 ← (pure x4)
          let a1 ← (do
            let a0 ← (pure x5)
            let a1 ← (pure x0)
            liftRun (Clj.equivV a0 a1))
          let a2 ← (pure x6)
          let a3 ← (do
            let a0 ← (pure x0)
            Clj.pollV a0)
          pure (Value.vec [a0, a1, a2, a3])

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_117_m0 call env args
  | _ => .error (.external s!"unsupported arity: conc/alts-closed-put {args.length}")

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 101 => some (fn_101 call env args)
  | 100 => some (fn_100 call env args)
  | 103 => some (fn_103 call env args)
  | 102 => some (fn_102 call env args)
  | 105 => some (fn_105 call env args)
  | 104 => some (fn_104 call env args)
  | 108 => some (fn_108 call env args)
  | 107 => some (fn_107 call env args)
  | 109 => some (fn_109 call env args)
  | 106 => some (fn_106 call env args)
  | 112 => some (fn_112 call env args)
  | 111 => some (fn_111 call env args)
  | 113 => some (fn_113 call env args)
  | 110 => some (fn_110 call env args)
  | 115 => some (fn_115 call env args)
  | 114 => some (fn_114 call env args)
  | 116 => some (fn_116 call env args)
  | 118 => some (fn_118 call env args)
  | 117 => some (fn_117 call env args)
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

def defNames : List (String × Nat) := [("conc/alts-closed-put", 117), ("conc/atomic-incs", 100), ("conc/closed-drain", 116), ("conc/commute-view", 110), ("conc/handoff", 104), ("conc/pingpong", 114), ("conc/racy-incs", 102), ("conc/transfer-total", 106)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenConc
