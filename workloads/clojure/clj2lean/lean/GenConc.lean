import Clj

set_option linter.unusedVariables false

namespace GenConc

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | _ => none

/-- A value's classes, most specific first, for protocol dispatch (`find-protocol-impl`):
a deftype's instance's class, then its interfaces, then `Object`; else the runtime's. -/
def chainT (x : Value) : List String :=
  match x with
  | .jobj c [("@", _), ("type", _)] =>
    match typeSupers c with
    | some ss => c :: (ss.filter (· != "java.lang.Object")) ++ ["java.lang.Object"]
    | none => Clj.classChain x
  | _ => Clj.classChain x

/-- Id 95: a deftype's instance's supertypes, `nil` for another value. -/
def typeSupersV (args : List Value) : Value :=
  match args with
  | [.jobj c [("@", _), ("type", _)]] =>
    match typeSupers c with
    | some ss => .vec (ss.map .str)
    | none => .nil
  | _ => .nil

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure (Value.closure 3 []))
    Clj.swapV call a0 a1 [] 1000

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_101_m0 call env args
  | _ => .error (.arity "conc$atomic_incs$fn" args.length)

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
        Clj.derefM call a0)
      do
        let a0 ← (pure x0)
        Clj.derefM call a0

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_100_m0 call env args
  | _ => .error (.arity "conc/atomic-incs" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (do
      let a0 ← (do
        let a0 ← (pure c0)
        Clj.derefM call a0)
      let a0r ← Clj.realize call a0
      liftRun (Clj.inc a0r))
    Clj.resetV a0 a1

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_103_m0 call env args
  | _ => .error (.arity "conc$racy_incs$fn" args.length)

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
            Clj.derefM call a0)
          let a0r ← Clj.realize call a0
          liftRun (Clj.inc a0r))
        Clj.resetV a0 a1)
      let _ ← (do
        let a0 ← (pure x1)
        Clj.derefM call a0)
      do
        let a0 ← (pure x0)
        Clj.derefM call a0

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.arity "conc/racy-incs" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure (Value.long 42))
    Clj.deliverV a0 a1

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.arity "conc$handoff$fn" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      Clj.promiseV)
    let x1 ← (do
      let a0 ← (pure (Value.closure 105 [x0]))
      Clj.futureCallV a0)
    do
      let a0 ← (pure x0)
      Clj.derefM call a0

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_104_m0 call env args
  | _ => .error (.arity "conc/handoff" args.length)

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
  | _ => .error (.arity "conc$transfer_total$fn$fn" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 108 [c0, c1]))
    Clj.txRunV a0

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.arity "conc$transfer_total$fn" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure c0)
      Clj.derefM call a0)
    let a1 ← (do
      let a0 ← (pure c1)
      Clj.derefM call a0)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.add a0r a1r)

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_109_m0 call env args
  | _ => .error (.arity "conc$transfer_total$fn" args.length)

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
        Clj.derefM call a0)
      pure x3

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_106_m0 call env args
  | _ => .error (.arity "conc/transfer-total" args.length)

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
  | _ => .error (.arity "conc$commute_view$fn$fn" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 112 [c0, c1]))
    Clj.txRunV a0

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_111_m0 call env args
  | _ => .error (.arity "conc$commute_view$fn" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let x4 ← (do
      let a0 ← (pure c0)
      Clj.derefM call a0)
    let x5 ← (do
      let a0 ← (pure c1)
      let a1 ← (pure (Value.closure 3 []))
      Clj.commuteV call a0 a1 [])
    do
      let a0 ← (pure x4)
      let a1 ← (do
        let a0 ← (pure x5)
        let a0r ← Clj.realize call a0
        liftRun (Clj.dec a0r))
      pure (Value.vec [a0, a1])

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_113_m0 call env args
  | _ => .error (.arity "conc$commute_view$fn" args.length)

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
        Clj.derefM call a0)
      pure x3

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_110_m0 call env args
  | _ => .error (.arity "conc/commute-view" args.length)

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
  | _ => .error (.arity "conc$pingpong$fn" args.length)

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
  | _ => .error (.arity "conc/pingpong" args.length)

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
  | _ => .error (.arity "conc/closed-drain" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure (Value.long 42))
    Clj.putBlockingV a0 a1

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_118_m0 call env args
  | _ => .error (.arity "conc$alts_closed_put$fn" args.length)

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
          Clj.nthOrM call a0 a1 a2)
        let x5 ← (do
          let a0 ← (pure x3)
          let a1 ← (pure (Value.long 1))
          let a2 ← (pure Value.nil)
          Clj.nthOrM call a0 a1 a2)
        let x6 ← (do
          let a0 ← (pure x2)
          Clj.derefM call a0)
        do
          let a0 ← (pure x4)
          let a1 ← (do
            let a0 ← (pure x5)
            let a1 ← (pure x0)
            Clj.equivM call a0 a1)
          let a2 ← (pure x6)
          let a3 ← (do
            let a0 ← (pure x0)
            Clj.pollV a0)
          pure (Value.vec [a0, a1, a2, a3])

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_117_m0 call env args
  | _ => .error (.arity "conc/alts-closed-put" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let _ ← (do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.long 1))
      Clj.parkPutV a0 a1)
    do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.long 2))
      Clj.parkPutV a0 a1

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_120_m0 call env args
  | _ => .error (.arity "conc$go_pingpong$fn" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      Clj.chanV [])
    do
      let _ ← (do
        let a0 ← (pure (Value.closure 120 [x0]))
        let a1 ← (pure (Value.kw "clj2lean/go"))
        Clj.threadCallV [a0, a1])
      do
        let a0 ← (do
          let a0 ← (pure x0)
          Clj.takeBlockingV a0)
        let a1 ← (do
          let a0 ← (pure x0)
          Clj.takeBlockingV a0)
        pure (Value.vec [a0, a1])

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_119_m0 call env args
  | _ => .error (.arity "conc/go-pingpong" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure (Value.long 20))
    Clj.putBlockingV a0 a1

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_122_m0 call env args
  | _ => .error (.arity "conc$go_value$fn" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure (Value.long 1))
    let a1 ← (do
      let a0 ← (pure c0)
      Clj.parkTakeV a0)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.add a0r a1r)

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_123_m0 call env args
  | _ => .error (.arity "conc$go_value$fn" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      Clj.chanV [])
    do
      let _ ← (do
        let a0 ← (pure (Value.closure 122 [x0]))
        let a1 ← (pure (Value.kw "mixed"))
        Clj.threadCallV [a0, a1])
      do
        let a0 ← (do
          let a0 ← (pure (Value.closure 123 [x0]))
          let a1 ← (pure (Value.kw "clj2lean/go"))
          Clj.threadCallV [a0, a1])
        Clj.takeBlockingV a0

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_121_m0 call env args
  | _ => .error (.arity "conc/go-value" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure (Value.long 42))
    Clj.putBlockingV a0 a1

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_125_m0 call env args
  | _ => .error (.arity "conc$go_alts_twice$fn" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x5 ← (do
      let a0 ← (do
        let a0 ← (pure c0)
        let a1 ← (do
          let a0 ← (pure c1)
          let a1 ← (pure (Value.kw "x"))
          pure (Value.vec [a0, a1]))
        pure (Value.vec [a0, a1]))
      let a1 ← (pure (Value.kw "priority"))
      let a2 ← (pure (Value.bool true))
      Clj.parkAltsV a0 [a1, a2])
    let x6 ← (do
      let a0 ← (pure x5)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x7 ← (do
      let a0 ← (pure x5)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (pure c2)
      let a1 ← (pure (Value.closure 15 []))
      let a2 ← (pure x6)
      Clj.swapV call a0 a1 [a2] 1000

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_126_m0 call env args
  | _ => .error (.arity "conc$go_alts_twice$fn" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 1))
      Clj.chanV [a0])
    let x1 ← (do
      Clj.chanV [])
    let x2 ← (do
      let a0 ← (pure (Value.vec []))
      Clj.atomV a0)
    do
      let _ ← (do
        let a0 ← (pure x1)
        Clj.closeChanV a0)
      do
        let x3 ← (do
          let a0 ← (pure (Value.closure 125 [x0]))
          Clj.futureCallV a0)
        let x4 ← (do
          let a0 ← (pure (Value.closure 126 [x0, x1, x2]))
          let a1 ← (pure (Value.kw "clj2lean/go"))
          Clj.threadCallV [a0, a1])
        do
          let _ ← (do
            let a0 ← (pure x3)
            Clj.derefM call a0)
          let _ ← (do
            let a0 ← (pure x4)
            Clj.takeBlockingV a0)
          do
            let a0 ← (pure x2)
            Clj.derefM call a0

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_124_m0 call env args
  | _ => .error (.arity "conc/go-alts-twice" args.length)

def fn_128_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let _ ← (do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.closure 3 []))
      Clj.swapV call a0 a1 [] 1000)
    do
      let a0 ← (pure (Value.long 1))
      let a1 ← (pure (Value.long 2))
      pure (Value.vec [a0, a1])

def fn_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_128_m0 call env args
  | _ => .error (.arity "conc$shared_lazy$fn" args.length)

def fn_129_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c1 := env.getD 0 Value.nil
  do
    let a0 ← (pure c1)
    Clj.firstM call a0

def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_129_m0 call env args
  | _ => .error (.arity "conc$shared_lazy$fn" args.length)

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.atomV a0)
    let x1 ← (do
      let a0 ← (pure (Value.closure 128 [x0]))
      Clj.lazySeq a0)
    let x2 ← (do
      let a0 ← (pure (Value.closure 129 [x1]))
      Clj.futureCallV a0)
    do
      let _ ← (do
        let a0 ← (pure x1)
        Clj.firstM call a0)
      let _ ← (do
        let a0 ← (pure x2)
        Clj.derefM call a0)
      do
        let a0 ← (pure x0)
        Clj.derefM call a0

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_127_m0 call env args
  | _ => .error (.arity "conc/shared-lazy" args.length)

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
  | 120 => some (fn_120 call env args)
  | 119 => some (fn_119 call env args)
  | 122 => some (fn_122 call env args)
  | 123 => some (fn_123 call env args)
  | 121 => some (fn_121 call env args)
  | 125 => some (fn_125 call env args)
  | 126 => some (fn_126 call env args)
  | 124 => some (fn_124 call env args)
  | 128 => some (fn_128 call env args)
  | 129 => some (fn_129 call env args)
  | 127 => some (fn_127 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | _, _, _ => none

/-- Id 96: a deftype's instance's method by name and arity, `nil` if it has none. -/
def typeMethodV (env args : List Value) : Value :=
  match env, args with
  | [.str name, .long n], [.jobj c [("@", _), ("type", _)]] =>
    match cljMethod c name n.toNat with
    | some i => .closure i []
    | none => .nil
  | _, _ => .nil

/-- Java's call of `owner.sig` on a value the Java translation did not make. -/
def foreign (call : Value → List Value → M Value) (args : List Value) : M Value :=
  match args with
  | recv :: .str owner :: .str sig :: rest =>
    let name := (Java.sigShape sig).1
    match recv with
    | .closure _ _ =>
      if name == "compare" then do
        -- AFunction.compare: a boolean answer is "less than"; else a number's int value
        match ← call recv rest with
        | .bool true => pure (.long (-1))
        | .bool false =>
          match rest with
          | [a, b] => do
            match ← call recv [b, a] with
            | .bool true => pure (.long 1)
            | _ => pure (.long 0)
          | _ => pure (.long 0)
        | v => pure (Java.convert "int" v)
      else match Clj.cljInterop call recv name rest with
        | some r => r
        | none => Jdk.invoke call recv owner sig rest
    | .jobj c fs =>
      match fs.lookup "__reify" with
      | some (.mapv ms) =>
        match ms.find? (fun (k, _) => match k with
            | .str k' => k' == owner ++ "/" ++ name || k'.endsWith ("/" ++ name)
            | _ => false) with
        | some (_, f) => call f (recv :: rest)
        | none => Jdk.invoke call recv owner sig rest
      | _ =>
        match cljMethod c name rest.length with
        | some i => call (Value.closure i []) (recv :: rest)
        | none =>
          if owner != "java.lang.Object" && ((typeSupers c).getD []).contains owner then
            -- a deftype compiles no body for an interface method it does not define
            .error (.thrown (Clj.exceptionV "java.lang.AbstractMethodError"
              (.str s!"{c}.{name} is abstract")))
          else
          match Clj.cljInterop call recv name rest with
          | some r => r
          | none => Jdk.invoke call recv owner sig rest
    | _ =>
      match Clj.cljInterop call recv name rest with
      | some r => r
      | none => Jdk.invoke call recv owner sig rest
  | _ => .error (.unsupported "foreign call")

def call (fuel : Nat) (f : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
    match f with
    | .closure id env =>
        -- a deftype's supertypes and methods for the runtime (95, 96), Java-style calls on
        -- Clojure's objects (97, 99), the runtime's, this one's
        if id == 95 then pure (typeSupersV args)
        else if id == 96 then pure (typeMethodV env args)
        else if id == 97 || id == 99 then foreign (call n) args
        else
        match Clj.applyCore (call n) id (env ++ args) with
        | some r => r
        | none =>
            match applyGenerated (call n) id env args with
            | some r => r
            | none => .error (.external s!"no generated function with id {id}")
    | f@(.jobj c [("@", _), ("type", _)]) =>
        -- a deftype's instance as a fn: its IFn invoke
        match cljMethod c "invoke" args.length with
        | some i => call n (.closure i []) (f :: args)
        | none => .error (.type "apply on a non-function")
    | f =>
        match Clj.applyValue f args with
        | some r => r
        | none => .error (.type "apply on a non-function")

def defNames : List (String × Nat) := [("conc/alts-closed-put", 117), ("conc/atomic-incs", 100), ("conc/closed-drain", 116), ("conc/commute-view", 110), ("conc/go-alts-twice", 124), ("conc/go-pingpong", 119), ("conc/go-value", 121), ("conc/handoff", 104), ("conc/pingpong", 114), ("conc/racy-incs", 102), ("conc/shared-lazy", 127), ("conc/transfer-total", 106)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenConc
