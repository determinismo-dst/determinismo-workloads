import Clj

set_option linter.unusedVariables false

namespace GenSet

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

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let x3 ← (liftRun (Clj.externalV "unmodeled call: clojure.set/bubble-max-key"))
    do
      let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/into"))
      let a1 ← (do
        let a0 ← (pure x3)
        Clj.firstM call a0)
      let a2 ← (do
        let a0 ← (pure x3)
        Clj.moreM call a0)
      Clj.reduceM call a0 a1 a2

def fn_100_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (do
      let a0 ← (pure x4)
      Clj.countM call a0)
    let a1 ← (do
      let a0 ← (pure x5)
      Clj.countM call a0)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.lt a0r a1r))
    if truthy t then
      do
        let a0 ← (pure (Value.closure 15 []))
        let a1 ← (pure x5)
        let a2 ← (pure x4)
        Clj.reduceM call a0 a1 a2
    else
      do
        let a0 ← (pure (Value.closure 15 []))
        let a1 ← (pure x4)
        let a2 ← (pure x5)
        Clj.reduceM call a0 a1 a2
  )

def fn_100_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  pure x6

def fn_100_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.setv [])

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_100_m1 call env args
  | 1 => fn_100_m2 call env args
  | 0 => fn_100_m3 call env args
  | _ => if args.length ≥ 2 then fn_100_m0 call env args
    else .error (.arity "clojure.set/union" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x4)
      Clj.countM call a0)
    liftRun (Clj.minus (Value.long 0) a0)

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_102_m0 call env args
  | _ => .error (.arity "clojure.set$intersection$fn" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  let x8 := args.getD 1 Value.nil
  let c6 := env.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure c6)
    let a1 ← (pure x8)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r))
    if truthy t then
      pure x7
    else
      do
        let a0 ← (pure x7)
        let a1 ← (pure x8)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.disjV a0r a1r)
  )

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_103_m0 call env args
  | _ => .error (.arity "clojure.set$intersection$fn" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let x3 ← (liftRun (Clj.externalV "unmodeled call: clojure.set/bubble-max-key"))
    do
      let a0 ← (pure (Value.closure 101 []))
      let a1 ← (do
        let a0 ← (pure x3)
        Clj.firstM call a0)
      let a2 ← (do
        let a0 ← (pure x3)
        Clj.moreM call a0)
      Clj.reduceM call a0 a1 a2

def fn_101_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let rec fn_101_m1_loop (fuel : Nat) (x5 : Value) (x6 : Value) : M Value :=
    match fuel with
    | 0 => .error .fuel
    | nfuel + 1 =>
        (do
          let t ← (do
          let a0 ← (do
            let a0 ← (pure x6)
            Clj.countM call a0)
          let a1 ← (do
            let a0 ← (pure x5)
            Clj.countM call a0)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.lt a0r a1r))
          if truthy t then
            do
              let a0 ← (pure x6)
              let a1 ← (pure x5)
              fn_101_m1_loop nfuel a0 a1
          else
            do
              let a0 ← (pure (Value.closure 103 [x6]))
              let a1 ← (pure x5)
              let a2 ← (pure x5)
              Clj.reduceM call a0 a1 a2
        )
  fn_101_m1_loop 1000000 x5 x6

def fn_101_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  pure x9

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_101_m1 call env args
  | 1 => fn_101_m2 call env args
  | _ => if args.length ≥ 2 then fn_101_m0 call env args
    else .error (.arity "clojure.set/intersection" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let c4 := env.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure c4)
    let a1 ← (pure x6)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r))
    if truthy t then
      do
        let a0 ← (pure x5)
        let a1 ← (pure x6)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.disjV a0r a1r)
    else
      pure x5
  )

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_105_m0 call env args
  | _ => .error (.arity "clojure.set$difference$fn" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let a0 ← (pure (Value.closure 104 []))
    let a1 ← (pure x0)
    let a2 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure x1)
      Clj.conjM call a0 a1)
    Clj.reduceM call a0 a1 a2

def fn_104_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (do
      let a0 ← (pure x3)
      Clj.countM call a0)
    let a1 ← (do
      let a0 ← (pure x4)
      Clj.countM call a0)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.lt a0r a1r))
    if truthy t then
      do
        let a0 ← (pure (Value.closure 105 [x4]))
        let a1 ← (pure x3)
        let a2 ← (pure x3)
        Clj.reduceM call a0 a1 a2
    else
      do
        let a0 ← (pure (Value.closure 26 []))
        let a1 ← (pure x3)
        let a2 ← (pure x4)
        Clj.reduceM call a0 a1 a2
  )

def fn_104_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  pure x7

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_104_m1 call env args
  | 1 => fn_104_m2 call env args
  | _ => if args.length ≥ 2 then fn_104_m0 call env args
    else .error (.arity "clojure.set/difference" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  (do
    let t ← (do
    let f ← (pure c0)
    let a0 ← (pure x3)
    call f [a0])
    if truthy t then
      pure x2
    else
      do
        let a0 ← (pure x2)
        let a1 ← (pure x3)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.disjV a0r a1r)
  )

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_107_m0 call env args
  | _ => .error (.arity "clojure.set$select$fn" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 107 [x0]))
    let a1 ← (pure x1)
    let a2 ← (pure x1)
    Clj.reduceM call a0 a1 a2

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_106_m0 call env args
  | _ => .error (.arity "clojure.set/select" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let x4 ← (pure x3)
    let x5 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x6 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    (do
      let t ← (do
      let a0 ← (pure c0)
      let a1 ← (pure x5)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.containsV a0r a1r))
      if truthy t then
        do
          let a0 ← (pure x2)
          let a1 ← (pure x6)
          let a2 ← (do
            let a0 ← (pure c0)
            let a1 ← (pure x5)
            Clj.getM call a0 a1)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          let a2r ← Clj.realize call a2
          liftRun (Clj.assocV a0r a1r a2r)
      else
        pure x2
    )

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_109_m0 call env args
  | _ => .error (.arity "clojure.set$rename_keys$fn" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 109 [x0]))
    let a1 ← (do
      let a0 ← (pure (Value.closure 30 []))
      let a1 ← (pure x0)
      let a2 ← (do
        let a0 ← (pure x1)
        let a0r ← Clj.realize call a0
        liftRun (Clj.keysV a0r))
      let a2r ← Clj.realizeColl call a2
      Clj.applyV call a0 [a1] a2r)
    let a2 ← (pure x1)
    Clj.reduceM call a0 a1 a2

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_108_m0 call env args
  | _ => .error (.arity "clojure.set/rename-keys" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c1 := env.getD 0 Value.nil
  do
    let x4 ← (do
      let a0 ← (pure x3)
      let a1 ← (pure c1)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.selectKeysV a0r a1r))
    do
      let a0 ← (pure x2)
      let a1 ← (pure x4)
      let a2 ← (do
        let a0 ← (do
          let a0 ← (pure x2)
          let a1 ← (pure x4)
          let a2 ← (pure (Value.setv []))
          Clj.getOrM call a0 a1 a2)
        let a1 ← (pure x3)
        Clj.conjM call a0 a1)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      liftRun (Clj.assocV a0r a1r a2r)

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_111_m0 call env args
  | _ => .error (.arity "clojure.set$index$fn" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 111 [x1]))
    let a1 ← (pure (Value.mapv []))
    let a2 ← (pure x0)
    Clj.reduceM call a0 a1 a2

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_110_m0 call env args
  | _ => .error (.arity "clojure.set/index" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  let x3 := args.getD 2 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure x3)
    let a2 ← (pure x2)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    let a2r ← Clj.realize call a2
    liftRun (Clj.assocV a0r a1r a2r)

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_113_m0 call env args
  | _ => .error (.arity "clojure.set$map_invert$fn" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 113 []))
      let a1 ← (do
        let a0 ← (pure (Value.mapv []))
        let a0r ← Clj.realize call a0
        liftRun (Clj.transientV a0r))
      let a2 ← (pure x0)
      let a2r ← Clj.realizeColl call a2
      Clj.reduceKvV call a0 a1 a2r)
    let a0r ← Clj.realize call a0
    liftRun (Clj.persistentV a0r)

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_112_m0 call env args
  | _ => .error (.arity "clojure.set/map-invert" args.length)

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  let x12 := args.getD 1 Value.nil
  let c9 := env.getD 0 Value.nil
  do
    let a0 ← (pure x11)
    let a1 ← (do
      let a0 ← (pure x12)
      let a1 ← (pure c9)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.merge2V a0r a1r))
    Clj.conjM call a0 a1

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_116_m0 call env args
  | _ => .error (.arity "clojure.set$join$fn$fn" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  do
    let x10 ← (do
      let f ← (pure c7)
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure x9)
          let a1 ← (do
            let a0 ← (pure c6)
            let a0r ← Clj.realize call a0
            liftRun (Clj.keysV a0r))
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.selectKeysV a0r a1r))
        let a1 ← (pure c6)
        fn_108 call [] [a0, a1])
      call f [a0])
    (do
      let t ← (pure x10)
      if truthy t then
        do
          let a0 ← (pure (Value.closure 116 [x9]))
          let a1 ← (pure x8)
          let a2 ← (pure x10)
          Clj.reduceM call a0 a1 a2
      else
        pure x8
    )

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_115_m0 call env args
  | _ => .error (.arity "clojure.set$join$fn" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x24 := args.getD 0 Value.nil
  let x25 := args.getD 1 Value.nil
  let c22 := env.getD 0 Value.nil
  do
    let a0 ← (pure x24)
    let a1 ← (do
      let a0 ← (pure x25)
      let a1 ← (pure c22)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.merge2V a0r a1r))
    Clj.conjM call a0 a1

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_118_m0 call env args
  | _ => .error (.arity "clojure.set$join$fn$fn" args.length)

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x21 := args.getD 0 Value.nil
  let x22 := args.getD 1 Value.nil
  let c16 := env.getD 0 Value.nil
  let c20 := env.getD 1 Value.nil
  do
    let x23 ← (do
      let f ← (pure c20)
      let a0 ← (do
        let a0 ← (pure x22)
        let a1 ← (pure c16)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.selectKeysV a0r a1r))
      call f [a0])
    (do
      let t ← (pure x23)
      if truthy t then
        do
          let a0 ← (pure (Value.closure 118 [x22]))
          let a1 ← (pure x21)
          let a2 ← (pure x23)
          Clj.reduceM call a0 a1 a2
      else
        pure x21
    )

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_117_m0 call env args
  | _ => .error (.arity "clojure.set$join$fn" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let x3 ← ((do
      let t ← (do
      let a0 ← (do
        let a0 ← (pure x0)
        Clj.countM call a0)
      let a1 ← (do
        let a0 ← (pure x1)
        Clj.countM call a0)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.lte a0r a1r))
      if truthy t then
        do
          let a0 ← (pure x0)
          let a1 ← (pure x1)
          let a2 ← (do
            let a0 ← (pure x2)
            fn_112 call [] [a0])
          pure (Value.vec [a0, a1, a2])
      else
        do
          let a0 ← (pure x1)
          let a1 ← (pure x0)
          let a2 ← (pure x2)
          pure (Value.vec [a0, a1, a2])
    ))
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
      let a0 ← (pure x3)
      let a1 ← (pure (Value.long 2))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x7 ← (do
      let a0 ← (pure x4)
      let a1 ← (do
        let a0 ← (pure x6)
        let a0r ← Clj.realize call a0
        liftRun (Clj.valsV a0r))
      fn_110 call [] [a0, a1])
    do
      let a0 ← (pure (Value.closure 115 [x6, x7]))
      let a1 ← (pure (Value.setv []))
      let a2 ← (pure x5)
      Clj.reduceM call a0 a1 a2

def fn_114_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x15 ← (do
      let a0 ← (pure x13)
      Clj.seqM call a0)
    (do
      let t ← (pure x15)
      if truthy t then
        do
          let a0 ← (pure x14)
          Clj.seqM call a0
      else
        pure x15
    ))
    if truthy t then
      do
        let x16 ← (do
          let a0 ← (do
            let a0 ← (do
              let a0 ← (do
                let a0 ← (pure x13)
                Clj.firstM call a0)
              let a0r ← Clj.realize call a0
              liftRun (Clj.keysV a0r))
            let a0r ← Clj.realize call a0
            liftRun (Clj.setV a0r))
          let a1 ← (do
            let a0 ← (do
              let a0 ← (do
                let a0 ← (pure x14)
                Clj.firstM call a0)
              let a0r ← Clj.realize call a0
              liftRun (Clj.keysV a0r))
            let a0r ← Clj.realize call a0
            liftRun (Clj.setV a0r))
          fn_101 call [] [a0, a1])
        let x17 ← ((do
          let t ← (do
          let a0 ← (do
            let a0 ← (pure x13)
            Clj.countM call a0)
          let a1 ← (do
            let a0 ← (pure x14)
            Clj.countM call a0)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.lte a0r a1r))
          if truthy t then
            do
              let a0 ← (pure x13)
              let a1 ← (pure x14)
              pure (Value.vec [a0, a1])
          else
            do
              let a0 ← (pure x14)
              let a1 ← (pure x13)
              pure (Value.vec [a0, a1])
        ))
        let x18 ← (do
          let a0 ← (pure x17)
          let a1 ← (pure (Value.long 0))
          let a2 ← (pure Value.nil)
          Clj.nthOrM call a0 a1 a2)
        let x19 ← (do
          let a0 ← (pure x17)
          let a1 ← (pure (Value.long 1))
          let a2 ← (pure Value.nil)
          Clj.nthOrM call a0 a1 a2)
        let x20 ← (do
          let a0 ← (pure x18)
          let a1 ← (pure x16)
          fn_110 call [] [a0, a1])
        do
          let a0 ← (pure (Value.closure 117 [x16, x20]))
          let a1 ← (pure (Value.setv []))
          let a2 ← (pure x19)
          Clj.reduceM call a0 a1 a2
    else
      pure (Value.setv [])
  )

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_114_m0 call env args
  | 2 => fn_114_m1 call env args
  | _ => .error (.arity "clojure.set/join" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let c1 := env.getD 0 Value.nil
  do
    let a0 ← (pure c1)
    let a1 ← (pure x3)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r)

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_120_m0 call env args
  | _ => .error (.arity "clojure.set$subset_QMARK_$fn" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (do
        let a0 ← (pure x0)
        Clj.countM call a0)
      let a1 ← (do
        let a0 ← (pure x1)
        Clj.countM call a0)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.lte a0r a1r))
    (do
      let t ← (pure x2)
      if truthy t then
        do
          let a0 ← (pure (Value.closure 120 [x1]))
          let a1 ← (pure x0)
          let a1r ← Clj.realizeColl call a1
          Clj.everyV call a0 a1r
      else
        pure x2
    )

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_119_m0 call env args
  | _ => .error (.arity "clojure.set/subset?" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x3)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r)

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_122_m0 call env args
  | _ => .error (.arity "clojure.set$superset_QMARK_$fn" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (do
        let a0 ← (pure x0)
        Clj.countM call a0)
      let a1 ← (do
        let a0 ← (pure x1)
        Clj.countM call a0)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.gte a0r a1r))
    (do
      let t ← (pure x2)
      if truthy t then
        do
          let a0 ← (pure (Value.closure 122 [x0]))
          let a1 ← (pure x1)
          let a1r ← Clj.realizeColl call a1
          Clj.everyV call a0 a1r
      else
        pure x2
    )

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_121_m0 call env args
  | _ => .error (.arity "clojure.set/superset?" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_100 call [] [a0, a1])
    Clj.countM call a0

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_123_m0 call env args
  | _ => .error (.arity "set-slice/union-count" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_100 call [] [a0, a1])
    let a1 ← (pure x2)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r)

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_124_m0 call env args
  | _ => .error (.arity "set-slice/union-has" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_100 call [] [])
    Clj.countM call a0

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_125_m0 call env args
  | _ => .error (.arity "set-slice/union-empty-count" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      fn_100 call [] [a0])
    Clj.countM call a0

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_126_m0 call env args
  | _ => .error (.arity "set-slice/union-one-count" args.length)

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_104 call [] [a0, a1])
    Clj.countM call a0

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_127_m0 call env args
  | _ => .error (.arity "set-slice/difference-count" args.length)

def fn_128_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    fn_119 call [] [a0, a1]

def fn_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_128_m0 call env args
  | _ => .error (.arity "set-slice/subset?" args.length)

def fn_129_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    fn_121 call [] [a0, a1]

def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_129_m0 call env args
  | _ => .error (.arity "set-slice/superset?" args.length)

def fn_131_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure (Value.long 0))
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.gt a0r a1r)

def fn_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_131_m0 call env args
  | _ => .error (.arity "set_slice$select_positive_count$fn" args.length)

def fn_130_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 131 []))
      let a1 ← (pure x0)
      fn_106 call [] [a0, a1])
    Clj.countM call a0

def fn_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_130_m0 call env args
  | _ => .error (.arity "set-slice/select-positive-count" args.length)

def fn_132_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_101 call [] [a0, a1])
    Clj.countM call a0

def fn_132 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_132_m0 call env args
  | _ => .error (.arity "set-slice/intersection-count" args.length)

def fn_133_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_110 call [] [a0, a1])
    Clj.countM call a0

def fn_133 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_133_m0 call env args
  | _ => .error (.arity "set-slice/index-count" args.length)

def fn_134_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_110 call [] [a0, a1])
    let a1 ← (pure x2)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r)

def fn_134 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_134_m0 call env args
  | _ => .error (.arity "set-slice/index-contains" args.length)

def fn_135_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_114 call [] [a0, a1])
    Clj.countM call a0

def fn_135 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_135_m0 call env args
  | _ => .error (.arity "set-slice/join-count" args.length)

def fn_136_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_114 call [] [a0, a1])
    let a1 ← (pure x2)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r)

def fn_136 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_136_m0 call env args
  | _ => .error (.arity "set-slice/join-has" args.length)

def fn_137_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (do
        let k0 ← (pure (Value.kw "a"))
        let v0 ← (pure (Value.kw "x"))
        pure (Value.mapv [(k0, v0)]))
      fn_108 call [] [a0, a1])
    let a1 ← (pure x1)
    Clj.getM call a0 a1

def fn_137 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_137_m0 call env args
  | _ => .error (.arity "set-slice/rename-get" args.length)

def fn_138_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      fn_112 call [] [a0])
    let a1 ← (pure x1)
    Clj.getM call a0 a1

def fn_138 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_138_m0 call env args
  | _ => .error (.arity "set-slice/invert-get" args.length)

def fn_139_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      fn_114 call [] [a0, a1, a2])
    Clj.countM call a0

def fn_139 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_139_m0 call env args
  | _ => .error (.arity "set-slice/join-keymap-count" args.length)

def fn_140_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      fn_114 call [] [a0, a1, a2])
    let a1 ← (pure x3)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r)

def fn_140 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_140_m0 call env args
  | _ => .error (.arity "set-slice/join-keymap-has" args.length)

def fn_141_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      fn_104 call [] [a0, a1, a2])
    Clj.countM call a0

def fn_141 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_141_m0 call env args
  | _ => .error (.arity "set-slice/difference-three-count" args.length)

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 100 => some (fn_100 call env args)
  | 102 => some (fn_102 call env args)
  | 103 => some (fn_103 call env args)
  | 101 => some (fn_101 call env args)
  | 105 => some (fn_105 call env args)
  | 104 => some (fn_104 call env args)
  | 107 => some (fn_107 call env args)
  | 106 => some (fn_106 call env args)
  | 109 => some (fn_109 call env args)
  | 108 => some (fn_108 call env args)
  | 111 => some (fn_111 call env args)
  | 110 => some (fn_110 call env args)
  | 113 => some (fn_113 call env args)
  | 112 => some (fn_112 call env args)
  | 116 => some (fn_116 call env args)
  | 115 => some (fn_115 call env args)
  | 118 => some (fn_118 call env args)
  | 117 => some (fn_117 call env args)
  | 114 => some (fn_114 call env args)
  | 120 => some (fn_120 call env args)
  | 119 => some (fn_119 call env args)
  | 122 => some (fn_122 call env args)
  | 121 => some (fn_121 call env args)
  | 123 => some (fn_123 call env args)
  | 124 => some (fn_124 call env args)
  | 125 => some (fn_125 call env args)
  | 126 => some (fn_126 call env args)
  | 127 => some (fn_127 call env args)
  | 128 => some (fn_128 call env args)
  | 129 => some (fn_129 call env args)
  | 131 => some (fn_131 call env args)
  | 130 => some (fn_130 call env args)
  | 132 => some (fn_132 call env args)
  | 133 => some (fn_133 call env args)
  | 134 => some (fn_134 call env args)
  | 135 => some (fn_135 call env args)
  | 136 => some (fn_136 call env args)
  | 137 => some (fn_137 call env args)
  | 138 => some (fn_138 call env args)
  | 139 => some (fn_139 call env args)
  | 140 => some (fn_140 call env args)
  | 141 => some (fn_141 call env args)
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

def defNames : List (String × Nat) := [("clojure.set/difference", 104), ("clojure.set/index", 110), ("clojure.set/intersection", 101), ("clojure.set/join", 114), ("clojure.set/map-invert", 112), ("clojure.set/rename-keys", 108), ("clojure.set/select", 106), ("clojure.set/subset?", 119), ("clojure.set/superset?", 121), ("clojure.set/union", 100), ("set-slice/difference-count", 127), ("set-slice/difference-three-count", 141), ("set-slice/index-contains", 134), ("set-slice/index-count", 133), ("set-slice/intersection-count", 132), ("set-slice/invert-get", 138), ("set-slice/join-count", 135), ("set-slice/join-has", 136), ("set-slice/join-keymap-count", 139), ("set-slice/join-keymap-has", 140), ("set-slice/rename-get", 137), ("set-slice/select-positive-count", 130), ("set-slice/subset?", 128), ("set-slice/superset?", 129), ("set-slice/union-count", 123), ("set-slice/union-empty-count", 125), ("set-slice/union-has", 124), ("set-slice/union-one-count", 126)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenSet
