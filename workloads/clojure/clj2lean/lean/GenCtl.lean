import Clj

set_option linter.unusedVariables false

namespace GenCtl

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
  | _ => .error (.arity "ctl/kw-get" args.length)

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
  | _ => .error (.arity "ctl/classify" args.length)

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
    let a1r ← Clj.realizeColl call a1
    Clj.mapvV call a0 a1r

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.arity "ctl/classify-all" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  Clj.tryV
    (
      do
        let a0 ← (pure (Value.long 10))
        let a1 ← (pure x0)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.quotV a0r a1r)
    )
    [
      ("java.lang.ArithmeticException", fun x1 => (
        do
          let a0 ← (pure (Value.str "div: "))
          let a1 ← (do
            let a0 ← (pure x1)
            let a0r ← Clj.realize call a0
            liftRun (Clj.exMessageV a0r))
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.strV [a0r, a1r])
      ))
    ]
    none

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_103_m0 call env args
  | _ => .error (.arity "ctl/safe-div" args.length)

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
  | _ => .error (.arity "ctl/divs" args.length)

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
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.exInfoV [a0r, a1r]))
        Clj.throwV x
    )
    [
      ("clojure.lang.ExceptionInfo", fun x0 => (
        do
          let a0 ← (do
            let a0 ← (pure x0)
            let a0r ← Clj.realize call a0
            liftRun (Clj.exMessageV a0r))
          let a1 ← (do
            let a0 ← (pure x0)
            let a0r ← Clj.realize call a0
            liftRun (Clj.exDataV a0r))
          pure (Value.vec [a0, a1])
      ))
    ]
    none

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.arity "ctl/info-data" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  Clj.tryV
    (
      do
        let x ← (do
          let a0 ← (pure (Value.str "x"))
          let a1 ← (pure (Value.mapv []))
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.exInfoV [a0r, a1r]))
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
  | _ => .error (.arity "ctl/first-catch-wins" args.length)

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
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.exInfoV [a0r, a1r]))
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
            let a0r ← Clj.realize call a0
            liftRun (Clj.exMessageV a0r))
          Clj.swapV call a0 a1 [a2] 1000
      ))
    ]
    none

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_108_m0 call env args
  | _ => .error (.arity "ctl$finally_runs$fn" args.length)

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
        Clj.derefM call a0

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.arity "ctl/finally-runs" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x ← (do
      let a0 ← (pure (Value.str "out"))
      let a1 ← (do
        let k0 ← (pure (Value.kw "k"))
        let v0 ← (pure (Value.long 2))
        pure (Value.mapv [(k0, v0)]))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.exInfoV [a0r, a1r]))
    Clj.throwV x

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_109_m0 call env args
  | _ => .error (.arity "ctl/uncaught" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isZeroV a0r))
    if truthy t then
      pure (Value.long 1)
    else
      do
        let a0 ← (pure x0)
        let a1 ← (do
          let a0 ← (do
            let a0 ← (pure x0)
            let a0r ← Clj.realize call a0
            liftRun (Clj.dec a0r))
          call (Value.closure 110 []) [a0])
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.multiply a0r a1r)
  )

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_110_m0 call env args
  | _ => .error (.arity "ctl/fact" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isZeroV a0r))
    if truthy t then
      pure (Value.bool false)
    else
      do
        let a0 ← (do
          let a0 ← (pure x0)
          let a0r ← Clj.realize call a0
          liftRun (Clj.dec a0r))
        call (Value.closure 111 []) [a0]
  )

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_112_m0 call env args
  | _ => .error (.arity "ctl/od?" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isZeroV a0r))
    if truthy t then
      pure (Value.bool true)
    else
      do
        let a0 ← (do
          let a0 ← (pure x0)
          let a0r ← Clj.realize call a0
          liftRun (Clj.dec a0r))
        fn_112 call [] [a0]
  )

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_111_m0 call env args
  | _ => .error (.arity "ctl/ev?" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (pure x0)
    Clj.reduceM call a0 a1 a2

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_113_m0 call env args
    else .error (.arity "ctl/sum" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    pure (Value.vec [a0, a1])

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 1 then fn_114_m0 call env args
    else .error (.arity "ctl/head-and-rest" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (pure (Value.long 10))
      fn_110 call [] [a0])
    let a1 ← (do
      let a0 ← (pure (Value.long 10))
      fn_111 call [] [a0])
    let a2 ← (do
      let a0 ← (pure (Value.long 7))
      fn_112 call [] [a0])
    let a3 ← (do
      fn_113 call [] [])
    let a4 ← (do
      let a0 ← (pure (Value.long 1))
      let a1 ← (pure (Value.long 2))
      let a2 ← (pure (Value.long 3))
      fn_113 call [] [a0, a1, a2])
    let a5 ← (do
      let a0 ← (pure (Value.long 1))
      fn_114 call [] [a0])
    let a6 ← (do
      let a0 ← (pure (Value.long 1))
      let a1 ← (pure (Value.long 2))
      let a2 ← (pure (Value.long 3))
      fn_114 call [] [a0, a1, a2])
    let a7 ← (do
      let a0 ← (pure (Value.closure 113 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 4))
        let a1 ← (pure (Value.long 5))
        pure (Value.vec [a0, a1]))
      let a1r ← Clj.realizeColl call a1
      Clj.applyV call a0 [] a1r)
    pure (Value.vec [a0, a1, a2, a3, a4, a5, a6, a7])

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_115_m0 call env args
  | _ => .error (.arity "ctl/recursion-and-rest" args.length)

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    fn_114 call [] []

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_116_m0 call env args
  | _ => .error (.arity "ctl/arity-error" args.length)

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
  | 110 => some (fn_110 call env args)
  | 112 => some (fn_112 call env args)
  | 111 => some (fn_111 call env args)
  | 113 => some (fn_113 call env args)
  | 114 => some (fn_114 call env args)
  | 115 => some (fn_115 call env args)
  | 116 => some (fn_116 call env args)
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

def defNames : List (String × Nat) := [("ctl/arity-error", 116), ("ctl/classify", 101), ("ctl/classify-all", 102), ("ctl/divs", 104), ("ctl/ev?", 111), ("ctl/fact", 110), ("ctl/finally-runs", 107), ("ctl/first-catch-wins", 106), ("ctl/head-and-rest", 114), ("ctl/info-data", 105), ("ctl/kw-get", 100), ("ctl/od?", 112), ("ctl/recursion-and-rest", 115), ("ctl/safe-div", 103), ("ctl/sum", 113), ("ctl/uncaught", 109)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenCtl
