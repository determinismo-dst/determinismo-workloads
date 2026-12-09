import Clj

set_option linter.unusedVariables false

namespace GenTesser

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | "clojure.core.Eduction" => some ["clojure.lang.IType", "java.lang.Iterable", "clojure.lang.IReduceInit", "clojure.lang.Sequential", "java.lang.Object"]
  | "tesser.utils.UnsafePair" => some ["clojure.lang.IType", "tesser.utils.Pair", "java.lang.Object"]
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

def fn_148_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentHashMap/create")

def fn_148_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.mapv [])

def fn_148 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_148_m1 call env args
  | _ => if args.length ≥ 0 then fn_148_m0 call env args
    else .error (.arity "clojure.core/hash-map" args.length)

def fn_152_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/popThreadBindings")

def fn_152 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_152_m0 call env args
  | _ => .error (.arity "clojure.core/pop-thread-bindings" args.length)

def fn_154_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/pushThreadBindings")

def fn_154 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_154_m0 call env args
  | _ => .error (.arity "clojure.core/push-thread-bindings" args.length)

def fn_131_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let x1 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
    do
      do
        let _ ← (do
          let a0 ← (do
            let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
            let a1 ← (pure x1)
            fn_148 call [] [a0, a1])
          fn_154 call [] [a0])
        Clj.tryV
          (
            do
              let _ ← (do
                let a0 ← (pure (Value.closure 153 []))
                let a1 ← (pure x0)
                let a1r ← Clj.realizeColl call a1
                Clj.applyV call a0 [] a1r)
              do
                let a0 ← (pure x1)
                let a0r ← Clj.realize call a0
                liftRun (Clj.strV [a0r])
          )
          []
          (some (
            do
              fn_152 call [] []
          ))

def fn_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_131_m0 call env args
    else .error (.arity "clojure.core/pr-str" args.length)

def fn_141_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  let x3 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  let c0 := env.getD 0 Value.nil
  let x4 := Value.closure 141 env
  do
    let a0 ← (pure c0)
    let a1 ← (pure x1)
    let a2 ← (pure x2)
    let a3 ← (pure x3)
    let a3r ← Clj.realizeColl call a3
    Clj.applyV call a0 [a1, a2] a3r

def fn_141_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let x7 := Value.closure 141 env
  do
    let f ← (pure c0)
    let a0 ← (pure x5)
    let a1 ← (pure x6)
    call f [a0, a1]

def fn_141_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let x9 := Value.closure 141 env
  Clj.tryV
    (
      do
        let f ← (pure c0)
        let a0 ← (pure x8)
        call f [a0]
    )
    [
      ("clojure.lang.ArityException", fun x10 => (
        pure x8
      ))
    ]
    none

def fn_141_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let x11 := Value.closure 141 env
  do
    let f ← (pure c0)
    call f []

def fn_141 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_141_m1 call env args
  | 1 => fn_141_m2 call env args
  | 0 => fn_141_m3 call env args
  | _ => if args.length ≥ 2 then fn_141_m0 call env args
    else .error (.arity "tesser.utils$maybe_unary$wrapper" args.length)

def fn_140_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure (Value.closure 141 [x0])

def fn_140 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_140_m0 call env args
  | _ => .error (.arity "tesser.utils/maybe-unary" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let x3 := Value.closure 115 env
  do
    let x4 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "reducer-identity")))
    let x5 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "reducer")))
    let x6 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "post-reducer")))
    let x7 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "combiner-identity")))
    let x8 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "combiner")))
    let x9 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "post-combiner")))
    do
      let _ ← ((do
        let t ← (do
        let a0 ← (pure x2)
        let a1 ← (pure Value.nil)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
        if truthy t then
          pure Value.nil
        else
          do
            let x ← (do
              let a0 ← (do
                let a0 ← (pure (Value.str "Assert failed: "))
                let a1 ← (do
                  let a0 ← (do
                    let a0 ← (pure (Value.sym "nil?"))
                    let a1 ← (pure (Value.sym "downstream"))
                    pure (Value.lst [a0, a1]))
                  fn_131 call [] [a0])
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              pure (Clj.exceptionV "java.lang.AssertionError" a0))
            Clj.throwV x
      ))
      do
        let x10 ← (do
          let x11 ← (do
            let t ← (pure c0)
            liftRun (Clj.getV t (.kw "reducer")))
          (do
            let t ← (pure x11)
            if truthy t then
              pure x11
            else
              pure c0
          ))
        let x12 ← (do
          let x13 ← (do
            let t ← (pure c0)
            liftRun (Clj.getV t (.kw "combiner")))
          (do
            let t ← (pure x13)
            if truthy t then
              pure x13
            else
              pure x10
          ))
        let x14 ← (do
          let x15 ← (do
            let t ← (pure c0)
            liftRun (Clj.getV t (.kw "reducer-identity")))
          (do
            let t ← (pure x15)
            if truthy t then
              pure x15
            else
              do
                let x16 ← (do
                  let t ← (pure c0)
                  liftRun (Clj.getV t (.kw "identity")))
                (do
                  let t ← (pure x16)
                  if truthy t then
                    pure x16
                  else
                    pure x10
                )
          ))
        let x17 ← (do
          let x18 ← (do
            let t ← (pure c0)
            liftRun (Clj.getV t (.kw "combiner-identity")))
          (do
            let t ← (pure x18)
            if truthy t then
              pure x18
            else
              do
                let x19 ← (do
                  let t ← (pure c0)
                  liftRun (Clj.getV t (.kw "identity")))
                (do
                  let t ← (pure x19)
                  if truthy t then
                    pure x19
                  else
                    pure x12
                )
          ))
        let x20 ← (do
          let x21 ← (do
            let t ← (pure c0)
            liftRun (Clj.getV t (.kw "post-reducer")))
          (do
            let t ← (pure x21)
            if truthy t then
              pure x21
            else
              do
                let a0 ← (pure x10)
                fn_140 call [] [a0]
          ))
        let x22 ← (do
          let x23 ← (do
            let t ← (pure c0)
            liftRun (Clj.getV t (.kw "post-combiner")))
          (do
            let t ← (pure x23)
            if truthy t then
              pure x23
            else
              do
                let a0 ← (pure x12)
                fn_140 call [] [a0]
          ))
        do
          let a0 ← (pure (Value.kw "reducer-identity"))
          let a1 ← (pure x14)
          let a2 ← (pure (Value.kw "reducer"))
          let a3 ← (pure x10)
          let a4 ← (pure (Value.kw "post-reducer"))
          let a5 ← (pure x20)
          let a6 ← (pure (Value.kw "combiner-identity"))
          let a7 ← (pure x17)
          let a8 ← (pure (Value.kw "combiner"))
          let a9 ← (pure x12)
          let a10 ← (pure (Value.kw "post-combiner"))
          let a11 ← (pure x22)
          pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5), (a6, a7), (a8, a9), (a10, a11)])

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_115_m0 call env args
  | _ => .error (.arity "tesser.core$fold$build" args.length)

def fn_159_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (do
      let a0 ← (pure x0)
      Clj.countM call a0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isZeroV a0r))
    if truthy t then
      pure x1
    else
      liftRun (Clj.externalV "unmodeled new clojure.lang.ChunkedCons")
  )

def fn_159 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_159_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-cons" args.length)

def fn_160_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedFirst()" []

def fn_160 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_160_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-first" args.length)

def fn_161_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedMore()" []

def fn_161 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_161_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-rest" args.length)

def fn_162_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IChunkedSeq" x

def fn_162 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_162_m0 call env args
  | _ => .error (.arity "clojure.core/chunked-seq?" args.length)

def fn_144_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c4 := env.getD 0 Value.nil
  let c5 := env.getD 1 Value.nil
  let c6 := env.getD 2 Value.nil
  do
    let x7 ← (do
      let a0 ← (pure c4)
      Clj.seqM call a0)
    (do
      let t ← (pure x7)
      if truthy t then
        (do
          let t ← (do
          let a0 ← (pure x7)
          fn_162 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x7)
                fn_160 call [] [a0])
              let a1 ← (do
                let f ← (pure c6)
                let a0 ← (do
                  let a0 ← (pure x7)
                  fn_161 call [] [a0])
                let a1 ← (pure c5)
                call f [a0, a1])
              fn_159 call [] [a0, a1]
          else
            do
              let a0 ← (do
                let a0 ← (pure x7)
                Clj.firstM call a0)
              let a1 ← (do
                let f ← (pure c6)
                let a0 ← (do
                  let a0 ← (pure x7)
                  Clj.moreM call a0)
                let a1 ← (pure c5)
                call f [a0, a1])
              Clj.consM a0 a1
        )
      else
        (do
          let t ← (pure c5)
          if truthy t then
            do
              let f ← (pure c6)
              let a0 ← (do
                let a0 ← (pure c5)
                Clj.firstM call a0)
              let a1 ← (do
                let a0 ← (pure c5)
                Clj.nextM call a0)
              call f [a0, a1]
          else
            pure Value.nil
        )
    )

def fn_144 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_144_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat$fn" args.length)

def fn_143_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := Value.closure 143 env
  do
    let a0 ← (pure (Value.closure 144 [x4, x5, x6]))
    Clj.lazySeq a0

def fn_143 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_143_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat" args.length)

def fn_145_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c8 := env.getD 0 Value.nil
  let c9 := env.getD 1 Value.nil
  do
    let x10 ← (do
      let a0 ← (pure c8)
      Clj.seqM call a0)
    (do
      let t ← (pure x10)
      if truthy t then
        (do
          let t ← (do
          let a0 ← (pure x10)
          fn_162 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x10)
                fn_160 call [] [a0])
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x10)
                  fn_161 call [] [a0])
                let a1 ← (pure c9)
                call (Value.closure 142 []) [a0, a1])
              fn_159 call [] [a0, a1]
          else
            do
              let a0 ← (do
                let a0 ← (pure x10)
                Clj.firstM call a0)
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x10)
                  Clj.moreM call a0)
                let a1 ← (pure c9)
                call (Value.closure 142 []) [a0, a1])
              Clj.consM a0 a1
        )
      else
        pure c9
    )

def fn_145 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_145_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_146_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c11 := env.getD 0 Value.nil
  pure c11

def fn_146 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_146_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_147_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_147 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_147_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_142_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let x3 ← (pure (Value.closure 143 []))
    do
      let f ← (pure x3)
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        call (Value.closure 142 []) [a0, a1])
      let a1 ← (pure x2)
      call f [a0, a1]

def fn_142_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 145 [x8, x9]))
    Clj.lazySeq a0

def fn_142_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 146 [x11]))
    Clj.lazySeq a0

def fn_142_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 147 []))
    Clj.lazySeq a0

def fn_142 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_142_m1 call env args
  | 1 => fn_142_m2 call env args
  | 0 => fn_142_m3 call env args
  | _ => if args.length ≥ 2 then fn_142_m0 call env args
    else .error (.arity "clojure.core/concat" args.length)

def fn_157_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := Value.closure 157 env
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IPersistentVector" x

def fn_157 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_157_m0 call env args
  | _ => .error (.arity "clojure.core/vector?" args.length)

def fn_139_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_157 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        Clj.conjM call a0 a1
    else
      do
        let a0 ← (pure x0)
        let a1 ← (do
          let a0 ← (pure x1)
          let a0r ← Clj.realize call a0
          liftRun (Clj.listOfV [a0r]))
        fn_142 call [] [a0, a1]
  )

def fn_139 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_139_m0 call env args
  | _ => .error (.arity "tesser.utils/append" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure (Value.closure 115 [x0]))
    fn_139 call [] [a0, a1]

def fn_114_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x24 := args.getD 0 Value.nil
  do
    let a0 ← (pure x24)
    let a1 ← (pure (Value.vec []))
    call (Value.closure 114 []) [a0, a1]

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_114_m0 call env args
  | 1 => fn_114_m1 call env args
  | _ => .error (.arity "tesser.core/fold" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c5 := env.getD 0 Value.nil
  let c14 := env.getD 1 Value.nil
  do
    let x15 ← (pure c14)
    do
      let _ ← (do
        let x ← (pure x15)
        Clj.monitorEnterV x)
      Clj.tryV
        (
          (do
            let t ← (do
            let t ← (pure c5)
            (Clj.iterHasNextV call) t)
            if truthy t then
              do
                let t ← (pure c5)
                (Clj.iterNextV call) t
            else
              pure (Value.kw "tesser.core/finished")
          )
        )
        []
        (some (
          do
            let x ← (pure x15)
            Clj.monitorExitV x
        ))

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_122_m0 call env args
  | _ => .error (.arity "tesser.core$tesser$spawn$worker$fn" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c7 := env.getD 0 Value.nil
  let c8 := env.getD 1 Value.nil
  let c16 := env.getD 2 Value.nil
  let c18 := env.getD 3 Value.nil
  do
    let x19 ← (pure c18)
    do
      let _ ← (do
        let x ← (pure x19)
        Clj.monitorEnterV x)
      Clj.tryV
        (
          do
            let a0 ← (pure c8)
            let a1 ← (pure c7)
            let a2 ← (pure c16)
            Clj.swapV call a0 a1 [a2] 1000
        )
        []
        (some (
          do
            let x ← (pure x19)
            Clj.monitorExitV x
        ))

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_123_m0 call env args
  | _ => .error (.arity "tesser.core$tesser$spawn$worker$fn" args.length)

def fn_129_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (pure x0)
    if truthy t then
      pure (Value.bool false)
    else
      pure (Value.bool true)
  )

def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_129_m0 call env args
  | _ => .error (.arity "clojure.core/not" args.length)

def fn_130_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 9 []))
      let a1 ← (pure x0)
      let a2 ← (pure x1)
      let a3 ← (pure x2)
      let a3r ← Clj.realizeColl call a3
      Clj.applyV call a0 [a1, a2] a3r)
    fn_129 call [] [a0]

def fn_130_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x3)
      let a1 ← (pure x4)
      Clj.equivM call a0 a1)
    fn_129 call [] [a0]

def fn_130_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  pure (Value.bool false)

def fn_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_130_m1 call env args
  | 1 => fn_130_m2 call env args
  | _ => if args.length ≥ 2 then fn_130_m0 call env args
    else .error (.arity "clojure.core/not=" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  let c7 := env.getD 2 Value.nil
  let c8 := env.getD 3 Value.nil
  let x12 := Value.closure 121 env
  do
    let rec loop_121_0 (fuel : Nat)  : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          (do
            let t ← (do
            let x13 ← (do
              let x14 ← (pure c5)
              do
                fn_122 call [c5, x14] [])
            (do
              let t ← (do
              let a0 ← (pure (Value.kw "tesser.core/finished"))
              let a1 ← (pure x13)
              fn_130 call [] [a0, a1])
              if truthy t then
                do
                  let x16 ← (do
                    let f ← (pure c6)
                    let a0 ← (pure x13)
                    call f [a0])
                  let x17 ← (do
                    let x18 ← (pure c8)
                    do
                      fn_123 call [c7, c8, x16, x18] [])
                  do
                    let a0 ← (do
                      let a0 ← (pure x17)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r))
                    fn_129 call [] [a0]
              else
                pure Value.nil
            ))
            if truthy t then
              do
                loop_121_0 nfuel 
            else
              pure Value.nil
          )
    loop_121_0 1000000

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_121_m0 call env args
  | _ => .error (.arity "tesser.core$tesser$spawn$worker" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  let c7 := env.getD 2 Value.nil
  let c8 := env.getD 3 Value.nil
  let x11 := Value.closure 120 env
  do
    let a0 ← (pure (Value.closure 121 [c5, c6, c7, c8]))
    Clj.futureCallV a0

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_120_m0 call env args
  | _ => .error (.arity "tesser.core$tesser$spawn" args.length)

def fn_150_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let x ← (pure x0)
      Clj.instanceOfM call "java.lang.Long" x)
    (do
      let t ← (pure x1)
      if truthy t then
        pure x1
      else
        do
          let x2 ← (do
            let x ← (pure x0)
            Clj.instanceOfM call "java.lang.Integer" x)
          (do
            let t ← (pure x2)
            if truthy t then
              pure x2
            else
              do
                let x3 ← (do
                  let x ← (pure x0)
                  Clj.instanceOfM call "java.lang.Short" x)
                (do
                  let t ← (pure x3)
                  if truthy t then
                    pure x3
                  else
                    do
                      let x ← (pure x0)
                      Clj.instanceOfM call "java.lang.Byte" x
                )
          )
    )

def fn_150 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_150_m0 call env args
  | _ => .error (.arity "clojure.core/int?" args.length)

def fn_151_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    Clj.iterateSeq a0 a1

def fn_151 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_151_m0 call env args
  | _ => .error (.arity "clojure.core/iterate" args.length)

def fn_132_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x3 ← (do
      let a0 ← (pure x0)
      fn_150 call [] [a0])
    (do
      let t ← (pure x3)
      if truthy t then
        do
          let x4 ← (do
            let a0 ← (pure x1)
            fn_150 call [] [a0])
          (do
            let t ← (pure x4)
            if truthy t then
              do
                let a0 ← (pure x2)
                fn_150 call [] [a0]
            else
              pure x4
          )
      else
        pure x3
    ))
    if truthy t then
      do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        let a2 ← (pure x2)
        liftRun (Clj.rangeV [a0, a1, a2])
    else
      do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        let a2 ← (pure x2)
        liftRun (Clj.rangeV [a0, a1, a2])
  )

def fn_132_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x7 ← (do
      let a0 ← (pure x5)
      fn_150 call [] [a0])
    (do
      let t ← (pure x7)
      if truthy t then
        do
          let a0 ← (pure x6)
          fn_150 call [] [a0]
      else
        pure x7
    ))
    if truthy t then
      do
        let a0 ← (pure x5)
        let a1 ← (pure x6)
        liftRun (Clj.rangeV [a0, a1])
    else
      do
        let a0 ← (pure x5)
        let a1 ← (pure x6)
        liftRun (Clj.rangeV [a0, a1])
  )

def fn_132_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x8)
    fn_150 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
    else
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
  )

def fn_132_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 149 []))
    let a1 ← (pure (Value.long 0))
    fn_151 call [] [a0, a1]

def fn_132 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_132_m0 call env args
  | 2 => fn_132_m1 call env args
  | 1 => fn_132_m2 call env args
  | 0 => fn_132_m3 call env args
  | _ => .error (.arity "clojure.core/range" args.length)

def fn_134_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let c3 := env.getD 0 Value.nil
  let x6 := Value.closure 134 env
  (do
    let t ← (do
    let a0 ← (pure x4)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isReducedV a0r))
    if truthy t then
      pure x4
    else
      do
        let f ← (pure c3)
        let a0 ← (pure x4)
        let a1 ← (pure x5)
        call f [a0, a1]
  )

def fn_134 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_134_m0 call env args
  | _ => .error (.arity "tesser.core$chunk_combiner$c" args.length)

def fn_156_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    Clj.toArrayM call a0

def fn_156 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_156_m0 call env args
  | _ => .error (.arity "clojure.core/to-array" args.length)

def fn_133_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (pure x0)
    let x2 ← ((do
      let t ← (do
      let x ← (pure x1)
      Clj.instanceOfM call "clojure.lang.ISeq" x)
      if truthy t then
        (do
          let t ← (do
          let a0 ← (pure x1)
          Clj.nextM call a0)
          if truthy t then
            do
              let _ ← (do
                let a0 ← (pure x1)
                fn_156 call [] [a0])
              liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentArrayMap/createAsIfByAssoc")
          else
            (do
              let t ← (do
              let a0 ← (pure x1)
              Clj.seqM call a0)
              if truthy t then
                do
                  let a0 ← (pure x1)
                  Clj.firstM call a0
              else
                pure (Value.mapv [])
            )
        )
      else
        pure x1
    ))
    let x3 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "combiner"))
      Clj.getM call a0 a1)
    pure (Value.closure 134 [x3])

def fn_133 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_133_m0 call env args
  | _ => .error (.arity "tesser.core/chunk-combiner" args.length)

def fn_136_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let c3 := env.getD 0 Value.nil
  let c4 := env.getD 1 Value.nil
  let c5 := env.getD 2 Value.nil
  let x7 := Value.closure 136 env
  do
    let f ← (pure c5)
    let a0 ← (do
      let a0 ← (pure c3)
      let a1 ← (do
        let f ← (pure c4)
        call f [])
      let a2 ← (pure x6)
      let a2r ← Clj.realizeColl call a2
      Clj.reduceV call a0 a1 a2r)
    call f [a0]

def fn_136 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_136_m0 call env args
  | _ => .error (.arity "tesser.core$chunk_reducer$r" args.length)

def fn_135_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (pure x0)
    let x2 ← ((do
      let t ← (do
      let x ← (pure x1)
      Clj.instanceOfM call "clojure.lang.ISeq" x)
      if truthy t then
        (do
          let t ← (do
          let a0 ← (pure x1)
          Clj.nextM call a0)
          if truthy t then
            do
              let _ ← (do
                let a0 ← (pure x1)
                fn_156 call [] [a0])
              liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentArrayMap/createAsIfByAssoc")
          else
            (do
              let t ← (do
              let a0 ← (pure x1)
              Clj.seqM call a0)
              if truthy t then
                do
                  let a0 ← (pure x1)
                  Clj.firstM call a0
              else
                pure (Value.mapv [])
            )
        )
      else
        pure x1
    ))
    let x3 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "reducer"))
      Clj.getM call a0 a1)
    let x4 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "reducer-identity"))
      Clj.getM call a0 a1)
    let x5 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "post-reducer"))
      Clj.getM call a0 a1)
    pure (Value.closure 136 [x3, x4, x5])

def fn_135 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_135_m0 call env args
  | _ => .error (.arity "tesser.core/chunk-reducer" args.length)

def fn_138_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  do
    let f ← (pure x2)
    let a0 ← (pure x1)
    call f [a0]

def fn_138 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_138_m0 call env args
  | _ => .error (.arity "tesser.core$compile_fold$fn" args.length)

def fn_166_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedNext()" []

def fn_166 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_166_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-next" args.length)

def fn_165_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let rec fn_165_m0_loop (fuel : Nat) (x0 : Value) (x1 : Value) (x2 : Value) : M Value :=
    match fuel with
    | 0 => .error .fuel
    | nfuel + 1 =>
        do
          let x3 ← (do
            let a0 ← (pure x2)
            Clj.seqM call a0)
          (do
            let t ← (pure x3)
            if truthy t then
              (do
                let t ← (do
                let a0 ← (pure x3)
                fn_162 call [] [a0])
                if truthy t then
                  do
                    let a0 ← (pure x0)
                    let a1 ← (do
                      let t ← (do
                        let a0 ← (pure x3)
                        fn_160 call [] [a0])
                      let a0 ← (pure x0)
                      let a1 ← (pure x1)
                      Clj.jvirt call t "clojure.lang.IChunk" "reduce(clojure.lang.IFn,java.lang.Object)" [a0, a1])
                    let a2 ← (do
                      let a0 ← (pure x3)
                      fn_166 call [] [a0])
                    fn_165_m0_loop nfuel a0 a1 a2
                else
                  do
                    let a0 ← (pure x0)
                    let a1 ← (do
                      let f ← (pure x0)
                      let a0 ← (pure x1)
                      let a1 ← (do
                        let a0 ← (pure x3)
                        Clj.firstM call a0)
                      call f [a0, a1])
                    let a2 ← (do
                      let a0 ← (pure x3)
                      Clj.nextM call a0)
                    fn_165_m0_loop nfuel a0 a1 a2
              )
            else
              pure x1
          )
  fn_165_m0_loop 1000000 x0 x1 x2

def fn_165_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure x5)
      Clj.seqM call a0)
    (do
      let t ← (pure x6)
      if truthy t then
        do
          let a0 ← (pure x4)
          let a1 ← (do
            let a0 ← (pure x6)
            Clj.firstM call a0)
          let a2 ← (do
            let a0 ← (pure x6)
            Clj.nextM call a0)
          call (Value.closure 165 []) [a0, a1, a2]
      else
        do
          let f ← (pure x4)
          call f []
    )

def fn_165 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_165_m0 call env args
  | 2 => fn_165_m1 call env args
  | _ => .error (.arity "clojure.core/reduce0" args.length)

def fn_155_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 15 []))
    let a1 ← (pure (Value.lst []))
    let a2 ← (pure x0)
    fn_165 call [] [a0, a1, a2]

def fn_155 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_155_m0 call env args
  | _ => .error (.arity "clojure.core/reverse" args.length)

def fn_163_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.Fn" x

def fn_163 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_163_m0 call env args
  | _ => .error (.arity "clojure.core/fn?" args.length)

def fn_158_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← ((do
      let t ← (do
      let a0 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "reducer-identity")))
      fn_163 call [] [a0])
      if truthy t then
        pure Value.nil
      else
        do
          let x ← (do
            let a0 ← (do
              let a0 ← (pure (Value.str "Assert failed: "))
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x0)
                  fn_131 call [] [a0])
                let a1 ← (pure (Value.str " is missing a :reducer-identity fn"))
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              let a2 ← (pure (Value.str "\n"))
              let a3 ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.sym "fn?"))
                  let a1 ← (do
                    let a0 ← (pure (Value.kw "reducer-identity"))
                    let a1 ← (pure (Value.sym "f"))
                    pure (Value.lst [a0, a1]))
                  pure (Value.lst [a0, a1]))
                fn_131 call [] [a0])
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              let a2r ← Clj.realize call a2
              let a3r ← Clj.realize call a3
              liftRun (Clj.strV [a0r, a1r, a2r, a3r]))
            pure (Clj.exceptionV "java.lang.AssertionError" a0))
          Clj.throwV x
    ))
    let _ ← ((do
      let t ← (do
      let a0 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "reducer")))
      fn_163 call [] [a0])
      if truthy t then
        pure Value.nil
      else
        do
          let x ← (do
            let a0 ← (do
              let a0 ← (pure (Value.str "Assert failed: "))
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x0)
                  fn_131 call [] [a0])
                let a1 ← (pure (Value.str " is missing a :reducer fn"))
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              let a2 ← (pure (Value.str "\n"))
              let a3 ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.sym "fn?"))
                  let a1 ← (do
                    let a0 ← (pure (Value.kw "reducer"))
                    let a1 ← (pure (Value.sym "f"))
                    pure (Value.lst [a0, a1]))
                  pure (Value.lst [a0, a1]))
                fn_131 call [] [a0])
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              let a2r ← Clj.realize call a2
              let a3r ← Clj.realize call a3
              liftRun (Clj.strV [a0r, a1r, a2r, a3r]))
            pure (Clj.exceptionV "java.lang.AssertionError" a0))
          Clj.throwV x
    ))
    let _ ← ((do
      let t ← (do
      let a0 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "post-reducer")))
      fn_163 call [] [a0])
      if truthy t then
        pure Value.nil
      else
        do
          let x ← (do
            let a0 ← (do
              let a0 ← (pure (Value.str "Assert failed: "))
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x0)
                  fn_131 call [] [a0])
                let a1 ← (pure (Value.str " is missing a :post-reducer fn"))
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              let a2 ← (pure (Value.str "\n"))
              let a3 ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.sym "fn?"))
                  let a1 ← (do
                    let a0 ← (pure (Value.kw "post-reducer"))
                    let a1 ← (pure (Value.sym "f"))
                    pure (Value.lst [a0, a1]))
                  pure (Value.lst [a0, a1]))
                fn_131 call [] [a0])
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              let a2r ← Clj.realize call a2
              let a3r ← Clj.realize call a3
              liftRun (Clj.strV [a0r, a1r, a2r, a3r]))
            pure (Clj.exceptionV "java.lang.AssertionError" a0))
          Clj.throwV x
    ))
    let _ ← ((do
      let t ← (do
      let a0 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "combiner-identity")))
      fn_163 call [] [a0])
      if truthy t then
        pure Value.nil
      else
        do
          let x ← (do
            let a0 ← (do
              let a0 ← (pure (Value.str "Assert failed: "))
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x0)
                  fn_131 call [] [a0])
                let a1 ← (pure (Value.str " is missing a :combiner-identity fn"))
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              let a2 ← (pure (Value.str "\n"))
              let a3 ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.sym "fn?"))
                  let a1 ← (do
                    let a0 ← (pure (Value.kw "combiner-identity"))
                    let a1 ← (pure (Value.sym "f"))
                    pure (Value.lst [a0, a1]))
                  pure (Value.lst [a0, a1]))
                fn_131 call [] [a0])
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              let a2r ← Clj.realize call a2
              let a3r ← Clj.realize call a3
              liftRun (Clj.strV [a0r, a1r, a2r, a3r]))
            pure (Clj.exceptionV "java.lang.AssertionError" a0))
          Clj.throwV x
    ))
    let _ ← ((do
      let t ← (do
      let a0 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "combiner")))
      fn_163 call [] [a0])
      if truthy t then
        pure Value.nil
      else
        do
          let x ← (do
            let a0 ← (do
              let a0 ← (pure (Value.str "Assert failed: "))
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x0)
                  fn_131 call [] [a0])
                let a1 ← (pure (Value.str " is missing a :combiner fn"))
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              let a2 ← (pure (Value.str "\n"))
              let a3 ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.sym "fn?"))
                  let a1 ← (do
                    let a0 ← (pure (Value.kw "combiner"))
                    let a1 ← (pure (Value.sym "f"))
                    pure (Value.lst [a0, a1]))
                  pure (Value.lst [a0, a1]))
                fn_131 call [] [a0])
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              let a2r ← Clj.realize call a2
              let a3r ← Clj.realize call a3
              liftRun (Clj.strV [a0r, a1r, a2r, a3r]))
            pure (Clj.exceptionV "java.lang.AssertionError" a0))
          Clj.throwV x
    ))
    let _ ← ((do
      let t ← (do
      let a0 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "post-combiner")))
      fn_163 call [] [a0])
      if truthy t then
        pure Value.nil
      else
        do
          let x ← (do
            let a0 ← (do
              let a0 ← (pure (Value.str "Assert failed: "))
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x0)
                  fn_131 call [] [a0])
                let a1 ← (pure (Value.str " is missing a :post-combiner fn"))
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              let a2 ← (pure (Value.str "\n"))
              let a3 ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.sym "fn?"))
                  let a1 ← (do
                    let a0 ← (pure (Value.kw "post-combiner"))
                    let a1 ← (pure (Value.sym "f"))
                    pure (Value.lst [a0, a1]))
                  pure (Value.lst [a0, a1]))
                fn_131 call [] [a0])
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              let a2r ← Clj.realize call a2
              let a3r ← Clj.realize call a3
              liftRun (Clj.strV [a0r, a1r, a2r, a3r]))
            pure (Clj.exceptionV "java.lang.AssertionError" a0))
          Clj.throwV x
    ))
    pure x0

def fn_158 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_158_m0 call env args
  | _ => .error (.arity "tesser.core/assert-compiled-fold" args.length)

def fn_137_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 138 []))
      let a1 ← (pure Value.nil)
      let a2 ← (do
        let a0 ← (pure x0)
        fn_155 call [] [a0])
      Clj.reduceM call a0 a1 a2)
    fn_158 call [] [a0]

def fn_137 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_137_m0 call env args
  | _ => .error (.arity "tesser.core/compile-fold" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (pure x1)
      fn_137 call [] [a0])
    let x3 ← (do
      liftRun (Clj.nanoTimeV ))
    let x4 ← (do
      let t ← (do
        liftRun (Clj.runtimeV ))
      Clj.availableProcessorsV t)
    let x5 ← (do
      let t ← (pure x0)
      (Clj.iterV call) t)
    let x6 ← (do
      let a0 ← (pure x2)
      fn_135 call [] [a0])
    let x7 ← (do
      let a0 ← (pure x2)
      fn_133 call [] [a0])
    let x8 ← (do
      let a0 ← (do
        let f ← (do
          let t ← (pure x2)
          liftRun (Clj.getV t (.kw "combiner-identity")))
        call f [])
      Clj.atomV a0)
    Clj.tryV
      (
        do
          let x9 ← (do
            let a0 ← (pure (Value.closure 120 [x5, x6, x7, x8]))
            let a1 ← (do
              let a0 ← (pure x4)
              fn_132 call [] [a0])
            let a1r ← Clj.realizeColl call a1
            Clj.mapvV call a0 a1r)
          Clj.tryV
            (
              do
                let _ ← (do
                  let a0 ← (pure (Value.closure 41 []))
                  let a1 ← (pure x9)
                  let a1r ← Clj.realizeColl call a1
                  Clj.mapvV call a0 a1r)
                do
                  let x20 ← (do
                    let a0 ← (pure x8)
                    Clj.derefM call a0)
                  let x21 ← ((do
                    let t ← (do
                    let a0 ← (pure x20)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.isReducedV a0r))
                    if truthy t then
                      do
                        let a0 ← (pure x20)
                        Clj.derefM call a0
                    else
                      pure x20
                  ))
                  let x22 ← (do
                    let f ← (do
                      let t ← (pure x2)
                      liftRun (Clj.getV t (.kw "post-combiner")))
                    let a0 ← (pure x21)
                    call f [a0])
                  let x23 ← (do
                    liftRun (Clj.nanoTimeV ))
                  pure x22
            )
            []
            (some (
              do
                let a0 ← (pure (Value.closure 126 []))
                let a1 ← (pure x9)
                let a1r ← Clj.realizeColl call a1
                Clj.mapvV call a0 a1r
            ))
      )
      []
      (some (
        pure Value.nil
      ))

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_119_m0 call env args
  | _ => .error (.arity "tesser.core/tesser" args.length)

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        pure (Value.vec [a0, a1]))
      let a1 ← (do
        let a0 ← (pure (Value.long 3))
        let a1 ← (pure (Value.long 4))
        pure (Value.vec [a0, a1]))
      pure (Value.vec [a0, a1]))
    let a1 ← (do
      let a0 ← (pure (Value.closure 0 []))
      fn_114 call [] [a0])
    fn_119 call [] [a0, a1]

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_100_m0 call env args
  | _ => .error (.arity "tesser/sum" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.str "hi"))
        pure (Value.vec [a0]))
      let a1 ← (do
        let a0 ← (pure (Value.str "there"))
        pure (Value.vec [a0]))
      pure (Value.vec [a0, a1]))
    let a1 ← (do
      let a0 ← (pure (Value.closure 62 []))
      fn_114 call [] [a0])
    fn_119 call [] [a0, a1]

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_101_m0 call env args
  | _ => .error (.arity "tesser/strs" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c5 := env.getD 1 Value.nil
  let x12 := Value.closure 113 env
  (do
    let t ← (do
    let f ← (pure c0)
    let a0 ← (pure x11)
    call f [a0])
    if truthy t then
      do
        let f ← (pure c5)
        let a0 ← (pure x10)
        let a1 ← (pure x11)
        call f [a0, a1]
    else
      pure x10
  )

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_113_m0 call env args
  | _ => .error (.arity "tesser.core$filter$build$reducer" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let x3 := Value.closure 112 env
  do
    let x4 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "reducer-identity")))
    let x5 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "reducer")))
    let x6 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "post-reducer")))
    let x7 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "combiner-identity")))
    let x8 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "combiner")))
    let x9 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "post-combiner")))
    do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "reducer"))
      let a2 ← (pure (Value.closure 113 [c0, x5]))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      liftRun (Clj.assocV a0r a1r a2r)

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_112_m0 call env args
  | _ => .error (.arity "tesser.core$filter$build" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure (Value.closure 112 [x0]))
    fn_139 call [] [a0, a1]

def fn_111_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure (Value.vec []))
    call (Value.closure 111 []) [a0, a1]

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_111_m0 call env args
  | 1 => fn_111_m1 call env args
  | _ => .error (.arity "tesser.core/filter" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c5 := env.getD 1 Value.nil
  let x12 := Value.closure 118 env
  do
    let f ← (pure c5)
    let a0 ← (pure x10)
    let a1 ← (do
      let f ← (pure c0)
      let a0 ← (pure x11)
      call f [a0])
    call f [a0, a1]

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_118_m0 call env args
  | _ => .error (.arity "tesser.core$map$build$reducer" args.length)

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let x3 := Value.closure 117 env
  do
    let x4 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "reducer-identity")))
    let x5 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "reducer")))
    let x6 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "post-reducer")))
    let x7 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "combiner-identity")))
    let x8 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "combiner")))
    let x9 ← (do
      let t ← (pure x2)
      liftRun (Clj.getV t (.kw "post-combiner")))
    do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "reducer"))
      let a2 ← (pure (Value.closure 118 [c0, x5]))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      liftRun (Clj.assocV a0r a1r a2r)

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_117_m0 call env args
  | _ => .error (.arity "tesser.core$map$build" args.length)

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure (Value.closure 117 [x0]))
    fn_139 call [] [a0, a1]

def fn_116_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure (Value.vec []))
    call (Value.closure 116 []) [a0, a1]

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_116_m0 call env args
  | 1 => fn_116_m1 call env args
  | _ => .error (.arity "tesser.core/map" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        let a2 ← (pure (Value.long 3))
        pure (Value.vec [a0, a1, a2]))
      let a1 ← (do
        let a0 ← (pure (Value.long 4))
        let a1 ← (pure (Value.long 5))
        pure (Value.vec [a0, a1]))
      pure (Value.vec [a0, a1]))
    let a1 ← (do
      let a0 ← (pure (Value.closure 0 []))
      let a1 ← (do
        let a0 ← (pure (Value.closure 106 []))
        let a1 ← (do
          let a0 ← (pure (Value.closure 3 []))
          fn_116 call [] [a0])
        fn_111 call [] [a0, a1])
      fn_114 call [] [a0, a1])
    fn_119 call [] [a0, a1]

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.arity "tesser/mapped" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let x10 := args.getD 1 Value.nil
  let x11 := Value.closure 110 env
  do
    let a0 ← (pure x9)
    let a0r ← Clj.realize call a0
    liftRun (Clj.inc a0r)

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_110_m0 call env args
  | _ => .error (.arity "tesser.core$count$build$reducer" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  let x3 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  let c0 := env.getD 0 Value.nil
  pure c0

def fn_125_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  pure c0

def fn_125_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  pure c0

def fn_125_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  pure c0

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_125_m1 call env args
  | 1 => fn_125_m2 call env args
  | 0 => fn_125_m3 call env args
  | _ => if args.length ≥ 2 then fn_125_m0 call env args
    else .error (.arity "clojure.core$constantly$fn" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure (Value.closure 125 [x0])

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_124_m0 call env args
  | _ => .error (.arity "clojure.core/constantly" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := Value.closure 109 env
  do
    let x3 ← (do
      let t ← (pure x1)
      liftRun (Clj.getV t (.kw "reducer-identity")))
    let x4 ← (do
      let t ← (pure x1)
      liftRun (Clj.getV t (.kw "reducer")))
    let x5 ← (do
      let t ← (pure x1)
      liftRun (Clj.getV t (.kw "post-reducer")))
    let x6 ← (do
      let t ← (pure x1)
      liftRun (Clj.getV t (.kw "combiner-identity")))
    let x7 ← (do
      let t ← (pure x1)
      liftRun (Clj.getV t (.kw "combiner")))
    let x8 ← (do
      let t ← (pure x1)
      liftRun (Clj.getV t (.kw "post-combiner")))
    do
      let _ ← ((do
        let t ← (do
        let a0 ← (pure x1)
        let a1 ← (pure Value.nil)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
        if truthy t then
          pure Value.nil
        else
          do
            let x ← (do
              let a0 ← (do
                let a0 ← (pure (Value.str "Assert failed: "))
                let a1 ← (do
                  let a0 ← (do
                    let a0 ← (pure (Value.sym "nil?"))
                    let a1 ← (pure (Value.sym "downstream"))
                    pure (Value.lst [a0, a1]))
                  fn_131 call [] [a0])
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              pure (Clj.exceptionV "java.lang.AssertionError" a0))
            Clj.throwV x
      ))
      do
        let a0 ← (pure (Value.kw "reducer-identity"))
        let a1 ← (do
          let a0 ← (pure (Value.long 0))
          fn_124 call [] [a0])
        let a2 ← (pure (Value.kw "reducer"))
        let a3 ← (pure (Value.closure 110 []))
        let a4 ← (pure (Value.kw "post-reducer"))
        let a5 ← (pure (Value.closure 127 []))
        let a6 ← (pure (Value.kw "combiner-identity"))
        let a7 ← (do
          let a0 ← (pure (Value.long 0))
          fn_124 call [] [a0])
        let a8 ← (pure (Value.kw "combiner"))
        let a9 ← (pure (Value.closure 0 []))
        let a10 ← (pure (Value.kw "post-combiner"))
        let a11 ← (pure (Value.closure 127 []))
        pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5), (a6, a7), (a8, a9), (a10, a11)])

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_109_m0 call env args
  | _ => .error (.arity "tesser.core$count$build" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure (Value.closure 109 []))
    fn_139 call [] [a0, a1]

def fn_108_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.vec []))
    call (Value.closure 108 []) [a0]

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_108_m0 call env args
  | 0 => fn_108_m1 call env args
  | _ => .error (.arity "tesser.core/count" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        pure (Value.vec [a0, a1]))
      let a1 ← (do
        let a0 ← (pure (Value.long 3))
        pure (Value.vec [a0]))
      let a2 ← (pure (Value.vec []))
      pure (Value.vec [a0, a1, a2]))
    let a1 ← (do
      fn_108 call [] [])
    fn_119 call [] [a0, a1]

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_103_m0 call env args
  | _ => .error (.arity "tesser/counted" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    let a0 ← (pure x2)
    let a1 ← (pure x3)
    call f [a0, a1]

def fn_105_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c1)
    let a0 ← (pure x4)
    call f [a0]

def fn_105_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    call f []

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_105_m0 call env args
  | 1 => fn_105_m1 call env args
  | 0 => fn_105_m2 call env args
  | _ => .error (.arity "clojure.core$completing$fn" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  pure (Value.closure 105 [x0, x1])

def fn_104_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let a0 ← (pure x5)
    let a1 ← (pure (Value.closure 127 []))
    call (Value.closure 104 []) [a0, a1]

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_104_m0 call env args
  | 1 => fn_104_m1 call env args
  | _ => .error (.arity "clojure.core/completing" args.length)

def fn_128_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let x ← (pure x0)
      Clj.instanceOfM call "java.lang.Integer" x)
    (do
      let t ← (pure x1)
      if truthy t then
        pure x1
      else
        do
          let x2 ← (do
            let x ← (pure x0)
            Clj.instanceOfM call "java.lang.Long" x)
          (do
            let t ← (pure x2)
            if truthy t then
              pure x2
            else
              do
                let x3 ← (do
                  let x ← (pure x0)
                  Clj.instanceOfM call "clojure.lang.BigInt" x)
                (do
                  let t ← (pure x3)
                  if truthy t then
                    pure x3
                  else
                    do
                      let x4 ← (do
                        let x ← (pure x0)
                        Clj.instanceOfM call "java.math.BigInteger" x)
                      (do
                        let t ← (pure x4)
                        if truthy t then
                          pure x4
                        else
                          do
                            let x5 ← (do
                              let x ← (pure x0)
                              Clj.instanceOfM call "java.lang.Short" x)
                            (do
                              let t ← (pure x5)
                              if truthy t then
                                pure x5
                              else
                                do
                                  let x ← (pure x0)
                                  Clj.instanceOfM call "java.lang.Byte" x
                            )
                      )
                )
          )
    )

def fn_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_128_m0 call env args
  | _ => .error (.arity "clojure.core/integer?" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_128 call [] [a0])
    if truthy t then
      do
        let a0 ← (do
          let a0 ← (do
            let a0 ← (pure x0)
            let a0r ← Clj.realize call a0
            liftRun (Clj.longCastV a0r))
          let a1 ← (pure (Value.long 1))
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.bitAndV a0r a1r))
        let a0r ← Clj.realize call a0
        liftRun (Clj.isZeroV a0r)
    else
      do
        let x ← (do
          let a0 ← (do
            let a0 ← (pure (Value.str "Argument must be an integer: "))
            let a1 ← (pure x0)
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.strV [a0r, a1r]))
          pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0))
        Clj.throwV x
  )

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_106_m0 call env args
  | _ => .error (.arity "clojure.core/even?" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  do
    let x4 ← (do
      let f ← (pure x0)
      let a0 ← (pure x1)
      call f [a0])
    let x5 ← ((do
      let t ← (do
      let x ← (pure x3)
      Clj.instanceOfM call "clojure.lang.IReduceInit" x)
      if truthy t then
        do
          let t ← (pure x3)
          let a0 ← (pure x4)
          let a1 ← (pure x2)
          Clj.jvirt call t "clojure.lang.IReduceInit" "reduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]
      else
        do
          let a0 ← (pure x3)
          let a1 ← (pure x4)
          let a2 ← (pure x2)
          call (Value.closure 180 []) [a0, a1, a2]
    ))
    do
      let f ← (pure x4)
      let a0 ← (pure x5)
      call f [a0]

def fn_107_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  do
    let a0 ← (pure x6)
    let a1 ← (pure x7)
    let a2 ← (do
      let f ← (pure x7)
      call f [])
    let a3 ← (pure x8)
    call (Value.closure 107 []) [a0, a1, a2, a3]

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_107_m0 call env args
  | 3 => fn_107_m1 call env args
  | _ => .error (.arity "clojure.core/transduce" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure (Value.bool true))
    Clj.futureCancelV t a0

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_126_m0 call env args
  | _ => .error (.arity "clojure.core/future-cancel" args.length)

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure x0

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_127_m0 call env args
  | _ => .error (.arity "clojure.core/identity" args.length)

def fn_149_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.inc a0r)

def fn_149 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_149_m0 call env args
  | _ => .error (.arity "clojure.core/inc'" args.length)

def fn_164_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let _ ← ((do
      let t ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*print-dup*"))
      if truthy t then
        liftRun (Clj.externalV "unmodeled call: clojure.core/print-dup")
      else
        liftRun (Clj.externalV "unmodeled call: clojure.core/print-method")
    ))
    pure Value.nil

def fn_164 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_164_m0 call env args
  | _ => .error (.arity "clojure.core/pr-on" args.length)

def fn_153_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_153_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*out*"))
    fn_164 call [] [a0, a1]

def fn_153_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_153 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_153_m1 call env args
  | 0 => fn_153_m2 call env args
  | _ => if args.length ≥ 1 then fn_153_m0 call env args
    else .error (.arity "clojure.core/pr" args.length)

def fn_167_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let x4 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x2)
      Clj.fieldM t "xform")
    let x1 ← (do
      let t ← (pure x2)
      Clj.fieldM t "coll")
    do
      let a0 ← (pure x0)
      let a1 ← (do
        let a0 ← (pure x3)
        fn_104 call [] [a0])
      let a2 ← (pure x4)
      let a3 ← (pure x1)
      fn_107 call [] [a0, a1, a2, a3]

def fn_167 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_167_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.reduce" args.length)

def fn_168_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x5)
      Clj.fieldM t "xform")
    let x1 ← (do
      let t ← (pure x5)
      Clj.fieldM t "coll")
    do
      let _ ← (pure x0)
      let _ ← (do
        let _ ← (pure x1)
        liftRun (Clj.externalV "unmodeled static call: clojure.lang.RT/iter"))
      liftRun (Clj.externalV "unmodeled static call: clojure.lang.TransformerIterator/create")

def fn_168 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_168_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.iterator" args.length)

def fn_169_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  do
    do
      let t ← (pure x10)
      Clj.fieldM t "a"

def fn_169 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_169_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.a" args.length)

def fn_170_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  do
    do
      let t ← (pure x9)
      Clj.fieldM t "b"

def fn_170 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_170_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.b" args.length)

def fn_171_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  let x8 := args.getD 1 Value.nil
  do
    do
      let _ ← (do
        let t ← (pure x7)
        let v ← (pure x8)
        let _ ← Clj.setF t "a" v
        pure v)
      pure x7

def fn_171 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_171_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.set_a_BANG_" args.length)

def fn_172_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  do
    do
      let _ ← (do
        let t ← (pure x5)
        let v ← (pure x6)
        let _ ← Clj.setF t "b" v
        pure v)
      pure x5

def fn_172 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_172_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.set_b_BANG_" args.length)

def fn_173_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let x4 := args.getD 2 Value.nil
  do
    do
      let _ ← (do
        let t ← (pure x2)
        let v ← (pure x3)
        let _ ← Clj.setF t "a" v
        pure v)
      let _ ← (do
        let t ← (pure x2)
        let v ← (pure x4)
        let _ ← Clj.setF t "b" v
        pure v)
      pure x2

def fn_173 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_173_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.set_both_BANG_" args.length)

def fn_174_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.util.Date" "getTime()" []

def fn_174 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_174_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_175_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.time.Instant" "toEpochMilli()" []

def fn_175 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_175_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_176_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_176 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_176_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_178_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let c4 := env.getD 0 Value.nil
  do
    let f ← (pure c4)
    let a0 ← (pure x6)
    let a1 ← (do
      let t ← (pure x7)
      Clj.jvirt call t "java.util.Map$Entry" "getKey()" [])
    let a2 ← (do
      let t ← (pure x7)
      Clj.jvirt call t "java.util.Map$Entry" "getValue()" [])
    call f [a0, a1, a2]

def fn_178 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_178_m0 call env args
  | _ => .error (.arity "clojure.core$fn$fn" args.length)

def fn_177_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 178 [x4]))
    let a1 ← (pure x5)
    let a2 ← (pure x3)
    Clj.reduceM call a0 a1 a2

def fn_177 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_177_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_179_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  let x10 := args.getD 2 Value.nil
  do
    let t ← (pure x8)
    let a0 ← (pure x9)
    let a1 ← (pure x10)
    Clj.jvirt call t "clojure.lang.IKVReduce" "kvreduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_179 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_179_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

/-- `clojure.core.protocols/coll-reduce`: protocol `clojure.core.protocols/CollReduce`'s method, dispatched on its first argument. -/
def fn_180 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core.protocols/CollReduce" "clojure.core.protocols.CollReduce" "coll_reduce" [] args

/-- `clojure.core.protocols/kv-reduce`: protocol `clojure.core.protocols/IKVReduce`'s method, dispatched on its first argument. -/
def fn_181 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core.protocols/IKVReduce" "clojure.core.protocols.IKVReduce" "kv_reduce" [("nil", Value.closure 176 []), ("java.lang.Object", Value.closure 177 []), ("clojure.lang.IKVReduce", Value.closure 179 [])] args

/-- `clojure.core/inst-ms*`: protocol `clojure.core/Inst`'s method, dispatched on its first argument. -/
def fn_182 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core/Inst" "clojure.core.Inst" "inst_ms_STAR_" [("java.util.Date", Value.closure 174 []), ("java.time.Instant", Value.closure 175 [])] args

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 148 => some (fn_148 call env args)
  | 152 => some (fn_152 call env args)
  | 154 => some (fn_154 call env args)
  | 131 => some (fn_131 call env args)
  | 141 => some (fn_141 call env args)
  | 140 => some (fn_140 call env args)
  | 115 => some (fn_115 call env args)
  | 159 => some (fn_159 call env args)
  | 160 => some (fn_160 call env args)
  | 161 => some (fn_161 call env args)
  | 162 => some (fn_162 call env args)
  | 144 => some (fn_144 call env args)
  | 143 => some (fn_143 call env args)
  | 145 => some (fn_145 call env args)
  | 146 => some (fn_146 call env args)
  | 147 => some (fn_147 call env args)
  | 142 => some (fn_142 call env args)
  | 157 => some (fn_157 call env args)
  | 139 => some (fn_139 call env args)
  | 114 => some (fn_114 call env args)
  | 122 => some (fn_122 call env args)
  | 123 => some (fn_123 call env args)
  | 129 => some (fn_129 call env args)
  | 130 => some (fn_130 call env args)
  | 121 => some (fn_121 call env args)
  | 120 => some (fn_120 call env args)
  | 150 => some (fn_150 call env args)
  | 151 => some (fn_151 call env args)
  | 132 => some (fn_132 call env args)
  | 134 => some (fn_134 call env args)
  | 156 => some (fn_156 call env args)
  | 133 => some (fn_133 call env args)
  | 136 => some (fn_136 call env args)
  | 135 => some (fn_135 call env args)
  | 138 => some (fn_138 call env args)
  | 166 => some (fn_166 call env args)
  | 165 => some (fn_165 call env args)
  | 155 => some (fn_155 call env args)
  | 163 => some (fn_163 call env args)
  | 158 => some (fn_158 call env args)
  | 137 => some (fn_137 call env args)
  | 119 => some (fn_119 call env args)
  | 100 => some (fn_100 call env args)
  | 101 => some (fn_101 call env args)
  | 113 => some (fn_113 call env args)
  | 112 => some (fn_112 call env args)
  | 111 => some (fn_111 call env args)
  | 118 => some (fn_118 call env args)
  | 117 => some (fn_117 call env args)
  | 116 => some (fn_116 call env args)
  | 102 => some (fn_102 call env args)
  | 110 => some (fn_110 call env args)
  | 125 => some (fn_125 call env args)
  | 124 => some (fn_124 call env args)
  | 109 => some (fn_109 call env args)
  | 108 => some (fn_108 call env args)
  | 103 => some (fn_103 call env args)
  | 105 => some (fn_105 call env args)
  | 104 => some (fn_104 call env args)
  | 128 => some (fn_128 call env args)
  | 106 => some (fn_106 call env args)
  | 107 => some (fn_107 call env args)
  | 126 => some (fn_126 call env args)
  | 127 => some (fn_127 call env args)
  | 149 => some (fn_149 call env args)
  | 164 => some (fn_164 call env args)
  | 153 => some (fn_153 call env args)
  | 167 => some (fn_167 call env args)
  | 168 => some (fn_168 call env args)
  | 169 => some (fn_169 call env args)
  | 170 => some (fn_170 call env args)
  | 171 => some (fn_171 call env args)
  | 172 => some (fn_172 call env args)
  | 173 => some (fn_173 call env args)
  | 174 => some (fn_174 call env args)
  | 175 => some (fn_175 call env args)
  | 176 => some (fn_176 call env args)
  | 178 => some (fn_178 call env args)
  | 177 => some (fn_177 call env args)
  | 179 => some (fn_179 call env args)
  | 180 => some (fn_180 call env args)
  | 181 => some (fn_181 call env args)
  | 182 => some (fn_182 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | "clojure.core.Eduction", "iterator", 0 => some 168
  | "clojure.core.Eduction", "reduce", 2 => some 167
  | "tesser.utils.UnsafePair", "a", 0 => some 169
  | "tesser.utils.UnsafePair", "b", 0 => some 170
  | "tesser.utils.UnsafePair", "set_a_BANG_", 1 => some 171
  | "tesser.utils.UnsafePair", "set_b_BANG_", 1 => some 172
  | "tesser.utils.UnsafePair", "set_both_BANG_", 2 => some 173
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

def defNames : List (String × Nat) := [("clojure.core.protocols/coll-reduce", 180), ("clojure.core.protocols/kv-reduce", 181), ("clojure.core/chunk-cons", 159), ("clojure.core/chunk-first", 160), ("clojure.core/chunk-next", 166), ("clojure.core/chunk-rest", 161), ("clojure.core/chunked-seq?", 162), ("clojure.core/completing", 104), ("clojure.core/concat", 142), ("clojure.core/constantly", 124), ("clojure.core/even?", 106), ("clojure.core/fn?", 163), ("clojure.core/future-cancel", 126), ("clojure.core/hash-map", 148), ("clojure.core/identity", 127), ("clojure.core/inc'", 149), ("clojure.core/inst-ms*", 182), ("clojure.core/int?", 150), ("clojure.core/integer?", 128), ("clojure.core/iterate", 151), ("clojure.core/not", 129), ("clojure.core/not=", 130), ("clojure.core/pop-thread-bindings", 152), ("clojure.core/pr", 153), ("clojure.core/pr-on", 164), ("clojure.core/pr-str", 131), ("clojure.core/push-thread-bindings", 154), ("clojure.core/range", 132), ("clojure.core/reduce0", 165), ("clojure.core/reverse", 155), ("clojure.core/to-array", 156), ("clojure.core/transduce", 107), ("clojure.core/vector?", 157), ("tesser.core/assert-compiled-fold", 158), ("tesser.core/chunk-combiner", 133), ("tesser.core/chunk-reducer", 135), ("tesser.core/compile-fold", 137), ("tesser.core/count", 108), ("tesser.core/filter", 111), ("tesser.core/fold", 114), ("tesser.core/map", 116), ("tesser.core/tesser", 119), ("tesser.utils/append", 139), ("tesser.utils/maybe-unary", 140), ("tesser/counted", 103), ("tesser/mapped", 102), ("tesser/strs", 101), ("tesser/sum", 100)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenTesser
