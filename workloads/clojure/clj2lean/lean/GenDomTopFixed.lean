import Clj

set_option linter.unusedVariables false

namespace GenDomTopFixed

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | "clojure.core.Eduction" => some ["clojure.lang.IType", "java.lang.Iterable", "clojure.lang.IReduceInit", "clojure.lang.Sequential", "java.lang.Object"]
  | "dom_top.core.ExPromise" => some ["clojure.lang.IType", "dom_top.core.IThrowingDeref", "clojure.lang.IPending", "clojure.lang.IBlockingDeref", "clojure.lang.IFn", "java.util.concurrent.Callable", "java.lang.Runnable", "clojure.lang.IDeref", "java.util.function.Supplier", "java.util.function.BooleanSupplier", "java.util.function.IntSupplier", "java.util.function.LongSupplier", "java.util.function.DoubleSupplier", "java.lang.Object"]
  | "dom_top.core.Return" => some ["clojure.lang.IType", "java.lang.Object"]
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

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedFirst()" []

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_127_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-first" args.length)

def fn_128_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedMore()" []

def fn_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_128_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-rest" args.length)

def fn_129_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IChunkedSeq" x

def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_129_m0 call env args
  | _ => .error (.arity "clojure.core/chunked-seq?" args.length)

def fn_137_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c2 := env.getD 1 Value.nil
  let c3 := env.getD 2 Value.nil
  let c7 := env.getD 3 Value.nil
  let c8 := env.getD 4 Value.nil
  Clj.tryV
    (
      do
        let a0 ← (pure c8)
        let a1 ← (do
          let f ← (pure c0)
          let a0 ← (pure c7)
          call f [a0])
        Clj.deliverV a0 a1
    )
    [
      ("java.lang.Throwable", fun x10 => (
        do
          let _ ← (do
            let a0 ← (pure c2)
            let a1 ← (pure (Value.closure 15 []))
            let a2 ← (pure x10)
            Clj.swapV call a0 a1 [a2] 1000)
          do
            let t ← (pure c3)
            Clj.groupInterruptV t
      ))
    ]
    none

def fn_137 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_137_m0 call env args
  | _ => .error (.arity "dom_top.core$real_pmap_helper$build_thread$fn" args.length)

def fn_136_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c2 := env.getD 1 Value.nil
  let c3 := env.getD 2 Value.nil
  let x9 := Value.closure 136 env
  do
    let a0 ← (pure c3)
    let a1 ← (do
      let a0 ← (pure (Value.closure 137 [c0, c2, c3, x7, x8]))
      let a0r ← Clj.realize call a0
      liftRun (Clj.boundFnV a0r))
    let a2 ← (do
      let a0 ← (pure (Value.str "real-pmap "))
      let a1 ← (pure x6)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.strV [a0r, a1r]))
    Clj.newObj "java.lang.Thread" [("group", a0), ("target", a1), ("name", a2)]

def fn_136 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_136_m0 call env args
  | _ => .error (.arity "dom_top.core$real_pmap_helper$build_thread" args.length)

def fn_138_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c3 := env.getD 0 Value.nil
  let c24 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let t ← (pure c24)
        Clj.threadJoinV t
    )
    [
      ("java.lang.InterruptedException", fun x25 => (
        (do
          let t ← (do
          let t ← (pure c24)
          Clj.threadAliveV t)
          if truthy t then
            do
              let _ ← (do
                let t ← (pure c3)
                Clj.groupInterruptV t)
              do
                let x ← (pure x25)
                Clj.throwV x
          else
            pure Value.nil
        )
      ))
    ]
    none

def fn_138 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_138_m0 call env args
  | _ => .error (.arity "dom_top.core$real_pmap_helper$fn" args.length)

def fn_139_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c3 := env.getD 0 Value.nil
  let c29 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let t ← (pure c29)
        Clj.threadJoinV t
    )
    [
      ("java.lang.InterruptedException", fun x30 => (
        (do
          let t ← (do
          let t ← (pure c29)
          Clj.threadAliveV t)
          if truthy t then
            do
              let _ ← (do
                let t ← (pure c3)
                Clj.groupInterruptV t)
              do
                let x ← (pure x30)
                Clj.throwV x
          else
            pure Value.nil
        )
      ))
    ]
    none

def fn_139 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_139_m0 call env args
  | _ => .error (.arity "dom_top.core$real_pmap_helper$fn" args.length)

def fn_145_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    (Clj.realizedM call) t

def fn_145 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_145_m0 call env args
  | _ => .error (.arity "clojure.core/realized?" args.length)

def fn_140_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x31 := args.getD 0 Value.nil
  let c2 := env.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x31)
    fn_145 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x31)
        Clj.derefM call a0
    else
      (do
        let t ← (do
        let a0 ← (do
          let a0 ← (pure c2)
          Clj.derefM call a0)
        Clj.seqM call a0)
        if truthy t then
          pure (Value.kw "dom-top.core/crashed")
        else
          do
            let x ← (do
              let a0 ← (pure (Value.str "A real-pmap worker thread crashed *during* exception handling and was unable to record what that exception was."))
              pure (Clj.exceptionV "java.lang.IllegalStateException" a0))
            Clj.throwV x
      )
  )

def fn_140 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_140_m0 call env args
  | _ => .error (.arity "dom_top.core$real_pmap_helper$fn" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (pure x5)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.conjV a0r a1r)

def fn_119_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let a0 ← (pure x6)
    let a0r ← Clj.realize call a0
    liftRun (Clj.persistentV a0r)

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_119_m0 call env args
  | 1 => fn_119_m1 call env args
  | _ => .error (.arity "clojure.core$into$rf" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          call (Value.closure 188 []) [a0, a1, a2]
    ))
    do
      let f ← (pure x4)
      let a0 ← (pure x5)
      call f [a0]

def fn_124_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
    call (Value.closure 124 []) [a0, a1, a2, a3]

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_124_m0 call env args
  | 3 => fn_124_m1 call env args
  | _ => .error (.arity "clojure.core/transduce" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IEditableCollection" x)
    if truthy t then
      do
        let x3 ← (pure (Value.closure 119 []))
        do
          let a0 ← (pure x1)
          let a1 ← (pure x3)
          let a2 ← (do
            let a0 ← (pure x0)
            let a0r ← Clj.realize call a0
            liftRun (Clj.transientV a0r))
          let a3 ← (pure x2)
          fn_124 call [] [a0, a1, a2, a3]
    else
      do
        let a0 ← (pure x1)
        let a1 ← (pure (Value.closure 15 []))
        let a2 ← (pure x0)
        let a3 ← (pure x2)
        fn_124 call [] [a0, a1, a2, a3]
  )

def fn_118_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  let x8 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x9 ← (do
      let x ← (pure x8)
      Clj.instanceOfM call "clojure.lang.IKVReduce" x)
    (do
      let t ← (pure x9)
      if truthy t then
        do
          let x10 ← (do
            let x ← (pure x8)
            Clj.instanceOfM call "clojure.lang.IPersistentMap" x)
          (do
            let t ← (pure x10)
            if truthy t then
              do
                let x ← (pure x7)
                Clj.instanceOfM call "clojure.lang.IPersistentMap" x
            else
              pure x10
          )
      else
        pure x9
    ))
    if truthy t then
      (do
        let t ← (do
        let x ← (pure x7)
        Clj.instanceOfM call "clojure.lang.IEditableCollection" x)
        if truthy t then
          do
            let a0 ← (do
              let t ← (pure x8)
              let a0 ← (pure (Value.closure 39 []))
              let a1 ← (do
                let a0 ← (pure x7)
                let a0r ← Clj.realize call a0
                liftRun (Clj.transientV a0r))
              Clj.jvirt call t "clojure.lang.IKVReduce" "kvreduce(clojure.lang.IFn,java.lang.Object)" [a0, a1])
            let a0r ← Clj.realize call a0
            liftRun (Clj.persistentV a0r)
        else
          do
            let t ← (pure x8)
            let a0 ← (pure (Value.closure 29 []))
            let a1 ← (pure x7)
            Clj.jvirt call t "clojure.lang.IKVReduce" "kvreduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]
      )
    else
      (do
        let t ← (do
        let x ← (pure x7)
        Clj.instanceOfM call "clojure.lang.IEditableCollection" x)
        if truthy t then
          do
            let a0 ← (do
              let a0 ← (pure (Value.closure 15 []))
              let a1 ← (do
                let a0 ← (pure x7)
                let a0r ← Clj.realize call a0
                liftRun (Clj.transientV a0r))
              let a2 ← (pure x8)
              Clj.reduceM call a0 a1 a2)
            let a0r ← Clj.realize call a0
            liftRun (Clj.persistentV a0r)
        else
          do
            let a0 ← (pure (Value.closure 15 []))
            let a1 ← (pure x7)
            let a2 ← (pure x8)
            Clj.reduceM call a0 a1 a2
      )
  )

def fn_118_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  pure x11

def fn_118_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.vec [])

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_118_m0 call env args
  | 2 => fn_118_m1 call env args
  | 1 => fn_118_m2 call env args
  | 0 => fn_118_m3 call env args
  | _ => .error (.arity "clojure.core/into" args.length)

def fn_142_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let x15 := args.getD 1 Value.nil
  let c12 := env.getD 0 Value.nil
  do
    let a0 ← (pure x14)
    let a1 ← (do
      let f ← (pure c12)
      let a0 ← (pure x15)
      call f [a0])
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.conjV a0r a1r)

def fn_142 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_142_m0 call env args
  | _ => .error (.arity "clojure.core$mapv$fn" args.length)

def fn_159_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  do
    let x8 ← (do
      let a0 ← (pure (Value.closure 20 []))
      let a1 ← (pure c6)
      call (Value.closure 157 []) [a0, a1])
    (do
      let t ← (do
      let a0 ← (pure (Value.closure 131 []))
      let a1 ← (pure x8)
      let a1r ← Clj.realizeColl call a1
      Clj.everyV call a0 a1r)
      if truthy t then
        do
          let a0 ← (do
            let a0 ← (pure (Value.closure 11 []))
            let a1 ← (pure x8)
            call (Value.closure 157 []) [a0, a1])
          let a1 ← (do
            let f ← (pure c7)
            let a0 ← (do
              let a0 ← (pure (Value.closure 12 []))
              let a1 ← (pure x8)
              call (Value.closure 157 []) [a0, a1])
            call f [a0])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_159 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_159_m0 call env args
  | _ => .error (.arity "clojure.core$map$step$fn" args.length)

def fn_158_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := Value.closure 158 env
  do
    let a0 ← (pure (Value.closure 159 [x6, x7]))
    Clj.lazySeq a0

def fn_158 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_158_m0 call env args
  | _ => .error (.arity "clojure.core$map$step" args.length)

def fn_160_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x9)
    let a1r ← Clj.realizeColl call a1
    Clj.applyV call a0 [] a1r

def fn_160 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_160_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_161_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c10 := env.getD 0 Value.nil
  let c11 := env.getD 1 Value.nil
  let c12 := env.getD 2 Value.nil
  let c13 := env.getD 3 Value.nil
  do
    let x14 ← (do
      let a0 ← (pure c11)
      Clj.seqM call a0)
    let x15 ← (do
      let a0 ← (pure c12)
      Clj.seqM call a0)
    let x16 ← (do
      let a0 ← (pure c13)
      Clj.seqM call a0)
    (do
      let t ← (do
      let x17 ← (pure x14)
      (do
        let t ← (pure x17)
        if truthy t then
          do
            let x18 ← (pure x15)
            (do
              let t ← (pure x18)
              if truthy t then
                pure x16
              else
                pure x18
            )
        else
          pure x17
      ))
      if truthy t then
        do
          let a0 ← (do
            let f ← (pure c10)
            let a0 ← (do
              let a0 ← (pure x14)
              Clj.firstM call a0)
            let a1 ← (do
              let a0 ← (pure x15)
              Clj.firstM call a0)
            let a2 ← (do
              let a0 ← (pure x16)
              Clj.firstM call a0)
            call f [a0, a1, a2])
          let a1 ← (do
            let a0 ← (pure c10)
            let a1 ← (do
              let a0 ← (pure x14)
              Clj.moreM call a0)
            let a2 ← (do
              let a0 ← (pure x15)
              Clj.moreM call a0)
            let a3 ← (do
              let a0 ← (pure x16)
              Clj.moreM call a0)
            call (Value.closure 157 []) [a0, a1, a2, a3])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_161 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_161_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_162_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c19 := env.getD 0 Value.nil
  let c20 := env.getD 1 Value.nil
  let c21 := env.getD 2 Value.nil
  do
    let x22 ← (do
      let a0 ← (pure c20)
      Clj.seqM call a0)
    let x23 ← (do
      let a0 ← (pure c21)
      Clj.seqM call a0)
    (do
      let t ← (do
      let x24 ← (pure x22)
      (do
        let t ← (pure x24)
        if truthy t then
          pure x23
        else
          pure x24
      ))
      if truthy t then
        do
          let a0 ← (do
            let f ← (pure c19)
            let a0 ← (do
              let a0 ← (pure x22)
              Clj.firstM call a0)
            let a1 ← (do
              let a0 ← (pure x23)
              Clj.firstM call a0)
            call f [a0, a1])
          let a1 ← (do
            let a0 ← (pure c19)
            let a1 ← (do
              let a0 ← (pure x22)
              Clj.moreM call a0)
            let a2 ← (do
              let a0 ← (pure x23)
              Clj.moreM call a0)
            call (Value.closure 157 []) [a0, a1, a2])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_162 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_162_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_126_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-cons" args.length)

def fn_168_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.ChunkBuffer" "chunk()" []

def fn_168 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_168_m0 call env args
  | _ => .error (.arity "clojure.core/chunk" args.length)

def fn_169_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "clojure.lang.ChunkBuffer" "add(java.lang.Object)" [a0]

def fn_169 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_169_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-append" args.length)

def fn_170_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.ChunkBuffer")

def fn_170 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_170_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-buffer" args.length)

def fn_163_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c25 := env.getD 0 Value.nil
  let c26 := env.getD 1 Value.nil
  do
    let x27 ← (do
      let a0 ← (pure c26)
      Clj.seqM call a0)
    (do
      let t ← (pure x27)
      if truthy t then
        do
          let x28 ← (pure x27)
          (do
            let t ← (do
            let a0 ← (pure x28)
            fn_129 call [] [a0])
            if truthy t then
              do
                let x29 ← (do
                  let a0 ← (pure x28)
                  fn_127 call [] [a0])
                let x30 ← (do
                  let a0 ← (do
                    let a0 ← (pure x29)
                    Clj.countM call a0)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.intCastV a0r))
                let x31 ← (do
                  let a0 ← (pure x30)
                  fn_170 call [] [a0])
                do
                  let _ ← (do
                    let x32 ← (do
                      let a0 ← (pure x30)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.longCastV a0r))
                    do
                      let x33 ← (pure (Value.long 0))
                      let rec loop_163_0 (fuel : Nat) (x33 : Value) : M Value :=
                        match fuel with
                        | 0 => .error .fuel
                        | nfuel + 1 =>
                            (do
                              let t ← (do
                              let a0 ← (pure x33)
                              let a1 ← (pure x32)
                              let a0r ← Clj.realize call a0
                              let a1r ← Clj.realize call a1
                              liftRun (Clj.lt a0r a1r))
                              if truthy t then
                                do
                                  let _ ← (do
                                    let a0 ← (pure x31)
                                    let a1 ← (do
                                      let f ← (pure c25)
                                      let a0 ← (do
                                        let t ← (pure x29)
                                        let a0 ← (pure x33)
                                        Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                                      call f [a0])
                                    fn_169 call [] [a0, a1])
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x33)
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.uncheckedIncV a0r))
                                    loop_163_0 nfuel a0
                              else
                                pure Value.nil
                            )
                      loop_163_0 1000000 x33)
                  do
                    let a0 ← (do
                      let a0 ← (pure x31)
                      fn_168 call [] [a0])
                    let a1 ← (do
                      let a0 ← (pure c25)
                      let a1 ← (do
                        let a0 ← (pure x28)
                        fn_128 call [] [a0])
                      call (Value.closure 157 []) [a0, a1])
                    fn_126 call [] [a0, a1]
            else
              do
                let a0 ← (do
                  let f ← (pure c25)
                  let a0 ← (do
                    let a0 ← (pure x28)
                    Clj.firstM call a0)
                  call f [a0])
                let a1 ← (do
                  let a0 ← (pure c25)
                  let a1 ← (do
                    let a0 ← (pure x28)
                    Clj.moreM call a0)
                  call (Value.closure 157 []) [a0, a1])
                Clj.consM a0 a1
          )
      else
        pure Value.nil
    )

def fn_163 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_163_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_165_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x36 := args.getD 0 Value.nil
  let x37 := args.getD 1 Value.nil
  let x38 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    let a0 ← (pure x36)
    let a1 ← (do
      let a0 ← (pure c34)
      let a1 ← (pure x37)
      let a2 ← (pure x38)
      let a2r ← Clj.realizeColl call a2
      Clj.applyV call a0 [a1] a2r)
    call f [a0, a1]

def fn_165_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x39 := args.getD 0 Value.nil
  let x40 := args.getD 1 Value.nil
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    let a0 ← (pure x39)
    let a1 ← (do
      let f ← (pure c34)
      let a0 ← (pure x40)
      call f [a0])
    call f [a0, a1]

def fn_165_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x41 := args.getD 0 Value.nil
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    let a0 ← (pure x41)
    call f [a0]

def fn_165_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    call f []

def fn_165 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_165_m1 call env args
  | 1 => fn_165_m2 call env args
  | 0 => fn_165_m3 call env args
  | _ => if args.length ≥ 2 then fn_165_m0 call env args
    else .error (.arity "clojure.core$map$fn$fn" args.length)

def fn_164_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x35 := args.getD 0 Value.nil
  let c34 := env.getD 0 Value.nil
  pure (Value.closure 165 [c34, x35])

def fn_164 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_164_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_157_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  do
    let x5 ← (pure (Value.closure 158 []))
    do
      let a0 ← (pure (Value.closure 160 [x0]))
      let a1 ← (do
        let f ← (pure x5)
        let a0 ← (do
          let a0 ← (pure x4)
          let a1 ← (pure x3)
          let a2 ← (pure x2)
          let a3 ← (pure x1)
          liftRun ([a1, a2, a3].foldlM Clj.conjV a0))
        call f [a0])
      call (Value.closure 157 []) [a0, a1]

def fn_157_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let x12 := args.getD 2 Value.nil
  let x13 := args.getD 3 Value.nil
  do
    let a0 ← (pure (Value.closure 161 [x10, x11, x12, x13]))
    Clj.lazySeq a0

def fn_157_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x19 := args.getD 0 Value.nil
  let x20 := args.getD 1 Value.nil
  let x21 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 162 [x19, x20, x21]))
    Clj.lazySeq a0

def fn_157_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x25 := args.getD 0 Value.nil
  let x26 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 163 [x25, x26]))
    Clj.lazySeq a0

def fn_157_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x34 := args.getD 0 Value.nil
  pure (Value.closure 164 [x34])

def fn_157 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_157_m1 call env args
  | 3 => fn_157_m2 call env args
  | 2 => fn_157_m3 call env args
  | 1 => fn_157_m4 call env args
  | _ => if args.length ≥ 4 then fn_157_m0 call env args
    else .error (.arity "clojure.core/map" args.length)

def fn_141_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  do
    let a0 ← (pure (Value.vec []))
    let a1 ← (do
      let a0 ← (pure (Value.closure 157 []))
      let a1 ← (pure x0)
      let a2 ← (pure x1)
      let a3 ← (pure x2)
      let a4 ← (pure x3)
      let a5 ← (pure x4)
      let a5r ← Clj.realizeColl call a5
      Clj.applyV call a0 [a1, a2, a3, a4] a5r)
    fn_118 call [] [a0, a1]

def fn_141_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let x7 := args.getD 2 Value.nil
  let x8 := args.getD 3 Value.nil
  do
    let a0 ← (pure (Value.vec []))
    let a1 ← (do
      let a0 ← (pure x5)
      let a1 ← (pure x6)
      let a2 ← (pure x7)
      let a3 ← (pure x8)
      fn_157 call [] [a0, a1, a2, a3])
    fn_118 call [] [a0, a1]

def fn_141_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let x10 := args.getD 1 Value.nil
  let x11 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.vec []))
    let a1 ← (do
      let a0 ← (pure x9)
      let a1 ← (pure x10)
      let a2 ← (pure x11)
      fn_157 call [] [a0, a1, a2])
    fn_118 call [] [a0, a1]

def fn_141_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let x13 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 142 [x12]))
      let a1 ← (do
        let a0 ← (pure (Value.vec []))
        let a0r ← Clj.realize call a0
        liftRun (Clj.transientV a0r))
      let a2 ← (pure x13)
      Clj.reduceM call a0 a1 a2)
    let a0r ← Clj.realize call a0
    liftRun (Clj.persistentV a0r)

def fn_141 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_141_m1 call env args
  | 3 => fn_141_m2 call env args
  | 2 => fn_141_m3 call env args
  | _ => if args.length ≥ 4 then fn_141_m0 call env args
    else .error (.arity "clojure.core/mapv" args.length)

def fn_155_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_155 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_155_m0 call env args
  | _ => .error (.arity "clojure.core/int?" args.length)

def fn_156_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    Clj.iterateSeq a0 a1

def fn_156 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_156_m0 call env args
  | _ => .error (.arity "clojure.core/iterate" args.length)

def fn_144_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x3 ← (do
      let a0 ← (pure x0)
      fn_155 call [] [a0])
    (do
      let t ← (pure x3)
      if truthy t then
        do
          let x4 ← (do
            let a0 ← (pure x1)
            fn_155 call [] [a0])
          (do
            let t ← (pure x4)
            if truthy t then
              do
                let a0 ← (pure x2)
                fn_155 call [] [a0]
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

def fn_144_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x7 ← (do
      let a0 ← (pure x5)
      fn_155 call [] [a0])
    (do
      let t ← (pure x7)
      if truthy t then
        do
          let a0 ← (pure x6)
          fn_155 call [] [a0]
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

def fn_144_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x8)
    fn_155 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
    else
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
  )

def fn_144_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 154 []))
    let a1 ← (pure (Value.long 0))
    fn_156 call [] [a0, a1]

def fn_144 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_144_m0 call env args
  | 2 => fn_144_m1 call env args
  | 1 => fn_144_m2 call env args
  | 0 => fn_144_m3 call env args
  | _ => .error (.arity "clojure.core/range" args.length)

def fn_147_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c2 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let f ← (pure c2)
      call f [])
    let a1 ← (do
      let a0 ← (pure c2)
      call (Value.closure 146 []) [a0])
    Clj.consM a0 a1

def fn_147 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_147_m0 call env args
  | _ => .error (.arity "clojure.core$repeatedly$fn" args.length)

def fn_149_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (pure c0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isPosV a0r))
    if truthy t then
      do
        let x2 ← (do
          let a0 ← (pure c1)
          Clj.seqM call a0)
        (do
          let t ← (pure x2)
          if truthy t then
            do
              let x3 ← (pure x2)
              do
                let a0 ← (do
                  let a0 ← (pure x3)
                  Clj.firstM call a0)
                let a1 ← (do
                  let a0 ← (do
                    let a0 ← (pure c0)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.dec a0r))
                  let a1 ← (do
                    let a0 ← (pure x3)
                    Clj.moreM call a0)
                  call (Value.closure 148 []) [a0, a1])
                Clj.consM a0 a1
          else
            pure Value.nil
        )
    else
      pure Value.nil
  )

def fn_149 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_149_m0 call env args
  | _ => .error (.arity "clojure.core$take$fn" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (pure x0)
    if truthy t then
      pure (Value.bool false)
    else
      pure (Value.bool true)
  )

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_120_m0 call env args
  | _ => .error (.arity "clojure.core/not" args.length)

def fn_171_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.Reduced")

def fn_171 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_171_m0 call env args
  | _ => .error (.arity "clojure.core/reduced" args.length)

def fn_153_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isReducedV a0r))
    if truthy t then
      pure x0
    else
      do
        let a0 ← (pure x0)
        fn_171 call [] [a0]
  )

def fn_153 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_153_m0 call env args
  | _ => .error (.arity "clojure.core/ensure-reduced" args.length)

def fn_151_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  let x8 := args.getD 1 Value.nil
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  do
    let x9 ← (do
      let a0 ← (pure c6)
      Clj.derefM call a0)
    let x10 ← (do
      let t ← (pure c6)
      let a0 ← (do
        let a0 ← (do
          let t ← (pure c6)
          (fun r => Clj.getF r "val") t)
        let a0r ← Clj.realize call a0
        liftRun (Clj.dec a0r))
      Clj.volatileReset t a0)
    let x11 ← ((do
      let t ← (do
      let a0 ← (pure x9)
      let a0r ← Clj.realize call a0
      liftRun (Clj.isPosV a0r))
      if truthy t then
        do
          let f ← (pure c5)
          let a0 ← (pure x7)
          let a1 ← (pure x8)
          call f [a0, a1]
      else
        pure x7
    ))
    (do
      let t ← (do
      let a0 ← (do
        let a0 ← (pure x10)
        let a0r ← Clj.realize call a0
        liftRun (Clj.isPosV a0r))
      fn_120 call [] [a0])
      if truthy t then
        do
          let a0 ← (pure x11)
          fn_153 call [] [a0]
      else
        pure x11
    )

def fn_151_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  do
    let f ← (pure c5)
    let a0 ← (pure x12)
    call f [a0]

def fn_151_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  do
    let f ← (pure c5)
    call f []

def fn_151 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_151_m0 call env args
  | 1 => fn_151_m1 call env args
  | 0 => fn_151_m2 call env args
  | _ => .error (.arity "clojure.core$take$fn$fn" args.length)

def fn_167_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    Clj.newObj "clojure.lang.Volatile" [("val", a0)]

def fn_167 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_167_m0 call env args
  | _ => .error (.arity "clojure.core/volatile!" args.length)

def fn_150_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let c4 := env.getD 0 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c4)
      fn_167 call [] [a0])
    pure (Value.closure 151 [x5, x6])

def fn_150 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_150_m0 call env args
  | _ => .error (.arity "clojure.core$take$fn" args.length)

def fn_148_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 149 [x0, x1]))
    Clj.lazySeq a0

def fn_148_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  pure (Value.closure 150 [x4])

def fn_148 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_148_m0 call env args
  | 1 => fn_148_m1 call env args
  | _ => .error (.arity "clojure.core/take" args.length)

def fn_146_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (do
      let a0 ← (pure x1)
      call (Value.closure 146 []) [a0])
    fn_148 call [] [a0, a1]

def fn_146_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 147 [x2]))
    Clj.lazySeq a0

def fn_146 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_146_m0 call env args
  | 1 => fn_146_m1 call env args
  | _ => .error (.arity "clojure.core/repeatedly" args.length)

def fn_166_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := Value.closure 166 env
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IPersistentVector" x

def fn_166 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_166_m0 call env args
  | _ => .error (.arity "clojure.core/vector?" args.length)

def fn_152_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_166 call [] [a0])
    if truthy t then
      (do
        let t ← (do
        let x ← (pure x0)
        Clj.instanceOfM call "clojure.lang.IObj" x)
        if truthy t then
          do
            let a0 ← (pure x0)
            let a1 ← (pure Value.nil)
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.withMetaV a0r a1r)
        else
          do
            let a0 ← (pure x0)
            Clj.vecM call a0
      )
    else
      do
        let a0 ← (pure x0)
        Clj.vecM call a0
  )

def fn_152 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_152_m0 call env args
  | _ => .error (.arity "clojure.core/vec" args.length)

def fn_135_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (pure (Value.vec []))
      Clj.atomV a0)
    let x3 ← (do
      let a0 ← (pure (Value.str "real-pmap"))
      Clj.newObj "java.lang.ThreadGroup" [("name", a0)])
    let x4 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure x1)
          Clj.countM call a0)
        let a1 ← (do
          let a0 ← (pure (Value.closure 46 []))
          fn_146 call [] [a0])
        fn_148 call [] [a0, a1])
      fn_152 call [] [a0])
    let x5 ← (do
      let a0 ← (pure (Value.closure 136 [x0, x2, x3]))
      let a1 ← (do
        fn_144 call [] [])
      let a2 ← (pure x1)
      let a3 ← (pure x4)
      fn_141 call [] [a0, a1, a2, a3])
    do
      let _ ← (do
        let x11 ← (do
          let a0 ← (pure x5)
          Clj.seqM call a0)
        let x12 ← (pure Value.nil)
        let x13 ← (pure (Value.long 0))
        let x14 ← (pure (Value.long 0))
        let rec loop_135_1 (fuel : Nat) (x11 : Value) (x12 : Value) (x13 : Value) (x14 : Value) : M Value :=
          match fuel with
          | 0 => .error .fuel
          | nfuel + 1 =>
              (do
                let t ← (do
                let a0 ← (pure x14)
                let a1 ← (pure x13)
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.lt a0r a1r))
                if truthy t then
                  do
                    let x15 ← (do
                      let t ← (pure x12)
                      let a0 ← (pure x14)
                      Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                    do
                      let _ ← (do
                        let t ← (pure x15)
                        Clj.threadStartV t)
                      do
                        let a0 ← (pure x11)
                        let a1 ← (pure x12)
                        let a2 ← (pure x13)
                        let a3 ← (do
                          let a0 ← (pure x14)
                          let a0r ← Clj.realize call a0
                          liftRun (Clj.uncheckedIncV a0r))
                        loop_135_1 nfuel a0 a1 a2 a3
                else
                  do
                    let x16 ← (do
                      let a0 ← (pure x11)
                      Clj.seqM call a0)
                    (do
                      let t ← (pure x16)
                      if truthy t then
                        do
                          let x17 ← (pure x16)
                          (do
                            let t ← (do
                            let a0 ← (pure x17)
                            fn_129 call [] [a0])
                            if truthy t then
                              do
                                let x18 ← (do
                                  let a0 ← (pure x17)
                                  fn_127 call [] [a0])
                                do
                                  let a0 ← (do
                                    let a0 ← (pure x17)
                                    fn_128 call [] [a0])
                                  let a1 ← (pure x18)
                                  let a2 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure x18)
                                      Clj.countM call a0)
                                    let a0r ← Clj.realize call a0
                                    liftRun (Clj.intCastV a0r))
                                  let a3 ← (do
                                    let a0 ← (pure (Value.long 0))
                                    let a0r ← Clj.realize call a0
                                    liftRun (Clj.intCastV a0r))
                                  loop_135_1 nfuel a0 a1 a2 a3
                            else
                              do
                                let x19 ← (do
                                  let a0 ← (pure x17)
                                  Clj.firstM call a0)
                                do
                                  let _ ← (do
                                    let t ← (pure x19)
                                    Clj.threadStartV t)
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x17)
                                      Clj.nextM call a0)
                                    let a1 ← (pure Value.nil)
                                    let a2 ← (pure (Value.long 0))
                                    let a3 ← (pure (Value.long 0))
                                    loop_135_1 nfuel a0 a1 a2 a3
                          )
                      else
                        pure Value.nil
                    )
              )
        loop_135_1 1000000 x11 x12 x13 x14)
      let _ ← ((do
        let t ← (do
        let a0 ← (do
          let a0 ← (pure x2)
          Clj.derefM call a0)
        Clj.seqM call a0)
        if truthy t then
          do
            let t ← (pure x3)
            Clj.groupInterruptV t
        else
          pure Value.nil
      ))
      let _ ← (do
        let x20 ← (do
          let a0 ← (pure x5)
          Clj.seqM call a0)
        let x21 ← (pure Value.nil)
        let x22 ← (pure (Value.long 0))
        let x23 ← (pure (Value.long 0))
        let rec loop_135_2 (fuel : Nat) (x20 : Value) (x21 : Value) (x22 : Value) (x23 : Value) : M Value :=
          match fuel with
          | 0 => .error .fuel
          | nfuel + 1 =>
              (do
                let t ← (do
                let a0 ← (pure x23)
                let a1 ← (pure x22)
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.lt a0r a1r))
                if truthy t then
                  do
                    let x24 ← (do
                      let t ← (pure x21)
                      let a0 ← (pure x23)
                      Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                    do
                      let _ ← (do
                        fn_138 call [x3, x24] [])
                      do
                        let a0 ← (pure x20)
                        let a1 ← (pure x21)
                        let a2 ← (pure x22)
                        let a3 ← (do
                          let a0 ← (pure x23)
                          let a0r ← Clj.realize call a0
                          liftRun (Clj.uncheckedIncV a0r))
                        loop_135_2 nfuel a0 a1 a2 a3
                else
                  do
                    let x26 ← (do
                      let a0 ← (pure x20)
                      Clj.seqM call a0)
                    (do
                      let t ← (pure x26)
                      if truthy t then
                        do
                          let x27 ← (pure x26)
                          (do
                            let t ← (do
                            let a0 ← (pure x27)
                            fn_129 call [] [a0])
                            if truthy t then
                              do
                                let x28 ← (do
                                  let a0 ← (pure x27)
                                  fn_127 call [] [a0])
                                do
                                  let a0 ← (do
                                    let a0 ← (pure x27)
                                    fn_128 call [] [a0])
                                  let a1 ← (pure x28)
                                  let a2 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure x28)
                                      Clj.countM call a0)
                                    let a0r ← Clj.realize call a0
                                    liftRun (Clj.intCastV a0r))
                                  let a3 ← (do
                                    let a0 ← (pure (Value.long 0))
                                    let a0r ← Clj.realize call a0
                                    liftRun (Clj.intCastV a0r))
                                  loop_135_2 nfuel a0 a1 a2 a3
                            else
                              do
                                let x29 ← (do
                                  let a0 ← (pure x27)
                                  Clj.firstM call a0)
                                do
                                  let _ ← (do
                                    fn_139 call [x3, x29] [])
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x27)
                                      Clj.nextM call a0)
                                    let a1 ← (pure Value.nil)
                                    let a2 ← (pure (Value.long 0))
                                    let a3 ← (pure (Value.long 0))
                                    loop_135_2 nfuel a0 a1 a2 a3
                          )
                      else
                        pure Value.nil
                    )
              )
        loop_135_2 1000000 x20 x21 x22 x23)
      do
        let a0 ← (do
          let a0 ← (pure (Value.closure 140 [x2]))
          let a1 ← (pure x4)
          fn_141 call [] [a0, a1])
        let a1 ← (do
          let a0 ← (pure x2)
          Clj.derefM call a0)
        pure (Value.vec [a0, a1])

def fn_135 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_135_m0 call env args
  | _ => .error (.arity "dom-top.core/real-pmap-helper" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_135 call [] [a0, a1])
    let x3 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x4 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let _ ← ((do
        let t ← (do
        let a0 ← (pure x4)
        Clj.seqM call a0)
        if truthy t then
          do
            let x ← (do
              let a0 ← (pure x4)
              Clj.firstM call a0)
            Clj.throwV x
        else
          pure Value.nil
      ))
      pure x3

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_125_m0 call env args
  | _ => .error (.arity "dom-top.core/real-pmap" args.length)

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 3 []))
    let a1 ← (do
      let a0 ← (pure (Value.long 1))
      let a1 ← (pure (Value.long 2))
      let a2 ← (pure (Value.long 3))
      pure (Value.vec [a0, a1, a2]))
    fn_125 call [] [a0, a1]

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_100_m0 call env args
  | _ => .error (.arity "domtop/pmap-inc" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x1)
    let a1 ← (pure (Value.long 2))
    Clj.equivM call a0 a1)
    if truthy t then
      do
        let x ← (do
          let a0 ← (pure (Value.str "boom"))
          let a1 ← (do
            let a0 ← (pure (Value.kw "x"))
            let a1 ← (pure x1)
            pure (Value.mapv [(a0, a1)]))
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.exInfoV [a0r, a1r]))
        Clj.throwV x
    else
      pure x1
  )

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_102_m0 call env args
  | _ => .error (.arity "domtop$pmap_throws$fn" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  Clj.tryV
    (
      do
        let a0 ← (pure (Value.closure 102 []))
        let a1 ← (do
          let a0 ← (pure (Value.long 1))
          let a1 ← (pure (Value.long 2))
          let a2 ← (pure (Value.long 3))
          pure (Value.vec [a0, a1, a2]))
        fn_125 call [] [a0, a1]
    )
    [
      ("clojure.lang.ExceptionInfo", fun x0 => (
        do
          let a0 ← (pure x0)
          let a0r ← Clj.realize call a0
          liftRun (Clj.exDataV a0r)
      ))
    ]
    none

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_101_m0 call env args
  | _ => .error (.arity "domtop/pmap-throws" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x2)
    let a1 ← (pure (Value.long 1))
    Clj.equivM call a0 a1)
    if truthy t then
      do
        let x ← (do
          let a0 ← (pure (Value.str "first"))
          let a1 ← (do
            let a0 ← (pure (Value.kw "x"))
            let a1 ← (pure x2)
            pure (Value.mapv [(a0, a1)]))
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.exInfoV [a0r, a1r]))
        Clj.throwV x
    else
      do
        let a0 ← (pure c0)
        Clj.derefM call a0
  )

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_104_m0 call env args
  | _ => .error (.arity "domtop$pmap_interrupts_waiter$fn" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      Clj.promiseV)
    Clj.tryV
      (
        do
          let a0 ← (pure (Value.closure 104 [x0]))
          let a1 ← (do
            let a0 ← (pure (Value.long 1))
            let a1 ← (pure (Value.long 2))
            pure (Value.vec [a0, a1]))
          fn_125 call [] [a0, a1]
      )
      [
        ("clojure.lang.ExceptionInfo", fun x1 => (
          do
            let a0 ← (pure x1)
            let a0r ← Clj.realize call a0
            liftRun (Clj.exMessageV a0r)
        ))
      ]
      none

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_103_m0 call env args
  | _ => .error (.arity "domtop/pmap-interrupts-waiter" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let _ ← (do
          let a0 ← (pure c0)
          let a1 ← (pure (Value.closure 3 []))
          Clj.swapV call a0 a1 [] 1000)
        (do
          let t ← (do
          let a0 ← (pure c1)
          let a1 ← (pure (Value.long 3))
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.lt a0r a1r))
          if truthy t then
            do
              let x ← (do
                let a0 ← (pure (Value.str "again"))
                let a1 ← (pure (Value.mapv []))
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.exInfoV [a0r, a1r]))
              Clj.throwV x
          else
            do
              let a0 ← (pure c1)
              let a1 ← (do
                let a0 ← (pure c0)
                Clj.derefM call a0)
              pure (Value.vec [a0, a1])
        )
    )
    [
      ("clojure.lang.ExceptionInfo", fun x3 => (
        do
          let a0 ← (do
            let a0 ← (do
              let a0 ← (pure c1)
              let a0r ← Clj.realize call a0
              liftRun (Clj.inc a0r))
            pure (Value.vec [a0]))
          pure (Value.jobj "dom_top.core.Retry" [("bindings", a0), ("__meta", Value.nil), ("__extmap", Value.nil)])
      ))
    ]
    none

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_106_m0 call env args
  | _ => .error (.arity "domtop$retries$fn" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.atomV a0)
    do
      let x1 ← (do
        let a0 ← (pure (Value.long 0))
        let a0r ← Clj.realize call a0
        liftRun (Clj.boundFnV a0r))
      let rec loop_105_3 (fuel : Nat) (x1 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            do
              let x2 ← (do
                fn_106 call [x0, x1] [])
              (do
                let t ← (do
                let x ← (pure x2)
                Clj.instanceOfM call "dom_top.core.Retry" x)
                if truthy t then
                  do
                    let a0 ← (do
                      let a0 ← (do
                        let t ← (pure x2)
                        Clj.fieldM t "bindings")
                      let a1 ← (pure (Value.long 0))
                      Clj.nthM call a0 a1)
                    loop_105_3 nfuel a0
                else
                  pure x2
              )
      loop_105_3 1000000 x1

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.arity "domtop/retries" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x3)
    let a1 ← (pure (Value.long 1))
    Clj.equivM call a0 a1)
    if truthy t then
      do
        let _ ← (do
          let a0 ← (pure c1)
          Clj.derefM call a0)
        do
          let x ← (do
            let a0 ← (pure (Value.str "first"))
            let a1 ← (do
              let a0 ← (pure (Value.kw "x"))
              let a1 ← (pure x3)
              pure (Value.mapv [(a0, a1)]))
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.exInfoV [a0r, a1r]))
          Clj.throwV x
    else
      do
        let _ ← (do
          let a0 ← (pure c1)
          let a1 ← (pure (Value.bool true))
          Clj.deliverV a0 a1)
        do
          let a0 ← (pure c0)
          Clj.derefM call a0
  )

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_108_m0 call env args
  | _ => .error (.arity "domtop$pmap_interrupts_started_waiter$fn" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      Clj.promiseV)
    let x1 ← (do
      Clj.promiseV)
    Clj.tryV
      (
        do
          let a0 ← (pure (Value.closure 108 [x0, x1]))
          let a1 ← (do
            let a0 ← (pure (Value.long 1))
            let a1 ← (pure (Value.long 2))
            pure (Value.vec [a0, a1]))
          fn_125 call [] [a0, a1]
      )
      [
        ("clojure.lang.ExceptionInfo", fun x2 => (
          do
            let a0 ← (pure x2)
            let a0r ← Clj.realize call a0
            liftRun (Clj.exMessageV a0r)
        ))
      ]
      none

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.arity "domtop/pmap-interrupts-started-waiter" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    let a0 ← (pure x2)
    let a1 ← (pure x3)
    call f [a0, a1]

def fn_110_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c1)
    let a0 ← (pure x4)
    call f [a0]

def fn_110_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    call f []

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_110_m0 call env args
  | 1 => fn_110_m1 call env args
  | 0 => fn_110_m2 call env args
  | _ => .error (.arity "clojure.core$completing$fn" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  pure (Value.closure 110 [x0, x1])

def fn_109_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let a0 ← (pure x5)
    let a1 ← (pure (Value.closure 131 []))
    call (Value.closure 109 []) [a0, a1]

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_109_m0 call env args
  | 1 => fn_109_m1 call env args
  | _ => .error (.arity "clojure.core/completing" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_129 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x7)
                fn_127 call [] [a0])
              let a1 ← (do
                let f ← (pure c6)
                let a0 ← (do
                  let a0 ← (pure x7)
                  fn_128 call [] [a0])
                let a1 ← (pure c5)
                call f [a0, a1])
              fn_126 call [] [a0, a1]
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

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_113_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat$fn" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := Value.closure 112 env
  do
    let a0 ← (pure (Value.closure 113 [x4, x5, x6]))
    Clj.lazySeq a0

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_112_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_129 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x10)
                fn_127 call [] [a0])
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x10)
                  fn_128 call [] [a0])
                let a1 ← (pure c9)
                call (Value.closure 111 []) [a0, a1])
              fn_126 call [] [a0, a1]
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
                call (Value.closure 111 []) [a0, a1])
              Clj.consM a0 a1
        )
      else
        pure c9
    )

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_114_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c11 := env.getD 0 Value.nil
  pure c11

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_115_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_116_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let x3 ← (pure (Value.closure 112 []))
    do
      let f ← (pure x3)
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        call (Value.closure 111 []) [a0, a1])
      let a1 ← (pure x2)
      call f [a0, a1]

def fn_111_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 114 [x8, x9]))
    Clj.lazySeq a0

def fn_111_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 115 [x11]))
    Clj.lazySeq a0

def fn_111_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 116 []))
    Clj.lazySeq a0

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_111_m1 call env args
  | 1 => fn_111_m2 call env args
  | 0 => fn_111_m3 call env args
  | _ => if args.length ≥ 2 then fn_111_m0 call env args
    else .error (.arity "clojure.core/concat" args.length)

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    (fun a b => liftRun (Clj.identicalRun a b)) a0 a1

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_117_m0 call env args
  | _ => .error (.arity "clojure.core/identical?" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    Clj.seqM call a0)
    if truthy t then
      pure x0
    else
      pure Value.nil
  )

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_121_m0 call env args
  | _ => .error (.arity "clojure.core/not-empty" args.length)

def fn_130_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentHashMap/create")

def fn_130_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.mapv [])

def fn_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_130_m1 call env args
  | _ => if args.length ≥ 0 then fn_130_m0 call env args
    else .error (.arity "clojure.core/hash-map" args.length)

def fn_132_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/popThreadBindings")

def fn_132 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_132_m0 call env args
  | _ => .error (.arity "clojure.core/pop-thread-bindings" args.length)

def fn_134_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/pushThreadBindings")

def fn_134 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_134_m0 call env args
  | _ => .error (.arity "clojure.core/push-thread-bindings" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let x1 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
    do
      do
        let _ ← (do
          let a0 ← (do
            let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
            let a1 ← (pure x1)
            fn_130 call [] [a0, a1])
          fn_134 call [] [a0])
        Clj.tryV
          (
            do
              let _ ← (do
                let a0 ← (pure (Value.closure 133 []))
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
              fn_132 call [] []
          ))

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_122_m0 call env args
    else .error (.arity "clojure.core/pr-str" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let rec fn_123_m0_loop (fuel : Nat) (x0 : Value) (x1 : Value) : M Value :=
    match fuel with
    | 0 => .error .fuel
    | nfuel + 1 =>
        do
          let x2 ← (do
            let a0 ← (pure x1)
            Clj.seqM call a0)
          (do
            let t ← (pure x2)
            if truthy t then
              do
                let x3 ← (pure x2)
                do
                  let x4 ← (do
                    let f ← (pure x0)
                    let a0 ← (do
                      let a0 ← (pure x3)
                      Clj.firstM call a0)
                    call f [a0])
                  (do
                    let t ← (pure x4)
                    if truthy t then
                      pure x4
                    else
                      do
                        let a0 ← (pure x0)
                        let a1 ← (do
                          let a0 ← (pure x3)
                          Clj.nextM call a0)
                        fn_123_m0_loop nfuel a0 a1
                  )
            else
              pure Value.nil
          )
  fn_123_m0_loop 1000000 x0 x1

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_123_m0 call env args
  | _ => .error (.arity "clojure.core/some" args.length)

def fn_131_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure x0

def fn_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_131_m0 call env args
  | _ => .error (.arity "clojure.core/identity" args.length)

def fn_143_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_143 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_143_m0 call env args
  | _ => .error (.arity "clojure.core/pr-on" args.length)

def fn_133_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_133_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*out*"))
    fn_143 call [] [a0, a1]

def fn_133_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_133 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_133_m1 call env args
  | 0 => fn_133_m2 call env args
  | _ => if args.length ≥ 1 then fn_133_m0 call env args
    else .error (.arity "clojure.core/pr" args.length)

def fn_154_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.inc a0r)

def fn_154 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_154_m0 call env args
  | _ => .error (.arity "clojure.core/inc'" args.length)

def fn_172_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
        fn_109 call [] [a0])
      let a2 ← (pure x4)
      let a3 ← (pure x1)
      fn_124 call [] [a0, a1, a2, a3]

def fn_172 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_172_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.reduce" args.length)

def fn_173_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_173 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_173_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.iterator" args.length)

def fn_174_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  let x17 := args.getD 1 Value.nil
  let x18 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x16)
      Clj.fieldM t "latch")
    let x1 ← (do
      let t ← (pure x16)
      Clj.fieldM t "value")
    let x2 ← (do
      let t ← (pure x16)
      Clj.fieldM t "error")
    (do
      let t ← (do
      let t ← (pure x0)
      let a0 ← (pure x17)
      let a1 ← (pure (Clj.timeUnitV "MILLISECONDS"))
      Clj.jvirt call t "java.util.concurrent.CountDownLatch" "await(long,java.util.concurrent.TimeUnit)" [a0, a1])
      if truthy t then
        do
          let x19 ← (do
            let a0 ← (pure x1)
            Clj.derefM call a0)
          (do
            let t ← (do
            let a0 ← (pure (Value.kw "dom-top.core/throw"))
            let a1 ← (pure x19)
            (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
            if truthy t then
              do
                let x ← (do
                  let a0 ← (pure x2)
                  Clj.derefM call a0)
                Clj.throwV x
            else
              pure x19
          )
      else
        pure x18
    )

def fn_174 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_174_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.deref" args.length)

def fn_175_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x20 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x20)
      Clj.fieldM t "latch")
    let x1 ← (do
      let t ← (pure x20)
      Clj.fieldM t "value")
    let x2 ← (do
      let t ← (pure x20)
      Clj.fieldM t "error")
    do
      let _ ← (do
        let t ← (pure x0)
        Clj.latchAwaitV t)
      do
        let x21 ← (do
          let a0 ← (pure x1)
          Clj.derefM call a0)
        (do
          let t ← (do
          let a0 ← (pure (Value.kw "dom-top.core/throw"))
          let a1 ← (pure x21)
          (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
          if truthy t then
            do
              let x ← (do
                let a0 ← (pure x2)
                Clj.derefM call a0)
              Clj.throwV x
          else
            pure x21
        )

def fn_175 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_175_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.deref" args.length)

def fn_176_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let x13 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x12)
      Clj.fieldM t "latch")
    let x1 ← (do
      let t ← (pure x12)
      Clj.fieldM t "value")
    let x2 ← (do
      let t ← (pure x12)
      Clj.fieldM t "error")
    (do
      let t ← (do
      let x14 ← (do
        let a0 ← (do
          let t ← (pure x0)
          (fun r => Clj.getF r "count") t)
        let a0r ← Clj.realize call a0
        liftRun (Clj.isPosV a0r))
      (do
        let t ← (pure x14)
        if truthy t then
          do
            let a0 ← (pure x1)
            let a1 ← (pure x0)
            let a2 ← (pure x13)
            Clj.casV a0 a1 a2
        else
          pure x14
      ))
      if truthy t then
        do
          let _ ← (do
            let t ← (pure x0)
            Clj.latchCountDownV t)
          pure x12
      else
        pure Value.nil
    )

def fn_176 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_176_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.invoke" args.length)

def fn_177_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x15 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x15)
      Clj.fieldM t "latch")
    let x1 ← (do
      let t ← (pure x15)
      Clj.fieldM t "value")
    let x2 ← (do
      let t ← (pure x15)
      Clj.fieldM t "error")
    do
      let a0 ← (do
        let t ← (pure x0)
        (fun r => Clj.getF r "count") t)
      let a0r ← Clj.realize call a0
      liftRun (Clj.isZeroV a0r)

def fn_177 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_177_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.isRealized" args.length)

def fn_178_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let x10 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x9)
      Clj.fieldM t "latch")
    let x1 ← (do
      let t ← (pure x9)
      Clj.fieldM t "value")
    let x2 ← (do
      let t ← (pure x9)
      Clj.fieldM t "error")
    (do
      let t ← (do
      let x11 ← (do
        let a0 ← (do
          let t ← (pure x0)
          (fun r => Clj.getF r "count") t)
        let a0r ← Clj.realize call a0
        liftRun (Clj.isPosV a0r))
      (do
        let t ← (pure x11)
        if truthy t then
          do
            let a0 ← (pure x1)
            let a1 ← (pure x0)
            let a2 ← (pure (Value.kw "dom-top.core/throw"))
            Clj.casV a0 a1 a2
        else
          pure x11
      ))
      if truthy t then
        do
          let _ ← (do
            let a0 ← (pure x2)
            let a1 ← (pure x10)
            Clj.resetV a0 a1)
          let _ ← (do
            let t ← (pure x0)
            Clj.latchCountDownV t)
          pure x9
      else
        pure Value.nil
    )

def fn_178 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_178_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.deliverThrow" args.length)

def fn_179_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  let x8 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x7)
      Clj.fieldM t "latch")
    let x1 ← (do
      let t ← (pure x7)
      Clj.fieldM t "value")
    let x2 ← (do
      let t ← (pure x7)
      Clj.fieldM t "error")
    do
      let a0 ← (pure x7)
      let a1 ← (pure x8)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1

def fn_179 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_179_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.equals" args.length)

def fn_180_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x3)
      Clj.fieldM t "latch")
    let x1 ← (do
      let t ← (pure x3)
      Clj.fieldM t "value")
    let x2 ← (do
      let t ← (pure x3)
      Clj.fieldM t "error")
    do
      let x4 ← (do
        let a0 ← (do
          let t ← (pure x0)
          (fun r => Clj.getF r "count") t)
        let a0r ← Clj.realize call a0
        liftRun (Clj.isPosV a0r))
      let x5 ← (do
        let a0 ← (pure x1)
        Clj.derefM call a0)
      let x6 ← (do
        let a0 ← (pure (Value.kw "dom-top.core/throw"))
        let a1 ← (pure x5)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      do
        let a0 ← (pure (Value.str "#ExPromise{:status "))
        let a1 ← ((do
          let t ← (pure x4)
          if truthy t then
            pure (Value.str ":pending")
          else
            (do
              let t ← (pure x6)
              if truthy t then
                pure (Value.str ":failed")
              else
                (do
                  let t ← (pure (Value.bool true))
                  if truthy t then
                    pure (Value.str ":ready")
                  else
                    pure Value.nil
                )
            )
        ))
        let a2 ← (pure (Value.str ", :val "))
        let a3 ← (do
          let a0 ← ((do
            let t ← (pure x4)
            if truthy t then
              pure Value.nil
            else
              (do
                let t ← (pure x6)
                if truthy t then
                  do
                    let a0 ← (pure x2)
                    Clj.derefM call a0
                else
                  (do
                    let t ← (pure (Value.bool true))
                    if truthy t then
                      pure x5
                    else
                      pure Value.nil
                  )
              )
          ))
          fn_122 call [] [a0])
        let a4 ← (pure (Value.str "}"))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        let a2r ← Clj.realize call a2
        let a3r ← Clj.realize call a3
        let a4r ← Clj.realize call a4
        liftRun (Clj.strV [a0r, a1r, a2r, a3r, a4r])

def fn_180 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_180_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.toString" args.length)

def fn_181_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x1)
      Clj.fieldM t "value")
    do
      let a0 ← (pure (Value.str "(Return. "))
      let a1 ← (do
        let a0 ← (pure x0)
        fn_122 call [] [a0])
      let a2 ← (pure (Value.str ")"))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      liftRun (Clj.strV [a0r, a1r, a2r])

def fn_181 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_181_m0 call env args
  | _ => .error (.arity "dom_top.core.Return.toString" args.length)

def fn_182_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.util.Date" "getTime()" []

def fn_182 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_182_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_183_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.time.Instant" "toEpochMilli()" []

def fn_183 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_183_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_184_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_184 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_184_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_186_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_186 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_186_m0 call env args
  | _ => .error (.arity "clojure.core$fn$fn" args.length)

def fn_185_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 186 [x4]))
    let a1 ← (pure x5)
    let a2 ← (pure x3)
    Clj.reduceM call a0 a1 a2

def fn_185 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_185_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_187_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  let x10 := args.getD 2 Value.nil
  do
    let t ← (pure x8)
    let a0 ← (pure x9)
    let a1 ← (pure x10)
    Clj.jvirt call t "clojure.lang.IKVReduce" "kvreduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_187 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_187_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

/-- `clojure.core.protocols/coll-reduce`: protocol `clojure.core.protocols/CollReduce`'s method, dispatched on its first argument. -/
def fn_188 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core.protocols/CollReduce" "clojure.core.protocols.CollReduce" "coll_reduce" [] args

/-- `clojure.core.protocols/kv-reduce`: protocol `clojure.core.protocols/IKVReduce`'s method, dispatched on its first argument. -/
def fn_189 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core.protocols/IKVReduce" "clojure.core.protocols.IKVReduce" "kv_reduce" [("nil", Value.closure 184 []), ("java.lang.Object", Value.closure 185 []), ("clojure.lang.IKVReduce", Value.closure 187 [])] args

/-- `clojure.core/inst-ms*`: protocol `clojure.core/Inst`'s method, dispatched on its first argument. -/
def fn_190 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core/Inst" "clojure.core.Inst" "inst_ms_STAR_" [("java.util.Date", Value.closure 182 []), ("java.time.Instant", Value.closure 183 [])] args

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 127 => some (fn_127 call env args)
  | 128 => some (fn_128 call env args)
  | 129 => some (fn_129 call env args)
  | 137 => some (fn_137 call env args)
  | 136 => some (fn_136 call env args)
  | 138 => some (fn_138 call env args)
  | 139 => some (fn_139 call env args)
  | 145 => some (fn_145 call env args)
  | 140 => some (fn_140 call env args)
  | 119 => some (fn_119 call env args)
  | 124 => some (fn_124 call env args)
  | 118 => some (fn_118 call env args)
  | 142 => some (fn_142 call env args)
  | 159 => some (fn_159 call env args)
  | 158 => some (fn_158 call env args)
  | 160 => some (fn_160 call env args)
  | 161 => some (fn_161 call env args)
  | 162 => some (fn_162 call env args)
  | 126 => some (fn_126 call env args)
  | 168 => some (fn_168 call env args)
  | 169 => some (fn_169 call env args)
  | 170 => some (fn_170 call env args)
  | 163 => some (fn_163 call env args)
  | 165 => some (fn_165 call env args)
  | 164 => some (fn_164 call env args)
  | 157 => some (fn_157 call env args)
  | 141 => some (fn_141 call env args)
  | 155 => some (fn_155 call env args)
  | 156 => some (fn_156 call env args)
  | 144 => some (fn_144 call env args)
  | 147 => some (fn_147 call env args)
  | 149 => some (fn_149 call env args)
  | 120 => some (fn_120 call env args)
  | 171 => some (fn_171 call env args)
  | 153 => some (fn_153 call env args)
  | 151 => some (fn_151 call env args)
  | 167 => some (fn_167 call env args)
  | 150 => some (fn_150 call env args)
  | 148 => some (fn_148 call env args)
  | 146 => some (fn_146 call env args)
  | 166 => some (fn_166 call env args)
  | 152 => some (fn_152 call env args)
  | 135 => some (fn_135 call env args)
  | 125 => some (fn_125 call env args)
  | 100 => some (fn_100 call env args)
  | 102 => some (fn_102 call env args)
  | 101 => some (fn_101 call env args)
  | 104 => some (fn_104 call env args)
  | 103 => some (fn_103 call env args)
  | 106 => some (fn_106 call env args)
  | 105 => some (fn_105 call env args)
  | 108 => some (fn_108 call env args)
  | 107 => some (fn_107 call env args)
  | 110 => some (fn_110 call env args)
  | 109 => some (fn_109 call env args)
  | 113 => some (fn_113 call env args)
  | 112 => some (fn_112 call env args)
  | 114 => some (fn_114 call env args)
  | 115 => some (fn_115 call env args)
  | 116 => some (fn_116 call env args)
  | 111 => some (fn_111 call env args)
  | 117 => some (fn_117 call env args)
  | 121 => some (fn_121 call env args)
  | 130 => some (fn_130 call env args)
  | 132 => some (fn_132 call env args)
  | 134 => some (fn_134 call env args)
  | 122 => some (fn_122 call env args)
  | 123 => some (fn_123 call env args)
  | 131 => some (fn_131 call env args)
  | 143 => some (fn_143 call env args)
  | 133 => some (fn_133 call env args)
  | 154 => some (fn_154 call env args)
  | 172 => some (fn_172 call env args)
  | 173 => some (fn_173 call env args)
  | 174 => some (fn_174 call env args)
  | 175 => some (fn_175 call env args)
  | 176 => some (fn_176 call env args)
  | 177 => some (fn_177 call env args)
  | 178 => some (fn_178 call env args)
  | 179 => some (fn_179 call env args)
  | 180 => some (fn_180 call env args)
  | 181 => some (fn_181 call env args)
  | 182 => some (fn_182 call env args)
  | 183 => some (fn_183 call env args)
  | 184 => some (fn_184 call env args)
  | 186 => some (fn_186 call env args)
  | 185 => some (fn_185 call env args)
  | 187 => some (fn_187 call env args)
  | 188 => some (fn_188 call env args)
  | 189 => some (fn_189 call env args)
  | 190 => some (fn_190 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | "clojure.core.Eduction", "iterator", 0 => some 173
  | "clojure.core.Eduction", "reduce", 2 => some 172
  | "dom_top.core.ExPromise", "deliverThrow", 1 => some 178
  | "dom_top.core.ExPromise", "deref", 0 => some 175
  | "dom_top.core.ExPromise", "deref", 2 => some 174
  | "dom_top.core.ExPromise", "equals", 1 => some 179
  | "dom_top.core.ExPromise", "invoke", 1 => some 176
  | "dom_top.core.ExPromise", "isRealized", 0 => some 177
  | "dom_top.core.ExPromise", "toString", 0 => some 180
  | "dom_top.core.Return", "toString", 0 => some 181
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

def defNames : List (String × Nat) := [("clojure.core.protocols/coll-reduce", 188), ("clojure.core.protocols/kv-reduce", 189), ("clojure.core/chunk", 168), ("clojure.core/chunk-append", 169), ("clojure.core/chunk-buffer", 170), ("clojure.core/chunk-cons", 126), ("clojure.core/chunk-first", 127), ("clojure.core/chunk-rest", 128), ("clojure.core/chunked-seq?", 129), ("clojure.core/completing", 109), ("clojure.core/concat", 111), ("clojure.core/ensure-reduced", 153), ("clojure.core/hash-map", 130), ("clojure.core/identical?", 117), ("clojure.core/identity", 131), ("clojure.core/inc'", 154), ("clojure.core/inst-ms*", 190), ("clojure.core/int?", 155), ("clojure.core/into", 118), ("clojure.core/iterate", 156), ("clojure.core/map", 157), ("clojure.core/mapv", 141), ("clojure.core/not", 120), ("clojure.core/not-empty", 121), ("clojure.core/pop-thread-bindings", 132), ("clojure.core/pr", 133), ("clojure.core/pr-on", 143), ("clojure.core/pr-str", 122), ("clojure.core/push-thread-bindings", 134), ("clojure.core/range", 144), ("clojure.core/realized?", 145), ("clojure.core/reduced", 171), ("clojure.core/repeatedly", 146), ("clojure.core/some", 123), ("clojure.core/take", 148), ("clojure.core/transduce", 124), ("clojure.core/vec", 152), ("clojure.core/vector?", 166), ("clojure.core/volatile!", 167), ("dom-top.core/real-pmap", 125), ("dom-top.core/real-pmap-helper", 135), ("domtop/pmap-inc", 100), ("domtop/pmap-interrupts-started-waiter", 107), ("domtop/pmap-interrupts-waiter", 103), ("domtop/pmap-throws", 101), ("domtop/retries", 105)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenDomTopFixed
