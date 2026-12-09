import Clj

set_option linter.unusedVariables false

namespace GenLazy

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | "clojure.core.Eduction" => some ["clojure.lang.IType", "java.lang.Iterable", "clojure.lang.IReduceInit", "clojure.lang.Sequential", "java.lang.Object"]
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

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  do
    let x8 ← (do
      let a0 ← (pure (Value.closure 20 []))
      let a1 ← (pure c6)
      call (Value.closure 100 []) [a0, a1])
    (do
      let t ← (do
      let a0 ← (pure (Value.closure 153 []))
      let a1 ← (pure x8)
      let a1r ← Clj.realizeColl call a1
      Clj.everyV call a0 a1r)
      if truthy t then
        do
          let a0 ← (do
            let a0 ← (pure (Value.closure 11 []))
            let a1 ← (pure x8)
            call (Value.closure 100 []) [a0, a1])
          let a1 ← (do
            let f ← (pure c7)
            let a0 ← (do
              let a0 ← (pure (Value.closure 12 []))
              let a1 ← (pure x8)
              call (Value.closure 100 []) [a0, a1])
            call f [a0])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.arity "clojure.core$map$step$fn" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := Value.closure 101 env
  do
    let a0 ← (pure (Value.closure 102 [x6, x7]))
    Clj.lazySeq a0

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_101_m0 call env args
  | _ => .error (.arity "clojure.core$map$step" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x9)
    let a1r ← Clj.realizeColl call a1
    Clj.applyV call a0 [] a1r

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_103_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            call (Value.closure 100 []) [a0, a1, a2, a3])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_104_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            call (Value.closure 100 []) [a0, a1, a2])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.ChunkBuffer" "chunk()" []

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_126_m0 call env args
  | _ => .error (.arity "clojure.core/chunk" args.length)

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "clojure.lang.ChunkBuffer" "add(java.lang.Object)" [a0]

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_127_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-append" args.length)

def fn_128_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.ChunkBuffer")

def fn_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_128_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-buffer" args.length)

def fn_129_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_129_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-cons" args.length)

def fn_130_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedFirst()" []

def fn_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_130_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-first" args.length)

def fn_131_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedMore()" []

def fn_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_131_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-rest" args.length)

def fn_132_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IChunkedSeq" x

def fn_132 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_132_m0 call env args
  | _ => .error (.arity "clojure.core/chunked-seq?" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            fn_132 call [] [a0])
            if truthy t then
              do
                let x29 ← (do
                  let a0 ← (pure x28)
                  fn_130 call [] [a0])
                let x30 ← (do
                  let a0 ← (do
                    let a0 ← (pure x29)
                    Clj.countM call a0)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.intCastV a0r))
                let x31 ← (do
                  let a0 ← (pure x30)
                  fn_128 call [] [a0])
                do
                  let _ ← (do
                    let x32 ← (do
                      let a0 ← (pure x30)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.longCastV a0r))
                    do
                      let x33 ← (pure (Value.long 0))
                      let rec loop_106_0 (fuel : Nat) (x33 : Value) : M Value :=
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
                                    fn_127 call [] [a0, a1])
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x33)
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.uncheckedIncV a0r))
                                    loop_106_0 nfuel a0
                              else
                                pure Value.nil
                            )
                      loop_106_0 1000000 x33)
                  do
                    let a0 ← (do
                      let a0 ← (pure x31)
                      fn_126 call [] [a0])
                    let a1 ← (do
                      let a0 ← (pure c25)
                      let a1 ← (do
                        let a0 ← (pure x28)
                        fn_131 call [] [a0])
                      call (Value.closure 100 []) [a0, a1])
                    fn_129 call [] [a0, a1]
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
                  call (Value.closure 100 []) [a0, a1])
                Clj.consM a0 a1
          )
      else
        pure Value.nil
    )

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_106_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_108_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_108_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x41 := args.getD 0 Value.nil
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    let a0 ← (pure x41)
    call f [a0]

def fn_108_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    call f []

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_108_m1 call env args
  | 1 => fn_108_m2 call env args
  | 0 => fn_108_m3 call env args
  | _ => if args.length ≥ 2 then fn_108_m0 call env args
    else .error (.arity "clojure.core$map$fn$fn" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x35 := args.getD 0 Value.nil
  let c34 := env.getD 0 Value.nil
  pure (Value.closure 108 [c34, x35])

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_107_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  do
    let x5 ← (pure (Value.closure 101 []))
    do
      let a0 ← (pure (Value.closure 103 [x0]))
      let a1 ← (do
        let f ← (pure x5)
        let a0 ← (do
          let a0 ← (pure x4)
          let a1 ← (pure x3)
          let a2 ← (pure x2)
          let a3 ← (pure x1)
          liftRun ([a1, a2, a3].foldlM Clj.conjV a0))
        call f [a0])
      call (Value.closure 100 []) [a0, a1]

def fn_100_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let x12 := args.getD 2 Value.nil
  let x13 := args.getD 3 Value.nil
  do
    let a0 ← (pure (Value.closure 104 [x10, x11, x12, x13]))
    Clj.lazySeq a0

def fn_100_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x19 := args.getD 0 Value.nil
  let x20 := args.getD 1 Value.nil
  let x21 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 105 [x19, x20, x21]))
    Clj.lazySeq a0

def fn_100_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x25 := args.getD 0 Value.nil
  let x26 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 106 [x25, x26]))
    Clj.lazySeq a0

def fn_100_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x34 := args.getD 0 Value.nil
  pure (Value.closure 107 [x34])

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_100_m1 call env args
  | 3 => fn_100_m2 call env args
  | 2 => fn_100_m3 call env args
  | 1 => fn_100_m4 call env args
  | _ => if args.length ≥ 4 then fn_100_m0 call env args
    else .error (.arity "clojure.core/map" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (pure c1)
      Clj.seqM call a0)
    (do
      let t ← (pure x2)
      if truthy t then
        do
          let x3 ← (pure x2)
          (do
            let t ← (do
            let a0 ← (pure x3)
            fn_132 call [] [a0])
            if truthy t then
              do
                let x4 ← (do
                  let a0 ← (pure x3)
                  fn_130 call [] [a0])
                let x5 ← (do
                  let a0 ← (pure x4)
                  Clj.countM call a0)
                let x6 ← (do
                  let a0 ← (pure x5)
                  fn_128 call [] [a0])
                do
                  let _ ← (do
                    let x7 ← (do
                      let a0 ← (pure x5)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.longCastV a0r))
                    do
                      let x8 ← (pure (Value.long 0))
                      let rec loop_110_1 (fuel : Nat) (x8 : Value) : M Value :=
                        match fuel with
                        | 0 => .error .fuel
                        | nfuel + 1 =>
                            (do
                              let t ← (do
                              let a0 ← (pure x8)
                              let a1 ← (pure x7)
                              let a0r ← Clj.realize call a0
                              let a1r ← Clj.realize call a1
                              liftRun (Clj.lt a0r a1r))
                              if truthy t then
                                do
                                  let _ ← (do
                                    let x9 ← (do
                                      let t ← (pure x4)
                                      let a0 ← (pure x8)
                                      Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                                    (do
                                      let t ← (do
                                      let f ← (pure c0)
                                      let a0 ← (pure x9)
                                      call f [a0])
                                      if truthy t then
                                        do
                                          let a0 ← (pure x6)
                                          let a1 ← (pure x9)
                                          fn_127 call [] [a0, a1]
                                      else
                                        pure Value.nil
                                    ))
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x8)
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.uncheckedIncV a0r))
                                    loop_110_1 nfuel a0
                              else
                                pure Value.nil
                            )
                      loop_110_1 1000000 x8)
                  do
                    let a0 ← (do
                      let a0 ← (pure x6)
                      fn_126 call [] [a0])
                    let a1 ← (do
                      let a0 ← (pure c0)
                      let a1 ← (do
                        let a0 ← (pure x3)
                        fn_131 call [] [a0])
                      call (Value.closure 109 []) [a0, a1])
                    fn_129 call [] [a0, a1]
            else
              do
                let x10 ← (do
                  let a0 ← (pure x3)
                  Clj.firstM call a0)
                let x11 ← (do
                  let a0 ← (pure x3)
                  Clj.moreM call a0)
                (do
                  let t ← (do
                  let f ← (pure c0)
                  let a0 ← (pure x10)
                  call f [a0])
                  if truthy t then
                    do
                      let a0 ← (pure x10)
                      let a1 ← (do
                        let a0 ← (pure c0)
                        let a1 ← (pure x11)
                        call (Value.closure 109 []) [a0, a1])
                      Clj.consM a0 a1
                  else
                    do
                      let a0 ← (pure c0)
                      let a1 ← (pure x11)
                      call (Value.closure 109 []) [a0, a1]
                )
          )
      else
        pure Value.nil
    )

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_110_m0 call env args
  | _ => .error (.arity "clojure.core$filter$fn" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let x15 := args.getD 1 Value.nil
  let c12 := env.getD 0 Value.nil
  let c13 := env.getD 1 Value.nil
  (do
    let t ← (do
    let f ← (pure c12)
    let a0 ← (pure x15)
    call f [a0])
    if truthy t then
      do
        let f ← (pure c13)
        let a0 ← (pure x14)
        let a1 ← (pure x15)
        call f [a0, a1]
    else
      pure x14
  )

def fn_112_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  let c12 := env.getD 0 Value.nil
  let c13 := env.getD 1 Value.nil
  do
    let f ← (pure c13)
    let a0 ← (pure x16)
    call f [a0]

def fn_112_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c12 := env.getD 0 Value.nil
  let c13 := env.getD 1 Value.nil
  do
    let f ← (pure c13)
    call f []

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_112_m0 call env args
  | 1 => fn_112_m1 call env args
  | 0 => fn_112_m2 call env args
  | _ => .error (.arity "clojure.core$filter$fn$fn" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let c12 := env.getD 0 Value.nil
  pure (Value.closure 112 [c12, x13])

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_111_m0 call env args
  | _ => .error (.arity "clojure.core$filter$fn" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 110 [x0, x1]))
    Clj.lazySeq a0

def fn_109_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  pure (Value.closure 111 [x12])

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_109_m0 call env args
  | 1 => fn_109_m1 call env args
  | _ => .error (.arity "clojure.core/filter" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.long 2))
    let a1 ← (pure x0)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.multiply a0r a1r)

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_114_m0 call env args
  | _ => .error (.arity "lazy$infinite$fn" args.length)

def fn_143_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let rec fn_143_m0_loop (fuel : Nat) (x4 : Value) (x5 : Value) : M Value :=
    match fuel with
    | 0 => .error .fuel
    | nfuel + 1 =>
        do
          let x6 ← (do
            let a0 ← (pure x5)
            Clj.seqM call a0)
          (do
            let t ← (do
            let x7 ← (do
              let a0 ← (pure x4)
              let a0r ← Clj.realize call a0
              liftRun (Clj.isPosV a0r))
            (do
              let t ← (pure x7)
              if truthy t then
                pure x6
              else
                pure x7
            ))
            if truthy t then
              do
                let a0 ← (do
                  let a0 ← (pure x4)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.dec a0r))
                let a1 ← (do
                  let a0 ← (pure x6)
                  Clj.moreM call a0)
                fn_143_m0_loop nfuel a0 a1
            else
              pure x6
          )
  fn_143_m0_loop 1000000 x4 x5

def fn_143 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_143_m0 call env args
  | _ => .error (.arity "clojure.core$drop$step" args.length)

def fn_144_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c3 := env.getD 2 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (pure c0)
    let a1 ← (pure c1)
    call f [a0, a1]

def fn_144 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_144_m0 call env args
  | _ => .error (.arity "clojure.core$drop$fn" args.length)

def fn_146_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  let x12 := args.getD 1 Value.nil
  let c9 := env.getD 0 Value.nil
  let c10 := env.getD 1 Value.nil
  do
    let x13 ← (do
      let a0 ← (pure c10)
      Clj.derefM call a0)
    do
      let _ ← (do
        let t ← (pure c10)
        let a0 ← (do
          let a0 ← (do
            let t ← (pure c10)
            (fun r => Clj.getF r "val") t)
          let a0r ← Clj.realize call a0
          liftRun (Clj.dec a0r))
        Clj.volatileReset t a0)
      (do
        let t ← (do
        let a0 ← (pure x13)
        let a0r ← Clj.realize call a0
        liftRun (Clj.isPosV a0r))
        if truthy t then
          pure x11
        else
          do
            let f ← (pure c9)
            let a0 ← (pure x11)
            let a1 ← (pure x12)
            call f [a0, a1]
      )

def fn_146_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let c9 := env.getD 0 Value.nil
  let c10 := env.getD 1 Value.nil
  do
    let f ← (pure c9)
    let a0 ← (pure x14)
    call f [a0]

def fn_146_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c9 := env.getD 0 Value.nil
  let c10 := env.getD 1 Value.nil
  do
    let f ← (pure c9)
    call f []

def fn_146 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_146_m0 call env args
  | 1 => fn_146_m1 call env args
  | 0 => fn_146_m2 call env args
  | _ => .error (.arity "clojure.core$drop$fn$fn" args.length)

def fn_172_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    Clj.newObj "clojure.lang.Volatile" [("val", a0)]

def fn_172 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_172_m0 call env args
  | _ => .error (.arity "clojure.core/volatile!" args.length)

def fn_145_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let c8 := env.getD 0 Value.nil
  do
    let x10 ← (do
      let a0 ← (pure c8)
      fn_172 call [] [a0])
    pure (Value.closure 146 [x9, x10])

def fn_145 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_145_m0 call env args
  | _ => .error (.arity "clojure.core$drop$fn" args.length)

def fn_178_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_178 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_178_m0 call env args
  | _ => .error (.arity "clojure.core/int?" args.length)

def fn_142_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x ← (pure x1)
    Clj.instanceOfM call "clojure.lang.IDrop" x)
    if truthy t then
      do
        let x2 ← ((do
          let t ← (do
          let a0 ← (pure x0)
          let a0r ← Clj.realize call a0
          liftRun (Clj.isPosV a0r))
          if truthy t then
            do
              let t ← (pure x1)
              let a0 ← ((do
                let t ← (do
                let a0 ← (pure x0)
                fn_178 call [] [a0])
                if truthy t then
                  pure x0
                else
                  do
                    let _ ← (pure x0)
                    liftRun (Clj.externalV "unmodeled static call: java.lang.Math/ceil")
              ))
              Clj.jvirt call t "clojure.lang.IDrop" "drop(int)" [a0]
          else
            do
              let a0 ← (pure x1)
              Clj.seqM call a0
        ))
        (do
          let t ← (pure x2)
          if truthy t then
            pure x2
          else
            pure (Value.lst [])
        )
    else
      do
        let x3 ← (pure (Value.closure 143 []))
        do
          let a0 ← (pure (Value.closure 144 [x0, x1, x3]))
          Clj.lazySeq a0
  )

def fn_142_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  pure (Value.closure 145 [x8])

def fn_142 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_142_m0 call env args
  | 1 => fn_142_m1 call env args
  | _ => .error (.arity "clojure.core/drop" args.length)

def fn_154_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    Clj.iterateSeq a0 a1

def fn_154 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_154_m0 call env args
  | _ => .error (.arity "clojure.core/iterate" args.length)

def fn_160_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x3 ← (do
      let a0 ← (pure x0)
      fn_178 call [] [a0])
    (do
      let t ← (pure x3)
      if truthy t then
        do
          let x4 ← (do
            let a0 ← (pure x1)
            fn_178 call [] [a0])
          (do
            let t ← (pure x4)
            if truthy t then
              do
                let a0 ← (pure x2)
                fn_178 call [] [a0]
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

def fn_160_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x7 ← (do
      let a0 ← (pure x5)
      fn_178 call [] [a0])
    (do
      let t ← (pure x7)
      if truthy t then
        do
          let a0 ← (pure x6)
          fn_178 call [] [a0]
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

def fn_160_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x8)
    fn_178 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
    else
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
  )

def fn_160_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 177 []))
    let a1 ← (pure (Value.long 0))
    fn_154 call [] [a0, a1]

def fn_160 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_160_m0 call env args
  | 2 => fn_160_m1 call env args
  | 1 => fn_160_m2 call env args
  | 0 => fn_160_m3 call env args
  | _ => .error (.arity "clojure.core/range" args.length)

def fn_162_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  liftRun (Clj.externalV "unsupported: line 3032: clojure.lang.Repeat/create arity 2 != 1")

def fn_162_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (pure x2)
    Clj.repeatSeq a0

def fn_162 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_162_m0 call env args
  | 1 => fn_162_m1 call env args
  | _ => .error (.arity "clojure.core/repeat" args.length)

def fn_164_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
                  call (Value.closure 163 []) [a0, a1])
                Clj.consM a0 a1
          else
            pure Value.nil
        )
    else
      pure Value.nil
  )

def fn_164 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_164_m0 call env args
  | _ => .error (.arity "clojure.core$take$fn" args.length)

def fn_181_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.Reduced")

def fn_181 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_181_m0 call env args
  | _ => .error (.arity "clojure.core/reduced" args.length)

def fn_176_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
        fn_181 call [] [a0]
  )

def fn_176 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_176_m0 call env args
  | _ => .error (.arity "clojure.core/ensure-reduced" args.length)

def fn_180_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (pure x0)
    if truthy t then
      pure (Value.bool false)
    else
      pure (Value.bool true)
  )

def fn_180 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_180_m0 call env args
  | _ => .error (.arity "clojure.core/not" args.length)

def fn_166_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
      fn_180 call [] [a0])
      if truthy t then
        do
          let a0 ← (pure x11)
          fn_176 call [] [a0]
      else
        pure x11
    )

def fn_166_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  do
    let f ← (pure c5)
    let a0 ← (pure x12)
    call f [a0]

def fn_166_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  do
    let f ← (pure c5)
    call f []

def fn_166 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_166_m0 call env args
  | 1 => fn_166_m1 call env args
  | 0 => fn_166_m2 call env args
  | _ => .error (.arity "clojure.core$take$fn$fn" args.length)

def fn_165_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let c4 := env.getD 0 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c4)
      fn_172 call [] [a0])
    pure (Value.closure 166 [x5, x6])

def fn_165 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_165_m0 call env args
  | _ => .error (.arity "clojure.core$take$fn" args.length)

def fn_163_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 164 [x0, x1]))
    Clj.lazySeq a0

def fn_163_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  pure (Value.closure 165 [x4])

def fn_163 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_163_m0 call env args
  | 1 => fn_163_m1 call env args
  | _ => .error (.arity "clojure.core/take" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.closure 3 []))
        let a1 ← (do
          fn_160 call [] [])
        fn_100 call [] [a0, a1])
      Clj.firstM call a0)
    let a1 ← (do
      let a0 ← (pure (Value.long 5))
      let a1 ← (do
        let a0 ← (pure (Value.closure 3 []))
        let a1 ← (pure (Value.long 0))
        fn_154 call [] [a0, a1])
      fn_163 call [] [a0, a1])
    let a2 ← (do
      let a0 ← (pure (Value.long 3))
      let a1 ← (do
        let a0 ← (pure (Value.kw "x"))
        fn_162 call [] [a0])
      fn_163 call [] [a0, a1])
    let a3 ← (do
      let a0 ← (pure (Value.long 4))
      let a1 ← (do
        let a0 ← (pure (Value.closure 152 []))
        let a1 ← (do
          fn_160 call [] [])
        fn_109 call [] [a0, a1])
      fn_163 call [] [a0, a1])
    let a4 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.closure 114 []))
        let a1 ← (pure (Value.long 1))
        fn_154 call [] [a0, a1])
      let a1 ← (pure (Value.long 10))
      Clj.nthM call a0 a1)
    let a5 ← (do
      let a0 ← (pure (Value.long 3))
      let a1 ← (do
        let a0 ← (pure (Value.long 5))
        let a1 ← (do
          fn_160 call [] [])
        fn_142 call [] [a0, a1])
      fn_163 call [] [a0, a1])
    pure (Value.vec [a0, a1, a2, a3, a4, a5])

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_113_m0 call env args
  | _ => .error (.arity "lazy/infinite" args.length)

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure (Value.long 4))
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.lt a0r a1r)

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_116_m0 call env args
  | _ => .error (.arity "lazy$finite$fn" args.length)

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure (Value.long 4))
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.lt a0r a1r)

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_117_m0 call env args
  | _ => .error (.arity "lazy$finite$fn" args.length)

def fn_179_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_179 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_179_m0 call env args
  | _ => .error (.arity "clojure.core/integer?" args.length)

def fn_152_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_179 call [] [a0])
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

def fn_152 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_152_m0 call env args
  | _ => .error (.arity "clojure.core/even?" args.length)

def fn_159_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      fn_152 call [] [a0])
    fn_180 call [] [a0]

def fn_159 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_159_m0 call env args
  | _ => .error (.arity "clojure.core/odd?" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x2)
    fn_159 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x2)
        let a1 ← (pure x2)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.multiply a0r a1r)
    else
      pure Value.nil
  )

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_118_m0 call env args
  | _ => .error (.arity "lazy$finite$fn" args.length)

def fn_137_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_132 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x7)
                fn_130 call [] [a0])
              let a1 ← (do
                let f ← (pure c6)
                let a0 ← (do
                  let a0 ← (pure x7)
                  fn_131 call [] [a0])
                let a1 ← (pure c5)
                call f [a0, a1])
              fn_129 call [] [a0, a1]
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

def fn_137 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_137_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat$fn" args.length)

def fn_136_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := Value.closure 136 env
  do
    let a0 ← (pure (Value.closure 137 [x4, x5, x6]))
    Clj.lazySeq a0

def fn_136 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_136_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat" args.length)

def fn_138_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_132 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x10)
                fn_130 call [] [a0])
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x10)
                  fn_131 call [] [a0])
                let a1 ← (pure c9)
                call (Value.closure 135 []) [a0, a1])
              fn_129 call [] [a0, a1]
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
                call (Value.closure 135 []) [a0, a1])
              Clj.consM a0 a1
        )
      else
        pure c9
    )

def fn_138 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_138_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_139_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c11 := env.getD 0 Value.nil
  pure c11

def fn_139 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_139_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_140_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_140 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_140_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_135_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let x3 ← (pure (Value.closure 136 []))
    do
      let f ← (pure x3)
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        call (Value.closure 135 []) [a0, a1])
      let a1 ← (pure x2)
      call f [a0, a1]

def fn_135_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 138 [x8, x9]))
    Clj.lazySeq a0

def fn_135_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 139 [x11]))
    Clj.lazySeq a0

def fn_135_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 140 []))
    Clj.lazySeq a0

def fn_135 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_135_m1 call env args
  | 1 => fn_135_m2 call env args
  | 0 => fn_135_m3 call env args
  | _ => if args.length ≥ 2 then fn_135_m0 call env args
    else .error (.arity "clojure.core/concat" args.length)

def fn_148_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let rec fn_148_m0_loop (fuel : Nat) (x3 : Value) (x4 : Value) : M Value :=
    match fuel with
    | 0 => .error .fuel
    | nfuel + 1 =>
        do
          let x5 ← (do
            let a0 ← (pure x4)
            Clj.seqM call a0)
          (do
            let t ← (do
            let x6 ← (pure x5)
            (do
              let t ← (pure x6)
              if truthy t then
                do
                  let f ← (pure x3)
                  let a0 ← (do
                    let a0 ← (pure x5)
                    Clj.firstM call a0)
                  call f [a0]
              else
                pure x6
            ))
            if truthy t then
              do
                let a0 ← (pure x3)
                let a1 ← (do
                  let a0 ← (pure x5)
                  Clj.moreM call a0)
                fn_148_m0_loop nfuel a0 a1
            else
              pure x5
          )
  fn_148_m0_loop 1000000 x3 x4

def fn_148 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_148_m0 call env args
  | _ => .error (.arity "clojure.core$drop_while$step" args.length)

def fn_149_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let f ← (pure c2)
    let a0 ← (pure c0)
    let a1 ← (pure c1)
    call f [a0, a1]

def fn_149 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_149_m0 call env args
  | _ => .error (.arity "clojure.core$drop_while$fn" args.length)

def fn_173_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.volatileReset t a0

def fn_173 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_173_m0 call env args
  | _ => .error (.arity "clojure.core/vreset!" args.length)

def fn_151_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let c7 := env.getD 0 Value.nil
  let c8 := env.getD 1 Value.nil
  let c9 := env.getD 2 Value.nil
  do
    let x12 ← (do
      let a0 ← (pure c9)
      Clj.derefM call a0)
    (do
      let t ← (do
      let x13 ← (pure x12)
      (do
        let t ← (pure x13)
        if truthy t then
          do
            let f ← (pure c7)
            let a0 ← (pure x11)
            call f [a0]
        else
          pure x13
      ))
      if truthy t then
        pure x10
      else
        do
          let _ ← (do
            let a0 ← (pure c9)
            let a1 ← (pure Value.nil)
            fn_173 call [] [a0, a1])
          do
            let f ← (pure c8)
            let a0 ← (pure x10)
            let a1 ← (pure x11)
            call f [a0, a1]
    )

def fn_151_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let c7 := env.getD 0 Value.nil
  let c8 := env.getD 1 Value.nil
  let c9 := env.getD 2 Value.nil
  do
    let f ← (pure c8)
    let a0 ← (pure x14)
    call f [a0]

def fn_151_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c7 := env.getD 0 Value.nil
  let c8 := env.getD 1 Value.nil
  let c9 := env.getD 2 Value.nil
  do
    let f ← (pure c8)
    call f []

def fn_151 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_151_m0 call env args
  | 1 => fn_151_m1 call env args
  | 0 => fn_151_m2 call env args
  | _ => .error (.arity "clojure.core$drop_while$fn$fn" args.length)

def fn_150_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let c7 := env.getD 0 Value.nil
  do
    let x9 ← (do
      let a0 ← (pure (Value.bool true))
      fn_172 call [] [a0])
    pure (Value.closure 151 [c7, x8, x9])

def fn_150 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_150_m0 call env args
  | _ => .error (.arity "clojure.core$drop_while$fn" args.length)

def fn_147_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (pure (Value.closure 148 []))
    do
      let a0 ← (pure (Value.closure 149 [x0, x1, x2]))
      Clj.lazySeq a0

def fn_147_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  pure (Value.closure 150 [x7])

def fn_147 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_147_m0 call env args
  | 1 => fn_147_m1 call env args
  | _ => .error (.arity "clojure.core/drop-while" args.length)

def fn_156_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (pure c1)
      Clj.seqM call a0)
    (do
      let t ← (pure x2)
      if truthy t then
        do
          let x3 ← (pure x2)
          (do
            let t ← (do
            let a0 ← (pure x3)
            fn_132 call [] [a0])
            if truthy t then
              do
                let x4 ← (do
                  let a0 ← (pure x3)
                  fn_130 call [] [a0])
                let x5 ← (do
                  let a0 ← (pure x4)
                  Clj.countM call a0)
                let x6 ← (do
                  let a0 ← (pure x5)
                  fn_128 call [] [a0])
                do
                  let _ ← (do
                    let x7 ← (do
                      let a0 ← (pure x5)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.longCastV a0r))
                    do
                      let x8 ← (pure (Value.long 0))
                      let rec loop_156_2 (fuel : Nat) (x8 : Value) : M Value :=
                        match fuel with
                        | 0 => .error .fuel
                        | nfuel + 1 =>
                            (do
                              let t ← (do
                              let a0 ← (pure x8)
                              let a1 ← (pure x7)
                              let a0r ← Clj.realize call a0
                              let a1r ← Clj.realize call a1
                              liftRun (Clj.lt a0r a1r))
                              if truthy t then
                                do
                                  let _ ← (do
                                    let x9 ← (do
                                      let f ← (pure c0)
                                      let a0 ← (do
                                        let t ← (pure x4)
                                        let a0 ← (pure x8)
                                        Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                                      call f [a0])
                                    (do
                                      let t ← (do
                                      let a0 ← (pure x9)
                                      let a1 ← (pure Value.nil)
                                      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
                                      if truthy t then
                                        pure Value.nil
                                      else
                                        do
                                          let a0 ← (pure x6)
                                          let a1 ← (pure x9)
                                          fn_127 call [] [a0, a1]
                                    ))
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x8)
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.uncheckedIncV a0r))
                                    loop_156_2 nfuel a0
                              else
                                pure Value.nil
                            )
                      loop_156_2 1000000 x8)
                  do
                    let a0 ← (do
                      let a0 ← (pure x6)
                      fn_126 call [] [a0])
                    let a1 ← (do
                      let a0 ← (pure c0)
                      let a1 ← (do
                        let a0 ← (pure x3)
                        fn_131 call [] [a0])
                      call (Value.closure 155 []) [a0, a1])
                    fn_129 call [] [a0, a1]
            else
              do
                let x10 ← (do
                  let f ← (pure c0)
                  let a0 ← (do
                    let a0 ← (pure x3)
                    Clj.firstM call a0)
                  call f [a0])
                (do
                  let t ← (do
                  let a0 ← (pure x10)
                  let a1 ← (pure Value.nil)
                  (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
                  if truthy t then
                    do
                      let a0 ← (pure c0)
                      let a1 ← (do
                        let a0 ← (pure x3)
                        Clj.moreM call a0)
                      call (Value.closure 155 []) [a0, a1]
                  else
                    do
                      let a0 ← (pure x10)
                      let a1 ← (do
                        let a0 ← (pure c0)
                        let a1 ← (do
                          let a0 ← (pure x3)
                          Clj.moreM call a0)
                        call (Value.closure 155 []) [a0, a1])
                      Clj.consM a0 a1
                )
          )
      else
        pure Value.nil
    )

def fn_156 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_156_m0 call env args
  | _ => .error (.arity "clojure.core$keep$fn" args.length)

def fn_158_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let c11 := env.getD 0 Value.nil
  let c12 := env.getD 1 Value.nil
  do
    let x15 ← (do
      let f ← (pure c11)
      let a0 ← (pure x14)
      call f [a0])
    (do
      let t ← (do
      let a0 ← (pure x15)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure x13
      else
        do
          let f ← (pure c12)
          let a0 ← (pure x13)
          let a1 ← (pure x15)
          call f [a0, a1]
    )

def fn_158_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  let c11 := env.getD 0 Value.nil
  let c12 := env.getD 1 Value.nil
  do
    let f ← (pure c12)
    let a0 ← (pure x16)
    call f [a0]

def fn_158_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c11 := env.getD 0 Value.nil
  let c12 := env.getD 1 Value.nil
  do
    let f ← (pure c12)
    call f []

def fn_158 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_158_m0 call env args
  | 1 => fn_158_m1 call env args
  | 0 => fn_158_m2 call env args
  | _ => .error (.arity "clojure.core$keep$fn$fn" args.length)

def fn_157_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let c11 := env.getD 0 Value.nil
  pure (Value.closure 158 [c11, x12])

def fn_157 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_157_m0 call env args
  | _ => .error (.arity "clojure.core$keep$fn" args.length)

def fn_155_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 156 [x0, x1]))
    Clj.lazySeq a0

def fn_155_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  pure (Value.closure 157 [x11])

def fn_155 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_155_m0 call env args
  | 1 => fn_155_m1 call env args
  | _ => .error (.arity "clojure.core/keep" args.length)

def fn_175_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  let x3 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure c0)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      let a3 ← (pure x3)
      let a3r ← Clj.realizeColl call a3
      Clj.applyV call a0 [a1, a2] a3r)
    fn_180 call [] [a0]

def fn_175_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let f ← (pure c0)
      let a0 ← (pure x4)
      let a1 ← (pure x5)
      call f [a0, a1])
    fn_180 call [] [a0]

def fn_175_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let f ← (pure c0)
      let a0 ← (pure x6)
      call f [a0])
    fn_180 call [] [a0]

def fn_175_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let f ← (pure c0)
      call f [])
    fn_180 call [] [a0]

def fn_175 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_175_m1 call env args
  | 1 => fn_175_m2 call env args
  | 0 => fn_175_m3 call env args
  | _ => if args.length ≥ 2 then fn_175_m0 call env args
    else .error (.arity "clojure.core$complement$fn" args.length)

def fn_174_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure (Value.closure 175 [x0])

def fn_174 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_174_m0 call env args
  | _ => .error (.arity "clojure.core/complement" args.length)

def fn_161_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      fn_174 call [] [a0])
    let a1 ← (pure x1)
    fn_109 call [] [a0, a1]

def fn_161_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x2)
      fn_174 call [] [a0])
    fn_109 call [] [a0]

def fn_161 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_161_m0 call env args
  | 1 => fn_161_m1 call env args
  | _ => .error (.arity "clojure.core/remove" args.length)

def fn_168_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (pure c1)
      Clj.seqM call a0)
    (do
      let t ← (pure x2)
      if truthy t then
        do
          let x3 ← (pure x2)
          (do
            let t ← (do
            let f ← (pure c0)
            let a0 ← (do
              let a0 ← (pure x3)
              Clj.firstM call a0)
            call f [a0])
            if truthy t then
              do
                let a0 ← (do
                  let a0 ← (pure x3)
                  Clj.firstM call a0)
                let a1 ← (do
                  let a0 ← (pure c0)
                  let a1 ← (do
                    let a0 ← (pure x3)
                    Clj.moreM call a0)
                  call (Value.closure 167 []) [a0, a1])
                Clj.consM a0 a1
            else
              pure Value.nil
          )
      else
        pure Value.nil
    )

def fn_168 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_168_m0 call env args
  | _ => .error (.arity "clojure.core$take_while$fn" args.length)

def fn_170_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let c4 := env.getD 0 Value.nil
  let c5 := env.getD 1 Value.nil
  (do
    let t ← (do
    let f ← (pure c4)
    let a0 ← (pure x7)
    call f [a0])
    if truthy t then
      do
        let f ← (pure c5)
        let a0 ← (pure x6)
        let a1 ← (pure x7)
        call f [a0, a1]
    else
      do
        let a0 ← (pure x6)
        fn_181 call [] [a0]
  )

def fn_170_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let c4 := env.getD 0 Value.nil
  let c5 := env.getD 1 Value.nil
  do
    let f ← (pure c5)
    let a0 ← (pure x8)
    call f [a0]

def fn_170_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c4 := env.getD 0 Value.nil
  let c5 := env.getD 1 Value.nil
  do
    let f ← (pure c5)
    call f []

def fn_170 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_170_m0 call env args
  | 1 => fn_170_m1 call env args
  | 0 => fn_170_m2 call env args
  | _ => .error (.arity "clojure.core$take_while$fn$fn" args.length)

def fn_169_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let c4 := env.getD 0 Value.nil
  pure (Value.closure 170 [c4, x5])

def fn_169 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_169_m0 call env args
  | _ => .error (.arity "clojure.core$take_while$fn" args.length)

def fn_167_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 168 [x0, x1]))
    Clj.lazySeq a0

def fn_167_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  pure (Value.closure 169 [x4])

def fn_167 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_167_m0 call env args
  | 1 => fn_167_m1 call env args
  | _ => .error (.arity "clojure.core/take-while" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 3 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        let a2 ← (pure (Value.long 3))
        pure (Value.vec [a0, a1, a2]))
      fn_100 call [] [a0, a1])
    let a1 ← (do
      let a0 ← (pure (Value.closure 159 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 10))
        fn_160 call [] [a0])
      fn_109 call [] [a0, a1])
    let a2 ← (do
      let a0 ← (pure (Value.closure 159 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 6))
        fn_160 call [] [a0])
      fn_161 call [] [a0, a1])
    let a3 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        pure (Value.vec [a0, a1]))
      let a1 ← (do
        let a0 ← (pure (Value.long 3))
        pure (Value.lst [a0]))
      let a2 ← (do
        let a0 ← (pure (Value.long 4))
        pure (Value.vec [a0]))
      fn_135 call [] [a0, a1, a2])
    let a4 ← (do
      let a0 ← (pure (Value.closure 116 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 10))
        fn_160 call [] [a0])
      fn_167 call [] [a0, a1])
    let a5 ← (do
      let a0 ← (pure (Value.closure 117 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 7))
        fn_160 call [] [a0])
      fn_147 call [] [a0, a1])
    let a6 ← (do
      let a0 ← (pure (Value.closure 0 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        let a2 ← (pure (Value.long 3))
        pure (Value.vec [a0, a1, a2]))
      let a2 ← (do
        let a0 ← (pure (Value.long 10))
        let a1 ← (pure (Value.long 20))
        let a2 ← (pure (Value.long 30))
        pure (Value.vec [a0, a1, a2]))
      fn_100 call [] [a0, a1, a2])
    let a7 ← (do
      let a0 ← (pure (Value.closure 118 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 6))
        fn_160 call [] [a0])
      fn_155 call [] [a0, a1])
    pure (Value.vec [a0, a1, a2, a3, a4, a5, a6, a7])

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_115_m0 call env args
  | _ => .error (.arity "lazy/finite" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let _ ← (do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.closure 3 []))
      Clj.swapV call a0 a1 [] 1000)
    pure x2

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_120_m0 call env args
  | _ => .error (.arity "lazy$laziness$fn" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.atomV a0)
    let x1 ← (do
      let a0 ← (pure (Value.closure 120 [x0]))
      let a1 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        let a2 ← (pure (Value.long 3))
        let a3 ← (pure (Value.long 4))
        let a4 ← (pure (Value.long 5))
        pure (Value.lst [a0, a1, a2, a3, a4]))
      fn_100 call [] [a0, a1])
    do
      let a0 ← (do
        let a0 ← (pure x1)
        Clj.firstM call a0)
      let a1 ← (do
        let a0 ← (pure x0)
        Clj.derefM call a0)
      pure (Value.vec [a0, a1])

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_119_m0 call env args
  | _ => .error (.arity "lazy/laziness" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.closure 3 []))
        let a1 ← (do
          let a0 ← (pure (Value.long 1))
          let a1 ← (pure (Value.long 2))
          pure (Value.vec [a0, a1]))
        fn_100 call [] [a0, a1])
      let a1 ← (do
        let a0 ← (pure (Value.long 2))
        let a1 ← (pure (Value.long 3))
        pure (Value.vec [a0, a1]))
      Clj.equivM call a0 a1)
    let a1 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure (Value.closure 3 []))
          let a1 ← (do
            let a0 ← (pure (Value.long 1))
            pure (Value.vec [a0]))
          fn_100 call [] [a0, a1])
        pure (Value.vec [a0]))
      let a1 ← (do
        let a0 ← (do
          let a0 ← (pure (Value.long 2))
          pure (Value.vec [a0]))
        pure (Value.vec [a0]))
      Clj.equivM call a0 a1)
    let a2 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 2))
        let a1 ← (do
          fn_160 call [] [])
        fn_163 call [] [a0, a1])
      let a1 ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (pure (Value.long 1))
        pure (Value.lst [a0, a1]))
      Clj.equivM call a0 a1)
    pure (Value.vec [a0, a1, a2])

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_121_m0 call env args
  | _ => .error (.arity "lazy/equality" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let _ ← (do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.closure 3 []))
      Clj.swapV call a0 a1 [] 1000)
    pure x2

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_123_m0 call env args
  | _ => .error (.arity "lazy$realized_once$fn" args.length)

def fn_141_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let rec fn_141_m0_loop (fuel : Nat) (x0 : Value) (x1 : Value) : M Value :=
    match fuel with
    | 0 => .error .fuel
    | nfuel + 1 =>
        (do
          let t ← (do
          let x2 ← (do
            let a0 ← (pure x1)
            Clj.seqM call a0)
          (do
            let t ← (pure x2)
            if truthy t then
              do
                let a0 ← (pure x0)
                let a0r ← Clj.realize call a0
                liftRun (Clj.isPosV a0r)
            else
              pure x2
          ))
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x0)
                let a0r ← Clj.realize call a0
                liftRun (Clj.dec a0r))
              let a1 ← (do
                let a0 ← (pure x1)
                Clj.nextM call a0)
              fn_141_m0_loop nfuel a0 a1
          else
            pure Value.nil
        )
  fn_141_m0_loop 1000000 x0 x1

def fn_141_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let rec fn_141_m1_loop (fuel : Nat) (x3 : Value) : M Value :=
    match fuel with
    | 0 => .error .fuel
    | nfuel + 1 =>
        do
          let x4 ← (do
            let a0 ← (pure x3)
            Clj.seqM call a0)
          (do
            let t ← (pure x4)
            if truthy t then
              do
                let x5 ← (pure x4)
                do
                  let a0 ← (do
                    let a0 ← (pure x5)
                    Clj.nextM call a0)
                  fn_141_m1_loop nfuel a0
            else
              pure Value.nil
          )
  fn_141_m1_loop 1000000 x3

def fn_141 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_141_m0 call env args
  | 1 => fn_141_m1 call env args
  | _ => .error (.arity "clojure.core/dorun" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.atomV a0)
    let x1 ← (do
      let a0 ← (pure (Value.closure 123 [x0]))
      let a1 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        let a2 ← (pure (Value.long 3))
        pure (Value.lst [a0, a1, a2]))
      fn_100 call [] [a0, a1])
    do
      let _ ← (do
        let a0 ← (pure x1)
        fn_141 call [] [a0])
      let _ ← (do
        let a0 ← (pure x1)
        fn_141 call [] [a0])
      do
        let a0 ← (pure x0)
        Clj.derefM call a0

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_122_m0 call env args
  | _ => .error (.arity "lazy/realized-once" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      Clj.newObj "java.lang.Object" [])
    let x1 ← (do
      let a0 ← (pure (Value.closure 3 []))
      let a1 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        pure (Value.lst [a0, a1]))
      fn_100 call [] [a0, a1])
    do
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x0)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      let a1 ← (do
        let a0 ← (pure x0)
        let a1 ← (do
          Clj.newObj "java.lang.Object" [])
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      let a2 ← (do
        let a0 ← (pure x1)
        let a1 ← (pure x1)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      let a3 ← (do
        let a0 ← (pure Value.nil)
        let a1 ← (pure Value.nil)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      pure (Value.vec [a0, a1, a2, a3])

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_124_m0 call env args
  | _ => .error (.arity "lazy/identity-of-objects" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 1))
      fn_172 call [] [a0])
    do
      let _ ← (do
        let t ← (pure x0)
        let a0 ← (do
          let a0 ← (do
            let t ← (pure x0)
            (fun r => Clj.getF r "val") t)
          let a0r ← Clj.realize call a0
          liftRun (Clj.inc a0r))
        Clj.volatileReset t a0)
      let _ ← (do
        let a0 ← (pure x0)
        let a1 ← (do
          let a0 ← (pure (Value.long 10))
          let a1 ← (do
            let a0 ← (pure x0)
            Clj.derefM call a0)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.multiply a0r a1r))
        fn_173 call [] [a0, a1])
      do
        let a0 ← (pure x0)
        Clj.derefM call a0

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_125_m0 call env args
  | _ => .error (.arity "lazy/volatiles" args.length)

def fn_134_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    let a0 ← (pure x2)
    let a1 ← (pure x3)
    call f [a0, a1]

def fn_134_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c1)
    let a0 ← (pure x4)
    call f [a0]

def fn_134_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    call f []

def fn_134 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_134_m0 call env args
  | 1 => fn_134_m1 call env args
  | 0 => fn_134_m2 call env args
  | _ => .error (.arity "clojure.core$completing$fn" args.length)

def fn_133_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  pure (Value.closure 134 [x0, x1])

def fn_133_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let a0 ← (pure x5)
    let a1 ← (pure (Value.closure 153 []))
    call (Value.closure 133 []) [a0, a1]

def fn_133 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_133_m0 call env args
  | 1 => fn_133_m1 call env args
  | _ => .error (.arity "clojure.core/completing" args.length)

def fn_153_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure x0

def fn_153 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_153_m0 call env args
  | _ => .error (.arity "clojure.core/identity" args.length)

def fn_171_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          call (Value.closure 190 []) [a0, a1, a2]
    ))
    do
      let f ← (pure x4)
      let a0 ← (pure x5)
      call f [a0]

def fn_171_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
    call (Value.closure 171 []) [a0, a1, a2, a3]

def fn_171 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_171_m0 call env args
  | 3 => fn_171_m1 call env args
  | _ => .error (.arity "clojure.core/transduce" args.length)

def fn_177_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.inc a0r)

def fn_177 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_177_m0 call env args
  | _ => .error (.arity "clojure.core/inc'" args.length)

def fn_182_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
        fn_133 call [] [a0])
      let a2 ← (pure x4)
      let a3 ← (pure x1)
      fn_171 call [] [a0, a1, a2, a3]

def fn_182 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_182_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.reduce" args.length)

def fn_183_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_183 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_183_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.iterator" args.length)

def fn_184_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.util.Date" "getTime()" []

def fn_184 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_184_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_185_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.time.Instant" "toEpochMilli()" []

def fn_185 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_185_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_186_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_186 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_186_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_188_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_188 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_188_m0 call env args
  | _ => .error (.arity "clojure.core$fn$fn" args.length)

def fn_187_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 188 [x4]))
    let a1 ← (pure x5)
    let a2 ← (pure x3)
    Clj.reduceM call a0 a1 a2

def fn_187 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_187_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_189_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  let x10 := args.getD 2 Value.nil
  do
    let t ← (pure x8)
    let a0 ← (pure x9)
    let a1 ← (pure x10)
    Clj.jvirt call t "clojure.lang.IKVReduce" "kvreduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_189 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_189_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

/-- `clojure.core.protocols/coll-reduce`: protocol `clojure.core.protocols/CollReduce`'s method, dispatched on its first argument. -/
def fn_190 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core.protocols/CollReduce" "clojure.core.protocols.CollReduce" "coll_reduce" [] args

/-- `clojure.core.protocols/kv-reduce`: protocol `clojure.core.protocols/IKVReduce`'s method, dispatched on its first argument. -/
def fn_191 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core.protocols/IKVReduce" "clojure.core.protocols.IKVReduce" "kv_reduce" [("nil", Value.closure 186 []), ("java.lang.Object", Value.closure 187 []), ("clojure.lang.IKVReduce", Value.closure 189 [])] args

/-- `clojure.core/inst-ms*`: protocol `clojure.core/Inst`'s method, dispatched on its first argument. -/
def fn_192 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core/Inst" "clojure.core.Inst" "inst_ms_STAR_" [("java.util.Date", Value.closure 184 []), ("java.time.Instant", Value.closure 185 [])] args

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 102 => some (fn_102 call env args)
  | 101 => some (fn_101 call env args)
  | 103 => some (fn_103 call env args)
  | 104 => some (fn_104 call env args)
  | 105 => some (fn_105 call env args)
  | 126 => some (fn_126 call env args)
  | 127 => some (fn_127 call env args)
  | 128 => some (fn_128 call env args)
  | 129 => some (fn_129 call env args)
  | 130 => some (fn_130 call env args)
  | 131 => some (fn_131 call env args)
  | 132 => some (fn_132 call env args)
  | 106 => some (fn_106 call env args)
  | 108 => some (fn_108 call env args)
  | 107 => some (fn_107 call env args)
  | 100 => some (fn_100 call env args)
  | 110 => some (fn_110 call env args)
  | 112 => some (fn_112 call env args)
  | 111 => some (fn_111 call env args)
  | 109 => some (fn_109 call env args)
  | 114 => some (fn_114 call env args)
  | 143 => some (fn_143 call env args)
  | 144 => some (fn_144 call env args)
  | 146 => some (fn_146 call env args)
  | 172 => some (fn_172 call env args)
  | 145 => some (fn_145 call env args)
  | 178 => some (fn_178 call env args)
  | 142 => some (fn_142 call env args)
  | 154 => some (fn_154 call env args)
  | 160 => some (fn_160 call env args)
  | 162 => some (fn_162 call env args)
  | 164 => some (fn_164 call env args)
  | 181 => some (fn_181 call env args)
  | 176 => some (fn_176 call env args)
  | 180 => some (fn_180 call env args)
  | 166 => some (fn_166 call env args)
  | 165 => some (fn_165 call env args)
  | 163 => some (fn_163 call env args)
  | 113 => some (fn_113 call env args)
  | 116 => some (fn_116 call env args)
  | 117 => some (fn_117 call env args)
  | 179 => some (fn_179 call env args)
  | 152 => some (fn_152 call env args)
  | 159 => some (fn_159 call env args)
  | 118 => some (fn_118 call env args)
  | 137 => some (fn_137 call env args)
  | 136 => some (fn_136 call env args)
  | 138 => some (fn_138 call env args)
  | 139 => some (fn_139 call env args)
  | 140 => some (fn_140 call env args)
  | 135 => some (fn_135 call env args)
  | 148 => some (fn_148 call env args)
  | 149 => some (fn_149 call env args)
  | 173 => some (fn_173 call env args)
  | 151 => some (fn_151 call env args)
  | 150 => some (fn_150 call env args)
  | 147 => some (fn_147 call env args)
  | 156 => some (fn_156 call env args)
  | 158 => some (fn_158 call env args)
  | 157 => some (fn_157 call env args)
  | 155 => some (fn_155 call env args)
  | 175 => some (fn_175 call env args)
  | 174 => some (fn_174 call env args)
  | 161 => some (fn_161 call env args)
  | 168 => some (fn_168 call env args)
  | 170 => some (fn_170 call env args)
  | 169 => some (fn_169 call env args)
  | 167 => some (fn_167 call env args)
  | 115 => some (fn_115 call env args)
  | 120 => some (fn_120 call env args)
  | 119 => some (fn_119 call env args)
  | 121 => some (fn_121 call env args)
  | 123 => some (fn_123 call env args)
  | 141 => some (fn_141 call env args)
  | 122 => some (fn_122 call env args)
  | 124 => some (fn_124 call env args)
  | 125 => some (fn_125 call env args)
  | 134 => some (fn_134 call env args)
  | 133 => some (fn_133 call env args)
  | 153 => some (fn_153 call env args)
  | 171 => some (fn_171 call env args)
  | 177 => some (fn_177 call env args)
  | 182 => some (fn_182 call env args)
  | 183 => some (fn_183 call env args)
  | 184 => some (fn_184 call env args)
  | 185 => some (fn_185 call env args)
  | 186 => some (fn_186 call env args)
  | 188 => some (fn_188 call env args)
  | 187 => some (fn_187 call env args)
  | 189 => some (fn_189 call env args)
  | 190 => some (fn_190 call env args)
  | 191 => some (fn_191 call env args)
  | 192 => some (fn_192 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | "clojure.core.Eduction", "iterator", 0 => some 183
  | "clojure.core.Eduction", "reduce", 2 => some 182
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

def defNames : List (String × Nat) := [("clojure.core.protocols/coll-reduce", 190), ("clojure.core.protocols/kv-reduce", 191), ("clojure.core/chunk", 126), ("clojure.core/chunk-append", 127), ("clojure.core/chunk-buffer", 128), ("clojure.core/chunk-cons", 129), ("clojure.core/chunk-first", 130), ("clojure.core/chunk-rest", 131), ("clojure.core/chunked-seq?", 132), ("clojure.core/complement", 174), ("clojure.core/completing", 133), ("clojure.core/concat", 135), ("clojure.core/dorun", 141), ("clojure.core/drop", 142), ("clojure.core/drop-while", 147), ("clojure.core/ensure-reduced", 176), ("clojure.core/even?", 152), ("clojure.core/filter", 109), ("clojure.core/identity", 153), ("clojure.core/inc'", 177), ("clojure.core/inst-ms*", 192), ("clojure.core/int?", 178), ("clojure.core/integer?", 179), ("clojure.core/iterate", 154), ("clojure.core/keep", 155), ("clojure.core/map", 100), ("clojure.core/not", 180), ("clojure.core/odd?", 159), ("clojure.core/range", 160), ("clojure.core/reduced", 181), ("clojure.core/remove", 161), ("clojure.core/repeat", 162), ("clojure.core/take", 163), ("clojure.core/take-while", 167), ("clojure.core/transduce", 171), ("clojure.core/volatile!", 172), ("clojure.core/vreset!", 173), ("lazy/equality", 121), ("lazy/finite", 115), ("lazy/identity-of-objects", 124), ("lazy/infinite", 113), ("lazy/laziness", 119), ("lazy/realized-once", 122), ("lazy/volatiles", 125)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenLazy
