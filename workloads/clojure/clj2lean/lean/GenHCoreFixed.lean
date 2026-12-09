import Clj

set_option linter.unusedVariables false

namespace GenHCoreFixed

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | "clojure.core.Eduction" => some ["clojure.lang.IType", "java.lang.Iterable", "clojure.lang.IReduceInit", "clojure.lang.Sequential", "java.lang.Object"]
  | "jepsen.history.core.Chunked" => some ["clojure.lang.IType", "jepsen.history.core.Chunkable", "clojure.lang.IReduceInit", "java.lang.Object"]
  | "jepsen.history.core.SoftChunkedVector" => some ["clojure.lang.IType", "clojure.lang.Associative", "clojure.lang.IPersistentCollection", "clojure.lang.ILookup", "clojure.lang.Seqable", "jepsen.history.core.Chunkable", "clojure.lang.IReduce", "clojure.lang.IReduceInit", "java.util.concurrent.Callable", "potemkin.types.PotemkinType", "java.lang.Runnable", "clojure.lang.Reversible", "clojure.lang.IFn", "clojure.lang.IHashEq", "clojure.lang.Counted", "clojure.lang.Sequential", "clojure.lang.IPersistentVector", "clojure.lang.IPersistentStack", "clojure.lang.Indexed", "java.lang.Iterable", "java.lang.Object"]
  | "jepsen.history.core.SoftVector" => some ["clojure.lang.IType", "clojure.lang.Associative", "clojure.lang.IPersistentCollection", "clojure.lang.ILookup", "clojure.lang.Seqable", "jepsen.history.core.Chunkable", "clojure.lang.IReduce", "clojure.lang.IReduceInit", "java.util.concurrent.Callable", "potemkin.types.PotemkinType", "java.lang.Runnable", "clojure.lang.Reversible", "clojure.lang.IFn", "clojure.lang.IHashEq", "clojure.lang.Counted", "clojure.lang.Sequential", "clojure.lang.IPersistentVector", "clojure.lang.IPersistentStack", "clojure.lang.Indexed", "java.lang.Object"]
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

def fn_152_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure (Value.long 10))
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.multiply a0r a1r)

def fn_152 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_152_m0 call env args
  | _ => .error (.arity "hcore$sv$fn" args.length)

def fn_157_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let x3 ← (do
      let a0 ← (pure x1)
      Clj.arrayOfM call "java.lang.Object" Value.nil a0)
    do
      let _ ← (do
        let x4 ← (pure (Value.long 0))
        let rec loop_157_0 (fuel : Nat) (x4 : Value) : M Value :=
          match fuel with
          | 0 => .error .fuel
          | nfuel + 1 =>
              (do
                let t ← (do
                let a0 ← (pure x4)
                let a1 ← (pure x1)
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.lt a0r a1r))
                if truthy t then
                  do
                    let _ ← (do
                      let a0 ← (pure x3)
                      let a1 ← (do
                        let a0 ← (pure x4)
                        let a0r ← Clj.realize call a0
                        liftRun (Clj.intCastV a0r))
                      let a2 ← (do
                        let a0 ← (pure Value.nil)
                        Clj.newObj "java.lang.ref.SoftReference" [("referent", a0)])
                      Clj.asetM a0 a1 a2)
                    do
                      let a0 ← (do
                        let a0 ← (pure x4)
                        let a0r ← Clj.realize call a0
                        liftRun (Clj.inc a0r))
                      loop_157_0 nfuel a0
                else
                  pure Value.nil
              )
        loop_157_0 1000000 x4)
      do
        let a0 ← (pure x0)
        let a1 ← (pure x2)
        let a2 ← (pure x3)
        Clj.newTypeObj "jepsen.history.core.SoftVector" [("name", a0), ("load-nth", a1), ("refs", a2)]

def fn_157_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  do
    let a0 ← (pure Value.nil)
    let a1 ← (pure x5)
    let a2 ← (pure x6)
    call (Value.closure 157 []) [a0, a1, a2]

def fn_157 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_157_m0 call env args
  | 2 => fn_157_m1 call env args
  | _ => .error (.arity "jepsen.history.core/soft-vector" args.length)

def fn_151_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.long 5))
    let a1 ← (pure (Value.closure 152 []))
    fn_157 call [] [a0, a1]

def fn_151 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_151_m0 call env args
  | _ => .error (.arity "hcore/sv" args.length)

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_151 call [] [])
    Clj.countM call a0

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_100_m0 call env args
  | _ => .error (.arity "hcore/sv-count" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_151 call [] [])
    let a1 ← (pure (Value.long 3))
    Clj.nthM call a0 a1

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_101_m0 call env args
  | _ => .error (.arity "hcore/sv-nth" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_151 call [] [])
    let a1 ← (pure (Value.long 7))
    let a2 ← (pure (Value.kw "none"))
    Clj.nthOrM call a0 a1 a2

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.arity "hcore/sv-nth-default" args.length)

def fn_148_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := Value.closure 148 env
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IPersistentVector" x

def fn_148 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_148_m0 call env args
  | _ => .error (.arity "clojure.core/vector?" args.length)

def fn_147_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_148 call [] [a0])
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

def fn_147 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_147_m0 call env args
  | _ => .error (.arity "clojure.core/vec" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        fn_151 call [] [])
      Clj.seqM call a0)
    fn_147 call [] [a0]

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_103_m0 call env args
  | _ => .error (.arity "hcore/sv-seq" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_151 call [] [])
    let a1 ← (pure (Value.long 2))
    Clj.getM call a0 a1

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_104_m0 call env args
  | _ => .error (.arity "hcore/sv-get" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let f ← (do
      fn_151 call [] [])
    let a0 ← (pure (Value.long 4))
    call f [a0]

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.arity "hcore/sv-invoke" args.length)

def fn_131_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IPersistentCollection" x

def fn_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_131_m0 call env args
  | _ => .error (.arity "clojure.core/coll?" args.length)

def fn_134_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.Counted" x

def fn_134 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_134_m0 call env args
  | _ => .error (.arity "clojure.core/counted?" args.length)

def fn_144_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.Sequential" x

def fn_144 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_144_m0 call env args
  | _ => .error (.arity "clojure.core/sequential?" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        fn_151 call [] [])
      fn_148 call [] [a0])
    let a1 ← (do
      let a0 ← (do
        fn_151 call [] [])
      fn_144 call [] [a0])
    let a2 ← (do
      let a0 ← (do
        fn_151 call [] [])
      fn_134 call [] [a0])
    let a3 ← (do
      let a0 ← (do
        fn_151 call [] [])
      fn_131 call [] [a0])
    pure (Value.vec [a0, a1, a2, a3])

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_106_m0 call env args
  | _ => .error (.arity "hcore/sv-vector?" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (pure (Value.long 0))
      let a1 ← (pure (Value.long 10))
      let a2 ← (pure (Value.long 20))
      let a3 ← (pure (Value.long 30))
      let a4 ← (pure (Value.long 40))
      pure (Value.vec [a0, a1, a2, a3, a4]))
    let a1 ← (do
      fn_151 call [] [])
    Clj.equivM call a0 a1

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.arity "hcore/sv-eq" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_151 call [] [])
    Clj.peekM call a0

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_108_m0 call env args
  | _ => .error (.arity "hcore/sv-peek" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      fn_151 call [] [])
    do
      let a0 ← (pure x0)
      let a1 ← (do
        let a0 ← (pure x0)
        call (Value.closure 328 []) [a0])
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_109_m0 call env args
  | _ => .error (.arity "hcore/sv-chunks" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let _ ← (do
      let a0 ← (pure c0)
      let a1 ← (pure (Value.closure 3 []))
      Clj.swapV call a0 a1 [] 1000)
    pure x2

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_111_m0 call env args
  | _ => .error (.arity "hcore$sv_loads_once$fn" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 0))
      Clj.atomV a0)
    let x1 ← (do
      let a0 ← (pure (Value.long 3))
      let a1 ← (pure (Value.closure 111 [x0]))
      fn_157 call [] [a0, a1])
    do
      let _ ← (do
        let a0 ← (pure x1)
        let a1 ← (pure (Value.long 1))
        Clj.nthM call a0 a1)
      let _ ← (do
        let a0 ← (pure x1)
        let a1 ← (pure (Value.long 1))
        Clj.nthM call a0 a1)
      let _ ← (do
        let a0 ← (pure x1)
        let a1 ← (pure (Value.long 2))
        Clj.nthM call a0 a1)
      do
        let a0 ← (pure x0)
        Clj.derefM call a0

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_110_m0 call env args
  | _ => .error (.arity "hcore/sv-loads-once" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (do
      fn_151 call [] [])
    Clj.reduce2M call a0 a1

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_112_m0 call env args
  | _ => .error (.arity "hcore/sv-reduce" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 100))
    let a2 ← (do
      fn_151 call [] [])
    Clj.reduceM call a0 a1 a2

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_113_m0 call env args
  | _ => .error (.arity "hcore/sv-reduce-init" args.length)

def fn_137_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (pure x5)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.conjV a0r a1r)

def fn_137_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let a0 ← (pure x6)
    let a0r ← Clj.realize call a0
    liftRun (Clj.persistentV a0r)

def fn_137 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_137_m0 call env args
  | 1 => fn_137_m1 call env args
  | _ => .error (.arity "clojure.core$into$rf" args.length)

def fn_145_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          call (Value.closure 325 []) [a0, a1, a2]
    ))
    do
      let f ← (pure x4)
      let a0 ← (pure x5)
      call f [a0]

def fn_145_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
    call (Value.closure 145 []) [a0, a1, a2, a3]

def fn_145 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_145_m0 call env args
  | 3 => fn_145_m1 call env args
  | _ => .error (.arity "clojure.core/transduce" args.length)

def fn_136_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IEditableCollection" x)
    if truthy t then
      do
        let x3 ← (pure (Value.closure 137 []))
        do
          let a0 ← (pure x1)
          let a1 ← (pure x3)
          let a2 ← (do
            let a0 ← (pure x0)
            let a0r ← Clj.realize call a0
            liftRun (Clj.transientV a0r))
          let a3 ← (pure x2)
          fn_145 call [] [a0, a1, a2, a3]
    else
      do
        let a0 ← (pure x1)
        let a1 ← (pure (Value.closure 15 []))
        let a2 ← (pure x0)
        let a3 ← (pure x2)
        fn_145 call [] [a0, a1, a2, a3]
  )

def fn_136_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_136_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  pure x11

def fn_136_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.vec [])

def fn_136 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_136_m0 call env args
  | 2 => fn_136_m1 call env args
  | 1 => fn_136_m2 call env args
  | 0 => fn_136_m3 call env args
  | _ => .error (.arity "clojure.core/into" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.vec []))
    let a1 ← (do
      fn_151 call [] [])
    fn_136 call [] [a0, a1]

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_114_m0 call env args
  | _ => .error (.arity "hcore/sv-into" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_151 call [] [])
    let a1 ← (pure (Value.long 50))
    Clj.conjM call a0 a1

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_115_m0 call env args
  | _ => .error (.arity "hcore/sv-conj" args.length)

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_151 call [] [])
    let a1 ← (do
      let a0 ← (pure (Value.long 0))
      let a1 ← (pure (Value.long 10))
      let a2 ← (pure (Value.long 20))
      let a3 ← (pure (Value.long 30))
      let a4 ← (pure (Value.long 40))
      pure (Value.vec [a0, a1, a2, a3, a4]))
    Clj.equivM call a0 a1

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_116_m0 call env args
  | _ => .error (.arity "hcore/sv-eq-left" args.length)

def fn_153_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let t ← (pure (Value.closure 160 []))
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      Clj.jvirt call t "clojure.lang.IFn$LOO" "invokePrim(long,java.lang.Object)" [a0, a1])
    Clj.newTypeObj "jepsen.history.core.Chunked" [("chunks", a0)]

def fn_153_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (pure x2)
    Clj.newTypeObj "jepsen.history.core.Chunked" [("chunks", a0)]

def fn_153 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_153_m0 call env args
  | 1 => fn_153_m1 call env args
  | _ => .error (.arity "jepsen.history.core/chunked" args.length)

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (do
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
      fn_153 call [] [a0])
    Clj.reduceM call a0 a1 a2

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_117_m0 call env args
  | _ => .error (.arity "hcore/chunked-reduce" args.length)

def fn_173_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_173 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_173_m0 call env args
  | _ => .error (.arity "clojure.core/int?" args.length)

def fn_174_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    Clj.iterateSeq a0 a1

def fn_174 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_174_m0 call env args
  | _ => .error (.arity "clojure.core/iterate" args.length)

def fn_141_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x3 ← (do
      let a0 ← (pure x0)
      fn_173 call [] [a0])
    (do
      let t ← (pure x3)
      if truthy t then
        do
          let x4 ← (do
            let a0 ← (pure x1)
            fn_173 call [] [a0])
          (do
            let t ← (pure x4)
            if truthy t then
              do
                let a0 ← (pure x2)
                fn_173 call [] [a0]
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

def fn_141_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x7 ← (do
      let a0 ← (pure x5)
      fn_173 call [] [a0])
    (do
      let t ← (pure x7)
      if truthy t then
        do
          let a0 ← (pure x6)
          fn_173 call [] [a0]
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

def fn_141_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x8)
    fn_173 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
    else
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
  )

def fn_141_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 172 []))
    let a1 ← (pure (Value.long 0))
    fn_174 call [] [a0, a1]

def fn_141 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_141_m0 call env args
  | 2 => fn_141_m1 call env args
  | 1 => fn_141_m2 call env args
  | 0 => fn_141_m3 call env args
  | _ => .error (.arity "clojure.core/range" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 10 []))
    let a1 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure (Value.long 40000))
          fn_141 call [] [a0])
        fn_147 call [] [a0])
      call (Value.closure 328 []) [a0])
    let a1r ← Clj.realizeColl call a1
    Clj.mapvV call a0 a1r

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_118_m0 call env args
  | _ => .error (.arity "hcore/chunks-vec" args.length)

def fn_150_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 2))
        let a1 ← (pure x0)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.multiply a0r a1r))
      let a1 ← (do
        let a0 ← (pure (Value.long 2))
        let a1 ← (do
          let a0 ← (pure (Value.long 2))
          let a1 ← (pure x0)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.multiply a0r a1r))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.add a0r a1r))
      fn_141 call [] [a0, a1])
    fn_147 call [] [a0]

def fn_150 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_150_m0 call env args
  | _ => .error (.arity "hcore$scv$fn" args.length)

def fn_193_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    let a2 ← (do
      let a0 ← (pure x2)
      Clj.arrayOfM call "int" (Value.long 0) a0)
    let a3 ← (do
      let a0 ← (pure x0)
      let a1 ← (do
        let a0 ← (pure x2)
        Clj.countM call a0)
      let a2 ← (pure x3)
      fn_157 call [] [a0, a1, a2])
    Clj.newTypeObj "jepsen.history.core.SoftChunkedVector" [("name", a0), ("count", a1), ("indices", a2), ("chunks", a3)]

def fn_193_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := args.getD 2 Value.nil
  do
    let a0 ← (pure Value.nil)
    let a1 ← (pure x4)
    let a2 ← (pure x5)
    let a3 ← (pure x6)
    call (Value.closure 193 []) [a0, a1, a2, a3]

def fn_193 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_193_m0 call env args
  | 3 => fn_193_m1 call env args
  | _ => .error (.arity "jepsen.history.core/soft-chunked-vector" args.length)

def fn_149_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.long 6))
    let a1 ← (do
      let a0 ← (pure (Value.long 0))
      let a1 ← (pure (Value.long 2))
      let a2 ← (pure (Value.long 4))
      pure (Value.vec [a0, a1, a2]))
    let a2 ← (pure (Value.closure 150 []))
    fn_193 call [] [a0, a1, a2]

def fn_149 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_149_m0 call env args
  | _ => .error (.arity "hcore/scv" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      fn_149 call [] [])
    let a1 ← (pure x0)
    Clj.nthM call a0 a1

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_120_m0 call env args
  | _ => .error (.arity "hcore$scv_nth$fn" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 120 []))
    let a1 ← (do
      let a0 ← (pure (Value.long 6))
      fn_141 call [] [a0])
    let a1r ← Clj.realizeColl call a1
    Clj.mapvV call a0 a1r

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_119_m0 call env args
  | _ => .error (.arity "hcore/scv-nth" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_149 call [] [])
    Clj.countM call a0

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_121_m0 call env args
  | _ => .error (.arity "hcore/scv-count" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (do
      fn_149 call [] [])
    Clj.reduceM call a0 a1 a2

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_122_m0 call env args
  | _ => .error (.arity "hcore/scv-reduce" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        fn_149 call [] [])
      Clj.seqM call a0)
    fn_147 call [] [a0]

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_123_m0 call env args
  | _ => .error (.arity "hcore/scv-seq" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.vec []))
    let a1 ← (do
      fn_149 call [] [])
    fn_136 call [] [a0, a1]

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_124_m0 call env args
  | _ => .error (.arity "hcore/scv-into" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      fn_149 call [] [])
    let a1 ← (do
      let a0 ← (pure (Value.long 0))
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure (Value.long 2))
      let a3 ← (pure (Value.long 3))
      let a4 ← (pure (Value.long 4))
      let a5 ← (pure (Value.long 5))
      pure (Value.vec [a0, a1, a2, a3, a4, a5]))
    Clj.equivM call a0 a1

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_125_m0 call env args
  | _ => .error (.arity "hcore/scv-eq" args.length)

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure (Value.closure 154 []))
    let a0 ← (pure (Value.long 6))
    let a1 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (pure (Value.long 2))
        let a2 ← (pure (Value.long 4))
        pure (Value.vec [a0, a1, a2]))
      Clj.arrayOfM call "int" (Value.long 0) a0)
    let a2 ← (pure x0)
    Clj.jvirt call t "clojure.lang.IFn$LOLL" "invokePrim(long,java.lang.Object,long)" [a0, a1, a2]

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_127_m0 call env args
  | _ => .error (.arity "hcore$chunk_id$fn" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 127 []))
    let a1 ← (do
      let a0 ← (pure (Value.long 6))
      fn_141 call [] [a0])
    let a1r ← Clj.realizeColl call a1
    Clj.mapvV call a0 a1r

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_126_m0 call env args
  | _ => .error (.arity "hcore/chunk-id" args.length)

def fn_128_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedFirst()" []

def fn_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_128_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-first" args.length)

def fn_129_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedMore()" []

def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_129_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-rest" args.length)

def fn_130_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IChunkedSeq" x

def fn_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_130_m0 call env args
  | _ => .error (.arity "clojure.core/chunked-seq?" args.length)

def fn_133_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    let a0 ← (pure x2)
    let a1 ← (pure x3)
    call f [a0, a1]

def fn_133_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c1)
    let a0 ← (pure x4)
    call f [a0]

def fn_133_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    call f []

def fn_133 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_133_m0 call env args
  | 1 => fn_133_m1 call env args
  | 0 => fn_133_m2 call env args
  | _ => .error (.arity "clojure.core$completing$fn" args.length)

def fn_132_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  pure (Value.closure 133 [x0, x1])

def fn_132_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let a0 ← (pure x5)
    let a1 ← (pure (Value.closure 135 []))
    call (Value.closure 132 []) [a0, a1]

def fn_132 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_132_m0 call env args
  | 1 => fn_132_m1 call env args
  | _ => .error (.arity "clojure.core/completing" args.length)

def fn_135_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure x0

def fn_135 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_135_m0 call env args
  | _ => .error (.arity "clojure.core/identity" args.length)

def fn_164_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let x7 := args.getD 2 Value.nil
  let x8 := if args.length > 3 then Value.lst (args.drop 3) else Value.nil
  let c3 := env.getD 0 Value.nil
  let c4 := env.getD 1 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (do
      let a0 ← (pure c4)
      let a1 ← (pure x5)
      let a2 ← (pure x6)
      let a3 ← (pure x7)
      let a4 ← (pure x8)
      let a4r ← Clj.realizeColl call a4
      Clj.applyV call a0 [a1, a2, a3] a4r)
    call f [a0]

def fn_164_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let x10 := args.getD 1 Value.nil
  let x11 := args.getD 2 Value.nil
  let c3 := env.getD 0 Value.nil
  let c4 := env.getD 1 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (do
      let f ← (pure c4)
      let a0 ← (pure x9)
      let a1 ← (pure x10)
      let a2 ← (pure x11)
      call f [a0, a1, a2])
    call f [a0]

def fn_164_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let x13 := args.getD 1 Value.nil
  let c3 := env.getD 0 Value.nil
  let c4 := env.getD 1 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (do
      let f ← (pure c4)
      let a0 ← (pure x12)
      let a1 ← (pure x13)
      call f [a0, a1])
    call f [a0]

def fn_164_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let c3 := env.getD 0 Value.nil
  let c4 := env.getD 1 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (do
      let f ← (pure c4)
      let a0 ← (pure x14)
      call f [a0])
    call f [a0]

def fn_164_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c3 := env.getD 0 Value.nil
  let c4 := env.getD 1 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (do
      let f ← (pure c4)
      call f [])
    call f [a0]

def fn_164 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_164_m1 call env args
  | 2 => fn_164_m2 call env args
  | 1 => fn_164_m3 call env args
  | 0 => fn_164_m4 call env args
  | _ => if args.length ≥ 3 then fn_164_m0 call env args
    else .error (.arity "clojure.core$comp$fn" args.length)

def fn_242_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    let a1 ← (pure Value.nil)
    (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
    if truthy t then
      pure Value.nil
    else
      (do
        let t ← (do
        let a0 ← (do
          let a0 ← (pure x0)
          Clj.nextM call a0)
        let a1 ← (pure Value.nil)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
        if truthy t then
          do
            let a0 ← (do
              let a0 ← (pure x0)
              Clj.firstM call a0)
            Clj.seqM call a0
        else
          (do
            let t ← (pure (Value.kw "else"))
            if truthy t then
              do
                let a0 ← (do
                  let a0 ← (pure x0)
                  Clj.firstM call a0)
                let a1 ← (do
                  let a0 ← (do
                    let a0 ← (pure x0)
                    Clj.nextM call a0)
                  call (Value.closure 242 []) [a0])
                Clj.consM a0 a1
            else
              pure Value.nil
          )
      )
  )

def fn_242 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_242_m0 call env args
  | _ => .error (.arity "clojure.core/spread" args.length)

def fn_201_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (do
      let a0 ← (pure x1)
      let a1 ← (do
        let a0 ← (pure x2)
        let a1 ← (do
          let a0 ← (pure x3)
          let a1 ← (do
            let a0 ← (pure x4)
            fn_242 call [] [a0])
          Clj.consM a0 a1)
        Clj.consM a0 a1)
      Clj.consM a0 a1)
    Clj.consM a0 a1

def fn_201_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let x7 := args.getD 2 Value.nil
  let x8 := args.getD 3 Value.nil
  do
    let a0 ← (pure x5)
    let a1 ← (do
      let a0 ← (pure x6)
      let a1 ← (do
        let a0 ← (pure x7)
        let a1 ← (pure x8)
        Clj.consM a0 a1)
      Clj.consM a0 a1)
    Clj.consM a0 a1

def fn_201_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let x10 := args.getD 1 Value.nil
  let x11 := args.getD 2 Value.nil
  do
    let a0 ← (pure x9)
    let a1 ← (do
      let a0 ← (pure x10)
      let a1 ← (pure x11)
      Clj.consM a0 a1)
    Clj.consM a0 a1

def fn_201_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let x13 := args.getD 1 Value.nil
  do
    let a0 ← (pure x12)
    let a1 ← (pure x13)
    Clj.consM a0 a1

def fn_201_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  do
    let a0 ← (pure x14)
    Clj.seqM call a0

def fn_201 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_201_m1 call env args
  | 3 => fn_201_m2 call env args
  | 2 => fn_201_m3 call env args
  | 1 => fn_201_m4 call env args
  | _ => if args.length ≥ 4 then fn_201_m0 call env args
    else .error (.arity "clojure.core/list*" args.length)

def fn_237_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedNext()" []

def fn_237 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_237_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-next" args.length)

def fn_212_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let rec fn_212_m0_loop (fuel : Nat) (x0 : Value) (x1 : Value) (x2 : Value) : M Value :=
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
                fn_130 call [] [a0])
                if truthy t then
                  do
                    let a0 ← (pure x0)
                    let a1 ← (do
                      let t ← (do
                        let a0 ← (pure x3)
                        fn_128 call [] [a0])
                      let a0 ← (pure x0)
                      let a1 ← (pure x1)
                      Clj.jvirt call t "clojure.lang.IChunk" "reduce(clojure.lang.IFn,java.lang.Object)" [a0, a1])
                    let a2 ← (do
                      let a0 ← (pure x3)
                      fn_237 call [] [a0])
                    fn_212_m0_loop nfuel a0 a1 a2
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
                    fn_212_m0_loop nfuel a0 a1 a2
              )
            else
              pure x1
          )
  fn_212_m0_loop 1000000 x0 x1 x2

def fn_212_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          call (Value.closure 212 []) [a0, a1, a2]
      else
        do
          let f ← (pure x4)
          call f []
    )

def fn_212 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_212_m0 call env args
  | 2 => fn_212_m1 call env args
  | _ => .error (.arity "clojure.core/reduce0" args.length)

def fn_163_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let a0 ← (pure (Value.closure 163 []))
    let a1 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      fn_201 call [] [a0, a1, a2])
    fn_212 call [] [a0, a1]

def fn_163_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  pure (Value.closure 164 [x3, x4])

def fn_163_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x15 := args.getD 0 Value.nil
  pure x15

def fn_163_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.closure 135 [])

def fn_163 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_163_m1 call env args
  | 1 => fn_163_m2 call env args
  | 0 => fn_163_m3 call env args
  | _ => if args.length ≥ 2 then fn_163_m0 call env args
    else .error (.arity "clojure.core/comp" args.length)

def fn_177_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  do
    let x8 ← (do
      let a0 ← (pure (Value.closure 20 []))
      let a1 ← (pure c6)
      call (Value.closure 175 []) [a0, a1])
    (do
      let t ← (do
      let a0 ← (pure (Value.closure 135 []))
      let a1 ← (pure x8)
      let a1r ← Clj.realizeColl call a1
      Clj.everyV call a0 a1r)
      if truthy t then
        do
          let a0 ← (do
            let a0 ← (pure (Value.closure 11 []))
            let a1 ← (pure x8)
            call (Value.closure 175 []) [a0, a1])
          let a1 ← (do
            let f ← (pure c7)
            let a0 ← (do
              let a0 ← (pure (Value.closure 12 []))
              let a1 ← (pure x8)
              call (Value.closure 175 []) [a0, a1])
            call f [a0])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_177 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_177_m0 call env args
  | _ => .error (.arity "clojure.core$map$step$fn" args.length)

def fn_176_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := Value.closure 176 env
  do
    let a0 ← (pure (Value.closure 177 [x6, x7]))
    Clj.lazySeq a0

def fn_176 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_176_m0 call env args
  | _ => .error (.arity "clojure.core$map$step" args.length)

def fn_178_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x9)
    let a1r ← Clj.realizeColl call a1
    Clj.applyV call a0 [] a1r

def fn_178 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_178_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_179_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            call (Value.closure 175 []) [a0, a1, a2, a3])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_179 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_179_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_180_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            call (Value.closure 175 []) [a0, a1, a2])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_180 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_180_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_196_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.ChunkBuffer" "chunk()" []

def fn_196 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_196_m0 call env args
  | _ => .error (.arity "clojure.core/chunk" args.length)

def fn_197_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "clojure.lang.ChunkBuffer" "add(java.lang.Object)" [a0]

def fn_197 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_197_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-append" args.length)

def fn_198_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.ChunkBuffer")

def fn_198 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_198_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-buffer" args.length)

def fn_199_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_199 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_199_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-cons" args.length)

def fn_181_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            fn_130 call [] [a0])
            if truthy t then
              do
                let x29 ← (do
                  let a0 ← (pure x28)
                  fn_128 call [] [a0])
                let x30 ← (do
                  let a0 ← (do
                    let a0 ← (pure x29)
                    Clj.countM call a0)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.intCastV a0r))
                let x31 ← (do
                  let a0 ← (pure x30)
                  fn_198 call [] [a0])
                do
                  let _ ← (do
                    let x32 ← (do
                      let a0 ← (pure x30)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.longCastV a0r))
                    do
                      let x33 ← (pure (Value.long 0))
                      let rec loop_181_1 (fuel : Nat) (x33 : Value) : M Value :=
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
                                    fn_197 call [] [a0, a1])
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x33)
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.uncheckedIncV a0r))
                                    loop_181_1 nfuel a0
                              else
                                pure Value.nil
                            )
                      loop_181_1 1000000 x33)
                  do
                    let a0 ← (do
                      let a0 ← (pure x31)
                      fn_196 call [] [a0])
                    let a1 ← (do
                      let a0 ← (pure c25)
                      let a1 ← (do
                        let a0 ← (pure x28)
                        fn_129 call [] [a0])
                      call (Value.closure 175 []) [a0, a1])
                    fn_199 call [] [a0, a1]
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
                  call (Value.closure 175 []) [a0, a1])
                Clj.consM a0 a1
          )
      else
        pure Value.nil
    )

def fn_181 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_181_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_183_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_183_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_183_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x41 := args.getD 0 Value.nil
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    let a0 ← (pure x41)
    call f [a0]

def fn_183_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    call f []

def fn_183 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_183_m1 call env args
  | 1 => fn_183_m2 call env args
  | 0 => fn_183_m3 call env args
  | _ => if args.length ≥ 2 then fn_183_m0 call env args
    else .error (.arity "clojure.core$map$fn$fn" args.length)

def fn_182_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x35 := args.getD 0 Value.nil
  let c34 := env.getD 0 Value.nil
  pure (Value.closure 183 [c34, x35])

def fn_182 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_182_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_175_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  do
    let x5 ← (pure (Value.closure 176 []))
    do
      let a0 ← (pure (Value.closure 178 [x0]))
      let a1 ← (do
        let f ← (pure x5)
        let a0 ← (do
          let a0 ← (pure x4)
          let a1 ← (pure x3)
          let a2 ← (pure x2)
          let a3 ← (pure x1)
          liftRun ([a1, a2, a3].foldlM Clj.conjV a0))
        call f [a0])
      call (Value.closure 175 []) [a0, a1]

def fn_175_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let x12 := args.getD 2 Value.nil
  let x13 := args.getD 3 Value.nil
  do
    let a0 ← (pure (Value.closure 179 [x10, x11, x12, x13]))
    Clj.lazySeq a0

def fn_175_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x19 := args.getD 0 Value.nil
  let x20 := args.getD 1 Value.nil
  let x21 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 180 [x19, x20, x21]))
    Clj.lazySeq a0

def fn_175_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x25 := args.getD 0 Value.nil
  let x26 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 181 [x25, x26]))
    Clj.lazySeq a0

def fn_175_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x34 := args.getD 0 Value.nil
  pure (Value.closure 182 [x34])

def fn_175 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_175_m1 call env args
  | 3 => fn_175_m2 call env args
  | 2 => fn_175_m3 call env args
  | 1 => fn_175_m4 call env args
  | _ => if args.length ≥ 4 then fn_175_m0 call env args
    else .error (.arity "clojure.core/map" args.length)

def fn_138_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  do
    let a0 ← (pure (Value.closure 165 []))
    let a1 ← (do
      let a0 ← (pure (Value.closure 175 []))
      let a1 ← (pure x0)
      let a2 ← (pure x1)
      let a2r ← Clj.realizeColl call a2
      Clj.applyV call a0 [a1] a2r)
    let a1r ← Clj.realizeColl call a1
    Clj.applyV call a0 [] a1r

def fn_138_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x2)
      fn_175 call [] [a0])
    let a1 ← (pure (Value.closure 161 []))
    fn_163 call [] [a0, a1]

def fn_138 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_138_m1 call env args
  | _ => if args.length ≥ 1 then fn_138_m0 call env args
    else .error (.arity "clojure.core/mapcat" args.length)

def fn_139_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.RT/pop")

def fn_139 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_139_m0 call env args
  | _ => .error (.arity "clojure.core/pop" args.length)

def fn_171_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentHashMap/create")

def fn_171_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.mapv [])

def fn_171 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_171_m1 call env args
  | _ => if args.length ≥ 0 then fn_171_m0 call env args
    else .error (.arity "clojure.core/hash-map" args.length)

def fn_189_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/popThreadBindings")

def fn_189 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_189_m0 call env args
  | _ => .error (.arity "clojure.core/pop-thread-bindings" args.length)

def fn_191_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/pushThreadBindings")

def fn_191 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_191_m0 call env args
  | _ => .error (.arity "clojure.core/push-thread-bindings" args.length)

def fn_140_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let x1 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
    do
      do
        let _ ← (do
          let a0 ← (do
            let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
            let a1 ← (pure x1)
            fn_171 call [] [a0, a1])
          fn_191 call [] [a0])
        Clj.tryV
          (
            do
              let _ ← (do
                let a0 ← (pure (Value.closure 190 []))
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
              fn_189 call [] []
          ))

def fn_140 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_140_m0 call env args
    else .error (.arity "clojure.core/pr-str" args.length)

def fn_142_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.Reduced")

def fn_142 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_142_m0 call env args
  | _ => .error (.arity "clojure.core/reduced" args.length)

def fn_143_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.Reversible" "rseq()" []

def fn_143 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_143_m0 call env args
  | _ => .error (.arity "clojure.core/rseq" args.length)

def fn_146_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isReducedV a0r))
    if truthy t then
      do
        let a0 ← (pure x0)
        Clj.derefM call a0
    else
      pure x0
  )

def fn_146 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_146_m0 call env args
  | _ => .error (.arity "clojure.core/unreduced" args.length)

def fn_155_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c4 := env.getD 0 Value.nil
  let c5 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let _ ← (liftRun (Clj.externalV "unmodeled call: clojure.pprint/pprint"))
        do
          let a0 ← (pure c5)
          let a0r ← Clj.realize call a0
          liftRun (Clj.strV [a0r])
    )
    []
    (some (
      do
        fn_189 call [] []
    ))

def fn_155 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_155_m0 call env args
  | _ => .error (.arity "jepsen.history.core$chunked_vector_chunk_id$fn" args.length)

def fn_184_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := Value.closure 184 env
  do
    let x ← (pure x0)
    Clj.instanceOfM call "clojure.lang.IPersistentMap" x

def fn_184 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_184_m0 call env args
  | _ => .error (.arity "clojure.core/map?" args.length)

def fn_154_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let _ ← (do
      let x3 ← (do
        let a0 ← (pure (Value.long (-1)))
        let a1 ← (pure x2)
        let a2 ← (pure x0)
        liftRun (Clj.cmpChain Clj.lt [a0, a1, a2]))
      (do
        let t ← (pure x3)
        if truthy t then
          pure x3
        else
          do
            let x ← (do
              let x4 ← (do
                let a0 ← (pure (Value.str "Index "))
                let a1 ← (pure x2)
                let a2 ← (pure (Value.str " out of bounds for vector of "))
                let a3 ← (pure x0)
                let a4 ← (pure (Value.str " elements"))
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                let a2r ← Clj.realize call a2
                let a3r ← Clj.realize call a3
                let a4r ← Clj.realize call a4
                liftRun (Clj.strV [a0r, a1r, a2r, a3r, a4r]))
              (do
                let t ← (do
                let a0 ← (pure x4)
                fn_184 call [] [a0])
                if truthy t then
                  do
                    let a0 ← (do
                      let a0 ← (pure (Value.str "Assert failed:\n"))
                      let a1 ← (do
                        let x5 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
                        do
                          do
                            let _ ← (do
                              let a0 ← (do
                                let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
                                let a1 ← (pure x5)
                                fn_171 call [] [a0, a1])
                              fn_191 call [] [a0])
                            do
                              fn_155 call [x4, x5] [])
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      liftRun (Clj.strV [a0r, a1r]))
                    let a1 ← (pure x4)
                    let a0r ← Clj.realize call a0
                    let a1r ← Clj.realize call a1
                    liftRun (Clj.exInfoV [a0r, a1r])
                else
                  liftRun (Clj.externalV "unmodeled new java.lang.ArrayIndexOutOfBoundsException")
              ))
            Clj.throwV x
      ))
    do
      let x6 ← (do
        let a0 ← (pure x1)
        let a1 ← (do
          let a0 ← (pure x2)
          let a0r ← Clj.realize call a0
          liftRun (Clj.intCastV a0r))
        Clj.binarySearchM a0 a1)
      (do
        let t ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (pure x6)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.lte a0r a1r))
        if truthy t then
          pure x6
        else
          do
            let a0 ← (do
              let a0 ← (pure x6)
              let a1 ← (pure (Value.long 2))
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              liftRun (Clj.uncheckedIntAddV a0r a1r))
            liftRun (Clj.uncheckedNegV a0)
      )

def fn_154 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_154_m0 call env args
  | _ => .error (.arity "jepsen.history.core/chunked-vector-chunk-id" args.length)

def fn_156_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.long 16384)

def fn_156 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_156_m0 call env args
  | _ => .error (.arity "jepsen.history.core/default-chunk-size" args.length)

def fn_192_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    let a2 ← (pure x2)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    let a2r ← Clj.realize call a2
    liftRun (Clj.subvecV a0r a1r a2r)

def fn_192_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let a0 ← (pure x3)
    let a1 ← (pure x4)
    let a2 ← (do
      let a0 ← (pure x3)
      Clj.countM call a0)
    call (Value.closure 192 []) [a0, a1, a2]

def fn_192 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_192_m0 call env args
  | 2 => fn_192_m1 call env args
  | _ => .error (.arity "clojure.core/subvec" args.length)

def fn_159_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (pure c1)
    let a1 ← (pure x3)
    let a2 ← (do
      let a0 ← (pure c2)
      let a1 ← (do
        let a0 ← (pure x3)
        let a1 ← (pure c0)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.add a0r a1r))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.minV a0r a1r))
    fn_192 call [] [a0, a1, a2]

def fn_159 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_159_m0 call env args
  | _ => .error (.arity "tesser.utils$chunk_vec$fn" args.length)

def fn_158_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let a0 ← (pure x1)
      Clj.countM call a0)
    do
      let a0 ← (pure (Value.closure 159 [x0, x1, x2]))
      let a1 ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (pure x2)
        let a2 ← (pure x0)
        fn_141 call [] [a0, a1, a2])
      fn_175 call [] [a0, a1]

def fn_158 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_158_m0 call env args
  | _ => .error (.arity "tesser.utils/chunk-vec" args.length)

def fn_238_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let rec fn_238_m0_loop (fuel : Nat) (x0 : Value) (x1 : Value) : M Value :=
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
              fn_238_m0_loop nfuel a0 a1
          else
            pure Value.nil
        )
  fn_238_m0_loop 1000000 x0 x1

def fn_238_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let rec fn_238_m1_loop (fuel : Nat) (x3 : Value) : M Value :=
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
                  fn_238_m1_loop nfuel a0
            else
              pure Value.nil
          )
  fn_238_m1_loop 1000000 x3

def fn_238 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_238_m0 call env args
  | 1 => fn_238_m1 call env args
  | _ => .error (.arity "clojure.core/dorun" args.length)

def fn_200_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let _ ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      fn_238 call [] [a0, a1])
    pure x1

def fn_200_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let _ ← (do
      let a0 ← (pure x2)
      fn_238 call [] [a0])
    pure x2

def fn_200 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_200_m0 call env args
  | 1 => fn_200_m1 call env args
  | _ => .error (.arity "clojure.core/doall" args.length)

def fn_203_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let x3 ← (pure c1)
    let x4 ← (pure c0)
    let rec loop_203_2 (fuel : Nat) (x3 : Value) (x4 : Value) : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          do
            let x5 ← (do
              let x6 ← (do
                let a0 ← (pure x3)
                let a0r ← Clj.realize call a0
                liftRun (Clj.isPosV a0r))
              (do
                let t ← (pure x6)
                if truthy t then
                  do
                    let a0 ← (pure x4)
                    Clj.seqM call a0
                else
                  pure x6
              ))
            (do
              let t ← (pure x5)
              if truthy t then
                do
                  let x7 ← (pure x5)
                  do
                    let a0 ← (do
                      let a0 ← (pure x3)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.dec a0r))
                    let a1 ← (do
                      let a0 ← (pure x7)
                      Clj.moreM call a0)
                    loop_203_2 nfuel a0 a1
              else
                do
                  let a0 ← (pure x4)
                  Clj.seqM call a0
            )
    loop_203_2 1000000 x3 x4

def fn_203 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_203_m0 call env args
  | _ => .error (.arity "clojure.core$nthrest$fn" args.length)

def fn_202_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x1)
    let a0r ← Clj.realize call a0
    liftRun (Clj.isPosV a0r))
    if truthy t then
      do
        let x2 ← ((do
          let t ← (do
          let x ← (pure x0)
          Clj.instanceOfM call "clojure.lang.IDrop" x)
          if truthy t then
            do
              let t ← (pure x0)
              let a0 ← ((do
                let t ← (do
                let a0 ← (pure x1)
                fn_173 call [] [a0])
                if truthy t then
                  pure x1
                else
                  do
                    let _ ← (pure x1)
                    liftRun (Clj.externalV "unmodeled static call: java.lang.Math/ceil")
              ))
              Clj.jvirt call t "clojure.lang.IDrop" "drop(int)" [a0]
          else
            do
              fn_203 call [x0, x1] []
        ))
        (do
          let t ← (pure x2)
          if truthy t then
            pure x2
          else
            pure (Value.lst [])
        )
    else
      pure x0
  )

def fn_202 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_202_m0 call env args
  | _ => .error (.arity "clojure.core/nthrest" args.length)

def fn_214_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
                  call (Value.closure 213 []) [a0, a1])
                Clj.consM a0 a1
          else
            pure Value.nil
        )
    else
      pure Value.nil
  )

def fn_214 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_214_m0 call env args
  | _ => .error (.arity "clojure.core$take$fn" args.length)

def fn_239_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
        fn_142 call [] [a0]
  )

def fn_239 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_239_m0 call env args
  | _ => .error (.arity "clojure.core/ensure-reduced" args.length)

def fn_241_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (pure x0)
    if truthy t then
      pure (Value.bool false)
    else
      pure (Value.bool true)
  )

def fn_241 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_241_m0 call env args
  | _ => .error (.arity "clojure.core/not" args.length)

def fn_216_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
      fn_241 call [] [a0])
      if truthy t then
        do
          let a0 ← (pure x11)
          fn_239 call [] [a0]
      else
        pure x11
    )

def fn_216_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  do
    let f ← (pure c5)
    let a0 ← (pure x12)
    call f [a0]

def fn_216_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c5 := env.getD 0 Value.nil
  let c6 := env.getD 1 Value.nil
  do
    let f ← (pure c5)
    call f []

def fn_216 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_216_m0 call env args
  | 1 => fn_216_m1 call env args
  | 0 => fn_216_m2 call env args
  | _ => .error (.arity "clojure.core$take$fn$fn" args.length)

def fn_243_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    Clj.newObj "clojure.lang.Volatile" [("val", a0)]

def fn_243 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_243_m0 call env args
  | _ => .error (.arity "clojure.core/volatile!" args.length)

def fn_215_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let c4 := env.getD 0 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c4)
      fn_243 call [] [a0])
    pure (Value.closure 216 [x5, x6])

def fn_215 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_215_m0 call env args
  | _ => .error (.arity "clojure.core$take$fn" args.length)

def fn_213_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 214 [x0, x1]))
    Clj.lazySeq a0

def fn_213_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  pure (Value.closure 215 [x4])

def fn_213 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_213_m0 call env args
  | 1 => fn_213_m1 call env args
  | _ => .error (.arity "clojure.core/take" args.length)

def fn_186_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x3 ← (do
      let a0 ← (pure c2)
      Clj.seqM call a0)
    (do
      let t ← (pure x3)
      if truthy t then
        do
          let x4 ← (pure x3)
          do
            let x5 ← (do
              let a0 ← (do
                let a0 ← (pure c0)
                let a1 ← (pure x4)
                fn_213 call [] [a0, a1])
              fn_200 call [] [a0])
            do
              let a0 ← (pure x5)
              let a1 ← (do
                let a0 ← (pure c0)
                let a1 ← (pure c1)
                let a2 ← (do
                  let a0 ← (pure x4)
                  let a1 ← (pure c1)
                  fn_202 call [] [a0, a1])
                call (Value.closure 185 []) [a0, a1, a2])
              Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_186 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_186_m0 call env args
  | _ => .error (.arity "clojure.core$partition_all$fn" args.length)

def fn_188_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  let x12 := args.getD 1 Value.nil
  let c8 := env.getD 0 Value.nil
  let c9 := env.getD 1 Value.nil
  let c10 := env.getD 2 Value.nil
  do
    let _ ← (do
      let t ← (pure c10)
      let a0 ← (pure x12)
      Clj.jvirt call t "java.util.ArrayList" "add(java.lang.Object)" [a0])
    (do
      let t ← (do
      let a0 ← (pure c8)
      let a1 ← (do
        let t ← (pure c10)
        Clj.jvirt call t "java.util.ArrayList" "size()" [])
      Clj.equivM call a0 a1)
      if truthy t then
        do
          let x13 ← (do
            let a0 ← (do
              let t ← (pure c10)
              Clj.jvirt call t "java.util.ArrayList" "toArray()" [])
            fn_147 call [] [a0])
          do
            let _ ← (do
              let t ← (pure c10)
              Clj.jvirt call t "java.util.ArrayList" "clear()" [])
            do
              let f ← (pure c9)
              let a0 ← (pure x11)
              let a1 ← (pure x13)
              call f [a0, a1]
      else
        pure x11
    )

def fn_188_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let c8 := env.getD 0 Value.nil
  let c9 := env.getD 1 Value.nil
  let c10 := env.getD 2 Value.nil
  do
    let x15 ← ((do
      let t ← (do
      let t ← (pure c10)
      Clj.jvirt call t "java.util.ArrayList" "isEmpty()" [])
      if truthy t then
        pure x14
      else
        do
          let x16 ← (do
            let a0 ← (do
              let t ← (pure c10)
              Clj.jvirt call t "java.util.ArrayList" "toArray()" [])
            fn_147 call [] [a0])
          do
            let _ ← (do
              let t ← (pure c10)
              Clj.jvirt call t "java.util.ArrayList" "clear()" [])
            do
              let a0 ← (do
                let f ← (pure c9)
                let a0 ← (pure x14)
                let a1 ← (pure x16)
                call f [a0, a1])
              fn_146 call [] [a0]
    ))
    do
      let f ← (pure c9)
      let a0 ← (pure x15)
      call f [a0]

def fn_188_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c8 := env.getD 0 Value.nil
  let c9 := env.getD 1 Value.nil
  let c10 := env.getD 2 Value.nil
  do
    let f ← (pure c9)
    call f []

def fn_188 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_188_m0 call env args
  | 1 => fn_188_m1 call env args
  | 0 => fn_188_m2 call env args
  | _ => .error (.arity "clojure.core$partition_all$fn$fn" args.length)

def fn_187_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let c8 := env.getD 0 Value.nil
  do
    let x10 ← (liftRun (Clj.externalV "unmodeled new java.util.ArrayList"))
    pure (Value.closure 188 [c8, x9, x10])

def fn_187 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_187_m0 call env args
  | _ => .error (.arity "clojure.core$partition_all$fn" args.length)

def fn_185_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 186 [x0, x1, x2]))
    Clj.lazySeq a0

def fn_185_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  do
    let a0 ← (pure x6)
    let a1 ← (pure x6)
    let a2 ← (pure x7)
    call (Value.closure 185 []) [a0, a1, a2]

def fn_185_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  pure (Value.closure 187 [x8])

def fn_185 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_185_m0 call env args
  | 2 => fn_185_m1 call env args
  | 1 => fn_185_m2 call env args
  | _ => .error (.arity "clojure.core/partition-all" args.length)

def fn_160_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x1)
    fn_148 call [] [a0])
    if truthy t then
      do
        let t ← (pure (Value.closure 158 []))
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        Clj.jvirt call t "clojure.lang.IFn$LOO" "invokePrim(long,java.lang.Object)" [a0, a1]
    else
      (do
        let t ← (do
        let t ← (do
          let _ ← (pure x1)
          liftRun (Clj.externalV "unmodeled static call: clojure.lang.Util/classOf"))
        Clj.jvirt call t "java.lang.Class" "isArray()" [])
        if truthy t then
          do
            let t ← (pure (Value.closure 194 []))
            let a0 ← (pure x0)
            let a1 ← (pure x1)
            Clj.jvirt call t "clojure.lang.IFn$LOO" "invokePrim(long,java.lang.Object)" [a0, a1]
        else
          (do
            let t ← (pure (Value.bool true))
            if truthy t then
              do
                let a0 ← (pure x0)
                let a1 ← (pure x1)
                fn_185 call [] [a0, a1]
            else
              pure Value.nil
          )
      )
  )

def fn_160 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_160_m0 call env args
  | _ => .error (.arity "tesser.utils/reducible-chunk" args.length)

def fn_162_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let a0 ← (pure c1)
    let a1 ← (pure x2)
    let a2 ← (pure x3)
    Clj.reduceM call a0 a1 a2

def fn_162_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    let a0 ← (pure x4)
    call f [a0]

def fn_162_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    call f []

def fn_162 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_162_m0 call env args
  | 1 => fn_162_m1 call env args
  | 0 => fn_162_m2 call env args
  | _ => .error (.arity "clojure.core$cat$fn" args.length)

def fn_211_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let x3 ← (do
      let f ← (pure c0)
      let a0 ← (pure x1)
      let a1 ← (pure x2)
      call f [a0, a1])
    (do
      let t ← (do
      let a0 ← (pure x3)
      let a0r ← Clj.realize call a0
      liftRun (Clj.isReducedV a0r))
      if truthy t then
        do
          let a0 ← (pure x3)
          fn_142 call [] [a0]
      else
        pure x3
    )

def fn_211 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_211_m0 call env args
  | _ => .error (.arity "clojure.core$preserving_reduced$fn" args.length)

def fn_210_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure (Value.closure 211 [x0])

def fn_210 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_210_m0 call env args
  | _ => .error (.arity "clojure.core/preserving-reduced" args.length)

def fn_161_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure x0)
      fn_210 call [] [a0])
    pure (Value.closure 162 [x0, x1])

def fn_161 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_161_m0 call env args
  | _ => .error (.arity "clojure.core/cat" args.length)

def fn_167_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_130 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x7)
                fn_128 call [] [a0])
              let a1 ← (do
                let f ← (pure c6)
                let a0 ← (do
                  let a0 ← (pure x7)
                  fn_129 call [] [a0])
                let a1 ← (pure c5)
                call f [a0, a1])
              fn_199 call [] [a0, a1]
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

def fn_167 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_167_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat$fn" args.length)

def fn_166_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := Value.closure 166 env
  do
    let a0 ← (pure (Value.closure 167 [x4, x5, x6]))
    Clj.lazySeq a0

def fn_166 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_166_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat" args.length)

def fn_168_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_130 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x10)
                fn_128 call [] [a0])
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x10)
                  fn_129 call [] [a0])
                let a1 ← (pure c9)
                call (Value.closure 165 []) [a0, a1])
              fn_199 call [] [a0, a1]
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
                call (Value.closure 165 []) [a0, a1])
              Clj.consM a0 a1
        )
      else
        pure c9
    )

def fn_168 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_168_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_169_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c11 := env.getD 0 Value.nil
  pure c11

def fn_169 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_169_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_170_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_170 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_170_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_165_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let x3 ← (pure (Value.closure 166 []))
    do
      let f ← (pure x3)
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        call (Value.closure 165 []) [a0, a1])
      let a1 ← (pure x2)
      call f [a0, a1]

def fn_165_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 168 [x8, x9]))
    Clj.lazySeq a0

def fn_165_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 169 [x11]))
    Clj.lazySeq a0

def fn_165_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 170 []))
    Clj.lazySeq a0

def fn_165 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_165_m1 call env args
  | 1 => fn_165_m2 call env args
  | 0 => fn_165_m3 call env args
  | _ => if args.length ≥ 2 then fn_165_m0 call env args
    else .error (.arity "clojure.core/concat" args.length)

def fn_172_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.inc a0r)

def fn_172 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_172_m0 call env args
  | _ => .error (.arity "clojure.core/inc'" args.length)

def fn_209_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_209 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_209_m0 call env args
  | _ => .error (.arity "clojure.core/pr-on" args.length)

def fn_190_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_190_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*out*"))
    fn_209 call [] [a0, a1]

def fn_190_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_190 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_190_m1 call env args
  | 0 => fn_190_m2 call env args
  | _ => if args.length ≥ 1 then fn_190_m0 call env args
    else .error (.arity "clojure.core/pr" args.length)

def fn_195_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unsupported: line None: no rule for static-field")

def fn_195 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_195_m0 call env args
  | _ => .error (.arity "clojure.core/bytes?" args.length)

def fn_205_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  let c3 := env.getD 3 Value.nil
  let c4 := env.getD 4 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure c1)
    let a2 ← (pure c2)
    let a3 ← (pure c3)
    let a4 ← (do
      let a0 ← (pure c4)
      let a1 ← (pure x5)
      fn_165 call [] [a0, a1])
    let a4r ← Clj.realizeColl call a4
    Clj.applyV call a0 [a1, a2, a3] a4r

def fn_205 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_205_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_206_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let x12 := args.getD 2 Value.nil
  let x13 := if args.length > 3 then Value.lst (args.drop 3) else Value.nil
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  let c8 := env.getD 2 Value.nil
  let c9 := env.getD 3 Value.nil
  do
    let a0 ← (pure c6)
    let a1 ← (pure c7)
    let a2 ← (pure c8)
    let a3 ← (pure c9)
    let a4 ← (pure x10)
    let a5 ← (pure x11)
    let a6 ← (pure x12)
    let a7 ← (pure x13)
    let a7r ← Clj.realizeColl call a7
    Clj.applyV call a0 [a1, a2, a3, a4, a5, a6] a7r

def fn_206_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let x15 := args.getD 1 Value.nil
  let x16 := args.getD 2 Value.nil
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  let c8 := env.getD 2 Value.nil
  let c9 := env.getD 3 Value.nil
  do
    let f ← (pure c6)
    let a0 ← (pure c7)
    let a1 ← (pure c8)
    let a2 ← (pure c9)
    let a3 ← (pure x14)
    let a4 ← (pure x15)
    let a5 ← (pure x16)
    call f [a0, a1, a2, a3, a4, a5]

def fn_206_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x17 := args.getD 0 Value.nil
  let x18 := args.getD 1 Value.nil
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  let c8 := env.getD 2 Value.nil
  let c9 := env.getD 3 Value.nil
  do
    let f ← (pure c6)
    let a0 ← (pure c7)
    let a1 ← (pure c8)
    let a2 ← (pure c9)
    let a3 ← (pure x17)
    let a4 ← (pure x18)
    call f [a0, a1, a2, a3, a4]

def fn_206_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x19 := args.getD 0 Value.nil
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  let c8 := env.getD 2 Value.nil
  let c9 := env.getD 3 Value.nil
  do
    let f ← (pure c6)
    let a0 ← (pure c7)
    let a1 ← (pure c8)
    let a2 ← (pure c9)
    let a3 ← (pure x19)
    call f [a0, a1, a2, a3]

def fn_206_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  let c8 := env.getD 2 Value.nil
  let c9 := env.getD 3 Value.nil
  do
    let f ← (pure c6)
    let a0 ← (pure c7)
    let a1 ← (pure c8)
    let a2 ← (pure c9)
    call f [a0, a1, a2]

def fn_206 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_206_m1 call env args
  | 2 => fn_206_m2 call env args
  | 1 => fn_206_m3 call env args
  | 0 => fn_206_m4 call env args
  | _ => if args.length ≥ 3 then fn_206_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_207_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x23 := args.getD 0 Value.nil
  let x24 := args.getD 1 Value.nil
  let x25 := args.getD 2 Value.nil
  let x26 := if args.length > 3 then Value.lst (args.drop 3) else Value.nil
  let c20 := env.getD 0 Value.nil
  let c21 := env.getD 1 Value.nil
  let c22 := env.getD 2 Value.nil
  do
    let a0 ← (pure c20)
    let a1 ← (pure c21)
    let a2 ← (pure c22)
    let a3 ← (pure x23)
    let a4 ← (pure x24)
    let a5 ← (pure x25)
    let a6 ← (pure x26)
    let a6r ← Clj.realizeColl call a6
    Clj.applyV call a0 [a1, a2, a3, a4, a5] a6r

def fn_207_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x27 := args.getD 0 Value.nil
  let x28 := args.getD 1 Value.nil
  let x29 := args.getD 2 Value.nil
  let c20 := env.getD 0 Value.nil
  let c21 := env.getD 1 Value.nil
  let c22 := env.getD 2 Value.nil
  do
    let f ← (pure c20)
    let a0 ← (pure c21)
    let a1 ← (pure c22)
    let a2 ← (pure x27)
    let a3 ← (pure x28)
    let a4 ← (pure x29)
    call f [a0, a1, a2, a3, a4]

def fn_207_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x30 := args.getD 0 Value.nil
  let x31 := args.getD 1 Value.nil
  let c20 := env.getD 0 Value.nil
  let c21 := env.getD 1 Value.nil
  let c22 := env.getD 2 Value.nil
  do
    let f ← (pure c20)
    let a0 ← (pure c21)
    let a1 ← (pure c22)
    let a2 ← (pure x30)
    let a3 ← (pure x31)
    call f [a0, a1, a2, a3]

def fn_207_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x32 := args.getD 0 Value.nil
  let c20 := env.getD 0 Value.nil
  let c21 := env.getD 1 Value.nil
  let c22 := env.getD 2 Value.nil
  do
    let f ← (pure c20)
    let a0 ← (pure c21)
    let a1 ← (pure c22)
    let a2 ← (pure x32)
    call f [a0, a1, a2]

def fn_207_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c20 := env.getD 0 Value.nil
  let c21 := env.getD 1 Value.nil
  let c22 := env.getD 2 Value.nil
  do
    let f ← (pure c20)
    let a0 ← (pure c21)
    let a1 ← (pure c22)
    call f [a0, a1]

def fn_207 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_207_m1 call env args
  | 2 => fn_207_m2 call env args
  | 1 => fn_207_m3 call env args
  | 0 => fn_207_m4 call env args
  | _ => if args.length ≥ 3 then fn_207_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_208_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x35 := args.getD 0 Value.nil
  let x36 := args.getD 1 Value.nil
  let x37 := args.getD 2 Value.nil
  let x38 := if args.length > 3 then Value.lst (args.drop 3) else Value.nil
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let a0 ← (pure c33)
    let a1 ← (pure c34)
    let a2 ← (pure x35)
    let a3 ← (pure x36)
    let a4 ← (pure x37)
    let a5 ← (pure x38)
    let a5r ← Clj.realizeColl call a5
    Clj.applyV call a0 [a1, a2, a3, a4] a5r

def fn_208_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x39 := args.getD 0 Value.nil
  let x40 := args.getD 1 Value.nil
  let x41 := args.getD 2 Value.nil
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let f ← (pure c33)
    let a0 ← (pure c34)
    let a1 ← (pure x39)
    let a2 ← (pure x40)
    let a3 ← (pure x41)
    call f [a0, a1, a2, a3]

def fn_208_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x42 := args.getD 0 Value.nil
  let x43 := args.getD 1 Value.nil
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let f ← (pure c33)
    let a0 ← (pure c34)
    let a1 ← (pure x42)
    let a2 ← (pure x43)
    call f [a0, a1, a2]

def fn_208_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x44 := args.getD 0 Value.nil
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let f ← (pure c33)
    let a0 ← (pure c34)
    let a1 ← (pure x44)
    call f [a0, a1]

def fn_208_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let f ← (pure c33)
    let a0 ← (pure c34)
    call f [a0]

def fn_208 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_208_m1 call env args
  | 2 => fn_208_m2 call env args
  | 1 => fn_208_m3 call env args
  | 0 => fn_208_m4 call env args
  | _ => if args.length ≥ 3 then fn_208_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_204_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  pure (Value.closure 205 [x0, x1, x2, x3, x4])

def fn_204_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let x9 := args.getD 3 Value.nil
  pure (Value.closure 206 [x6, x7, x8, x9])

def fn_204_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x20 := args.getD 0 Value.nil
  let x21 := args.getD 1 Value.nil
  let x22 := args.getD 2 Value.nil
  pure (Value.closure 207 [x20, x21, x22])

def fn_204_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x33 := args.getD 0 Value.nil
  let x34 := args.getD 1 Value.nil
  pure (Value.closure 208 [x33, x34])

def fn_204_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x45 := args.getD 0 Value.nil
  pure x45

def fn_204 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_204_m1 call env args
  | 3 => fn_204_m2 call env args
  | 2 => fn_204_m3 call env args
  | 1 => fn_204_m4 call env args
  | _ => if args.length ≥ 4 then fn_204_m0 call env args
    else .error (.arity "clojure.core/partial" args.length)

def fn_240_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := Value.closure 240 env
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "java.lang.Class" "isInstance(java.lang.Object)" [a0]

def fn_240 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_240_m0 call env args
  | _ => .error (.arity "clojure.core/instance?" args.length)

def fn_217_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x1)
    fn_240 call [] [a0, a1]

def fn_217 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_217_m0 call env args
  | _ => .error (.arity "tesser.utils/doubles?" args.length)

def fn_218_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x1)
    fn_240 call [] [a0, a1]

def fn_218 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_218_m0 call env args
  | _ => .error (.arity "tesser.utils/floats?" args.length)

def fn_219_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x1)
    fn_240 call [] [a0, a1]

def fn_219 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_219_m0 call env args
  | _ => .error (.arity "tesser.utils/ints?" args.length)

def fn_220_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x1)
    fn_240 call [] [a0, a1]

def fn_220 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_220_m0 call env args
  | _ => .error (.arity "tesser.utils/longs?" args.length)

def fn_221_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x1)
    fn_240 call [] [a0, a1]

def fn_221 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_221_m0 call env args
  | _ => .error (.arity "tesser.utils/objects?" args.length)

def fn_236_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x1)
    fn_240 call [] [a0, a1]

def fn_236 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_236_m0 call env args
  | _ => .error (.arity "tesser.utils/shorts?" args.length)

def fn_194_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← ((do
      let t ← (do
      let a0 ← (pure x1)
      fn_195 call [] [a0])
      if truthy t then
        pure (Value.closure 222 [])
      else
        (do
          let t ← (do
          let a0 ← (pure x1)
          fn_236 call [] [a0])
          if truthy t then
            pure (Value.closure 234 [])
          else
            (do
              let t ← (do
              let a0 ← (pure x1)
              fn_219 call [] [a0])
              if truthy t then
                pure (Value.closure 228 [])
              else
                (do
                  let t ← (do
                  let a0 ← (pure x1)
                  fn_220 call [] [a0])
                  if truthy t then
                    pure (Value.closure 230 [])
                  else
                    (do
                      let t ← (do
                      let a0 ← (pure x1)
                      fn_218 call [] [a0])
                      if truthy t then
                        pure (Value.closure 226 [])
                      else
                        (do
                          let t ← (do
                          let a0 ← (pure x1)
                          fn_217 call [] [a0])
                          if truthy t then
                            pure (Value.closure 224 [])
                          else
                            (do
                              let t ← (do
                              let a0 ← (pure x1)
                              fn_221 call [] [a0])
                              if truthy t then
                                pure (Value.closure 232 [])
                              else
                                pure Value.nil
                            )
                        )
                    )
                )
            )
        )
    ))
    do
      let a0 ← (do
        let a0 ← (pure x2)
        let a1 ← (pure x1)
        let a2 ← (pure x0)
        fn_204 call [] [a0, a1, a2])
      let a1 ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (do
          let a0 ← (pure x1)
          Clj.countM call a0)
        let a2 ← (pure x0)
        fn_141 call [] [a0, a1, a2])
      fn_175 call [] [a0, a1]

def fn_194 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_194_m0 call env args
  | _ => .error (.arity "tesser.utils/chunk-array" args.length)

def fn_223_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c1)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x7 ← (do
      let a0 ← (pure c2)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x8 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure c0)
          Clj.countM call a0)
        let a1 ← (do
          let a0 ← (pure x7)
          let a1 ← (pure x6)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.add a0r a1r))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.minV a0r a1r))
      let a0r ← Clj.realize call a0
      liftRun (Clj.dec a0r))
    do
      let x9 ← (pure x7)
      let x10 ← (pure x5)
      let rec loop_223_3 (fuel : Nat) (x9 : Value) (x10 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            do
              let x11 ← (do
                let f ← (pure x4)
                let a0 ← (pure x10)
                let a1 ← (do
                  let a0 ← (pure c0)
                  let a1 ← (do
                    let a0 ← (pure x9)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.intCastV a0r))
                  Clj.agetM a0 a1)
                call f [a0, a1])
              (do
                let t ← (do
                let x12 ← (do
                  let a0 ← (pure x9)
                  let a1 ← (pure x8)
                  Clj.equivM call a0 a1)
                (do
                  let t ← (pure x12)
                  if truthy t then
                    pure x12
                  else
                    do
                      let a0 ← (pure x11)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r)
                ))
                if truthy t then
                  pure x11
                else
                  do
                    let a0 ← (do
                      let a0 ← (pure x9)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.inc a0r))
                    let a1 ← (pure x11)
                    loop_223_3 nfuel a0 a1
              )
      loop_223_3 1000000 x9 x10

def fn_223_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure x14)
    let a2 ← (do
      let f ← (pure x14)
      call f [])
    call (Value.closure 325 []) [a0, a1, a2]

def fn_223 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_223_m0 call env args
  | 2 => fn_223_m1 call env args
  | _ => .error (.arity "tesser.utils$reducible_slice_bytes$reify.coll_reduce" args.length)

def fn_222_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let m0 ← (pure (Value.closure 223 [x0, x1, x2]))
    pure (Value.jobj "tesser.utils$reducible_slice_bytes$reify" [("__reify", Value.mapv [(Value.str "clojure.core.protocols.CollReduce/coll_reduce", m0)])])

def fn_222 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_222_m0 call env args
  | _ => .error (.arity "tesser.utils/reducible-slice-bytes" args.length)

def fn_225_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c1)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x7 ← (do
      let a0 ← (pure c2)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x8 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure c0)
          Clj.countM call a0)
        let a1 ← (do
          let a0 ← (pure x7)
          let a1 ← (pure x6)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.add a0r a1r))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.minV a0r a1r))
      let a0r ← Clj.realize call a0
      liftRun (Clj.dec a0r))
    do
      let x9 ← (pure x7)
      let x10 ← (pure x5)
      let rec loop_225_4 (fuel : Nat) (x9 : Value) (x10 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            do
              let x11 ← (do
                let f ← (pure x4)
                let a0 ← (pure x10)
                let a1 ← (do
                  let a0 ← (pure c0)
                  let a1 ← (do
                    let a0 ← (pure x9)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.intCastV a0r))
                  Clj.agetM a0 a1)
                call f [a0, a1])
              (do
                let t ← (do
                let x12 ← (do
                  let a0 ← (pure x9)
                  let a1 ← (pure x8)
                  Clj.equivM call a0 a1)
                (do
                  let t ← (pure x12)
                  if truthy t then
                    pure x12
                  else
                    do
                      let a0 ← (pure x11)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r)
                ))
                if truthy t then
                  pure x11
                else
                  do
                    let a0 ← (do
                      let a0 ← (pure x9)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.inc a0r))
                    let a1 ← (pure x11)
                    loop_225_4 nfuel a0 a1
              )
      loop_225_4 1000000 x9 x10

def fn_225_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure x14)
    let a2 ← (do
      let f ← (pure x14)
      call f [])
    call (Value.closure 325 []) [a0, a1, a2]

def fn_225 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_225_m0 call env args
  | 2 => fn_225_m1 call env args
  | _ => .error (.arity "tesser.utils$reducible_slice_doubles$reify.coll_reduce" args.length)

def fn_224_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let m0 ← (pure (Value.closure 225 [x0, x1, x2]))
    pure (Value.jobj "tesser.utils$reducible_slice_doubles$reify" [("__reify", Value.mapv [(Value.str "clojure.core.protocols.CollReduce/coll_reduce", m0)])])

def fn_224 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_224_m0 call env args
  | _ => .error (.arity "tesser.utils/reducible-slice-doubles" args.length)

def fn_227_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c1)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x7 ← (do
      let a0 ← (pure c2)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x8 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure c0)
          Clj.countM call a0)
        let a1 ← (do
          let a0 ← (pure x7)
          let a1 ← (pure x6)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.add a0r a1r))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.minV a0r a1r))
      let a0r ← Clj.realize call a0
      liftRun (Clj.dec a0r))
    do
      let x9 ← (pure x7)
      let x10 ← (pure x5)
      let rec loop_227_5 (fuel : Nat) (x9 : Value) (x10 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            do
              let x11 ← (do
                let f ← (pure x4)
                let a0 ← (pure x10)
                let a1 ← (do
                  let a0 ← (pure c0)
                  let a1 ← (do
                    let a0 ← (pure x9)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.intCastV a0r))
                  Clj.agetM a0 a1)
                call f [a0, a1])
              (do
                let t ← (do
                let x12 ← (do
                  let a0 ← (pure x9)
                  let a1 ← (pure x8)
                  Clj.equivM call a0 a1)
                (do
                  let t ← (pure x12)
                  if truthy t then
                    pure x12
                  else
                    do
                      let a0 ← (pure x11)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r)
                ))
                if truthy t then
                  pure x11
                else
                  do
                    let a0 ← (do
                      let a0 ← (pure x9)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.inc a0r))
                    let a1 ← (pure x11)
                    loop_227_5 nfuel a0 a1
              )
      loop_227_5 1000000 x9 x10

def fn_227_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure x14)
    let a2 ← (do
      let f ← (pure x14)
      call f [])
    call (Value.closure 325 []) [a0, a1, a2]

def fn_227 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_227_m0 call env args
  | 2 => fn_227_m1 call env args
  | _ => .error (.arity "tesser.utils$reducible_slice_floats$reify.coll_reduce" args.length)

def fn_226_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let m0 ← (pure (Value.closure 227 [x0, x1, x2]))
    pure (Value.jobj "tesser.utils$reducible_slice_floats$reify" [("__reify", Value.mapv [(Value.str "clojure.core.protocols.CollReduce/coll_reduce", m0)])])

def fn_226 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_226_m0 call env args
  | _ => .error (.arity "tesser.utils/reducible-slice-floats" args.length)

def fn_229_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c1)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x7 ← (do
      let a0 ← (pure c2)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x8 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure c0)
          Clj.countM call a0)
        let a1 ← (do
          let a0 ← (pure x7)
          let a1 ← (pure x6)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.add a0r a1r))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.minV a0r a1r))
      let a0r ← Clj.realize call a0
      liftRun (Clj.dec a0r))
    do
      let x9 ← (pure x7)
      let x10 ← (pure x5)
      let rec loop_229_6 (fuel : Nat) (x9 : Value) (x10 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            do
              let x11 ← (do
                let f ← (pure x4)
                let a0 ← (pure x10)
                let a1 ← (do
                  let a0 ← (pure c0)
                  let a1 ← (do
                    let a0 ← (pure x9)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.intCastV a0r))
                  Clj.agetM a0 a1)
                call f [a0, a1])
              (do
                let t ← (do
                let x12 ← (do
                  let a0 ← (pure x9)
                  let a1 ← (pure x8)
                  Clj.equivM call a0 a1)
                (do
                  let t ← (pure x12)
                  if truthy t then
                    pure x12
                  else
                    do
                      let a0 ← (pure x11)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r)
                ))
                if truthy t then
                  pure x11
                else
                  do
                    let a0 ← (do
                      let a0 ← (pure x9)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.inc a0r))
                    let a1 ← (pure x11)
                    loop_229_6 nfuel a0 a1
              )
      loop_229_6 1000000 x9 x10

def fn_229_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure x14)
    let a2 ← (do
      let f ← (pure x14)
      call f [])
    call (Value.closure 325 []) [a0, a1, a2]

def fn_229 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_229_m0 call env args
  | 2 => fn_229_m1 call env args
  | _ => .error (.arity "tesser.utils$reducible_slice_ints$reify.coll_reduce" args.length)

def fn_228_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let m0 ← (pure (Value.closure 229 [x0, x1, x2]))
    pure (Value.jobj "tesser.utils$reducible_slice_ints$reify" [("__reify", Value.mapv [(Value.str "clojure.core.protocols.CollReduce/coll_reduce", m0)])])

def fn_228 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_228_m0 call env args
  | _ => .error (.arity "tesser.utils/reducible-slice-ints" args.length)

def fn_231_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c1)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x7 ← (do
      let a0 ← (pure c2)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x8 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure c0)
          Clj.countM call a0)
        let a1 ← (do
          let a0 ← (pure x7)
          let a1 ← (pure x6)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.add a0r a1r))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.minV a0r a1r))
      let a0r ← Clj.realize call a0
      liftRun (Clj.dec a0r))
    do
      let x9 ← (pure x7)
      let x10 ← (pure x5)
      let rec loop_231_7 (fuel : Nat) (x9 : Value) (x10 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            do
              let x11 ← (do
                let f ← (pure x4)
                let a0 ← (pure x10)
                let a1 ← (do
                  let a0 ← (pure c0)
                  let a1 ← (do
                    let a0 ← (pure x9)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.intCastV a0r))
                  Clj.agetM a0 a1)
                call f [a0, a1])
              (do
                let t ← (do
                let x12 ← (do
                  let a0 ← (pure x9)
                  let a1 ← (pure x8)
                  Clj.equivM call a0 a1)
                (do
                  let t ← (pure x12)
                  if truthy t then
                    pure x12
                  else
                    do
                      let a0 ← (pure x11)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r)
                ))
                if truthy t then
                  pure x11
                else
                  do
                    let a0 ← (do
                      let a0 ← (pure x9)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.inc a0r))
                    let a1 ← (pure x11)
                    loop_231_7 nfuel a0 a1
              )
      loop_231_7 1000000 x9 x10

def fn_231_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure x14)
    let a2 ← (do
      let f ← (pure x14)
      call f [])
    call (Value.closure 325 []) [a0, a1, a2]

def fn_231 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_231_m0 call env args
  | 2 => fn_231_m1 call env args
  | _ => .error (.arity "tesser.utils$reducible_slice_longs$reify.coll_reduce" args.length)

def fn_230_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let m0 ← (pure (Value.closure 231 [x0, x1, x2]))
    pure (Value.jobj "tesser.utils$reducible_slice_longs$reify" [("__reify", Value.mapv [(Value.str "clojure.core.protocols.CollReduce/coll_reduce", m0)])])

def fn_230 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_230_m0 call env args
  | _ => .error (.arity "tesser.utils/reducible-slice-longs" args.length)

def fn_233_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c1)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x7 ← (do
      let a0 ← (pure c2)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x8 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure c0)
          Clj.countM call a0)
        let a1 ← (do
          let a0 ← (pure x7)
          let a1 ← (pure x6)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.add a0r a1r))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.minV a0r a1r))
      let a0r ← Clj.realize call a0
      liftRun (Clj.dec a0r))
    do
      let x9 ← (pure x7)
      let x10 ← (pure x5)
      let rec loop_233_8 (fuel : Nat) (x9 : Value) (x10 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            do
              let x11 ← (do
                let f ← (pure x4)
                let a0 ← (pure x10)
                let a1 ← (do
                  let a0 ← (pure c0)
                  let a1 ← (do
                    let a0 ← (pure x9)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.intCastV a0r))
                  Clj.agetM a0 a1)
                call f [a0, a1])
              (do
                let t ← (do
                let x12 ← (do
                  let a0 ← (pure x9)
                  let a1 ← (pure x8)
                  Clj.equivM call a0 a1)
                (do
                  let t ← (pure x12)
                  if truthy t then
                    pure x12
                  else
                    do
                      let a0 ← (pure x11)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r)
                ))
                if truthy t then
                  pure x11
                else
                  do
                    let a0 ← (do
                      let a0 ← (pure x9)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.inc a0r))
                    let a1 ← (pure x11)
                    loop_233_8 nfuel a0 a1
              )
      loop_233_8 1000000 x9 x10

def fn_233_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure x14)
    let a2 ← (do
      let f ← (pure x14)
      call f [])
    call (Value.closure 325 []) [a0, a1, a2]

def fn_233 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_233_m0 call env args
  | 2 => fn_233_m1 call env args
  | _ => .error (.arity "tesser.utils$reducible_slice_objects$reify.coll_reduce" args.length)

def fn_232_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let m0 ← (pure (Value.closure 233 [x0, x1, x2]))
    pure (Value.jobj "tesser.utils$reducible_slice_objects$reify" [("__reify", Value.mapv [(Value.str "clojure.core.protocols.CollReduce/coll_reduce", m0)])])

def fn_232 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_232_m0 call env args
  | _ => .error (.arity "tesser.utils/reducible-slice-objects" args.length)

def fn_235_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c1)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x7 ← (do
      let a0 ← (pure c2)
      let a0r ← Clj.realize call a0
      liftRun (Clj.longCastV a0r))
    let x8 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure c0)
          Clj.countM call a0)
        let a1 ← (do
          let a0 ← (pure x7)
          let a1 ← (pure x6)
          let a0r ← Clj.realize call a0
          let a1r ← Clj.realize call a1
          liftRun (Clj.add a0r a1r))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.minV a0r a1r))
      let a0r ← Clj.realize call a0
      liftRun (Clj.dec a0r))
    do
      let x9 ← (pure x7)
      let x10 ← (pure x5)
      let rec loop_235_9 (fuel : Nat) (x9 : Value) (x10 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            do
              let x11 ← (do
                let f ← (pure x4)
                let a0 ← (pure x10)
                let a1 ← (do
                  let a0 ← (pure c0)
                  let a1 ← (do
                    let a0 ← (pure x9)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.intCastV a0r))
                  Clj.agetM a0 a1)
                call f [a0, a1])
              (do
                let t ← (do
                let x12 ← (do
                  let a0 ← (pure x9)
                  let a1 ← (pure x8)
                  Clj.equivM call a0 a1)
                (do
                  let t ← (pure x12)
                  if truthy t then
                    pure x12
                  else
                    do
                      let a0 ← (pure x11)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r)
                ))
                if truthy t then
                  pure x11
                else
                  do
                    let a0 ← (do
                      let a0 ← (pure x9)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.inc a0r))
                    let a1 ← (pure x11)
                    loop_235_9 nfuel a0 a1
              )
      loop_235_9 1000000 x9 x10

def fn_235_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure x14)
    let a2 ← (do
      let f ← (pure x14)
      call f [])
    call (Value.closure 325 []) [a0, a1, a2]

def fn_235 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_235_m0 call env args
  | 2 => fn_235_m1 call env args
  | _ => .error (.arity "tesser.utils$reducible_slice_shorts$reify.coll_reduce" args.length)

def fn_234_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let m0 ← (pure (Value.closure 235 [x0, x1, x2]))
    pure (Value.jobj "tesser.utils$reducible_slice_shorts$reify" [("__reify", Value.mapv [(Value.str "clojure.core.protocols.CollReduce/coll_reduce", m0)])])

def fn_234 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_234_m0 call env args
  | _ => .error (.arity "tesser.utils/reducible-slice-shorts" args.length)

def fn_244_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x6)
      Clj.fieldM t "chunks")
    pure x0

def fn_244 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_244_m0 call env args
  | _ => .error (.arity "jepsen.history.core.Chunked.chunks" args.length)

def fn_245_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x245 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x245)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x245)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x245)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x245)
      Clj.fieldM t "chunks")
    pure x3

def fn_245 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_245_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.chunks" args.length)

def fn_246_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x259 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x259)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x259)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x259)
      Clj.fieldM t "refs")
    pure x259

def fn_246 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_246_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.chunks" args.length)

def fn_247_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
        fn_132 call [] [a0])
      let a2 ← (pure x4)
      let a3 ← (pure x1)
      fn_145 call [] [a0, a1, a2, a3]

def fn_247 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_247_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.reduce" args.length)

def fn_248_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_248 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_248_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.iterator" args.length)

def fn_250_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let c2 := env.getD 0 Value.nil
  do
    let a0 ← (pure c2)
    let a1 ← (pure x4)
    let a2 ← (pure x5)
    Clj.reduceM call a0 a1 a2

def fn_250 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_250_m0 call env args
  | _ => .error (.arity "jepsen.history.core.Chunked$fn" args.length)

def fn_249_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  let x3 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x1)
      Clj.fieldM t "chunks")
    do
      let a0 ← (pure (Value.closure 250 [x2]))
      let a1 ← (pure x3)
      let a2 ← (pure x0)
      Clj.reduceM call a0 a1 a2

def fn_249 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_249_m0 call env args
  | _ => .error (.arity "jepsen.history.core.Chunked.reduce" args.length)

def fn_251_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x6)
      Clj.fieldM t "chunks")
    pure x0

def fn_251 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_251_m0 call env args
  | _ => .error (.arity "jepsen.history.core.Chunked.chunks" args.length)

def fn_252_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x298 := args.getD 0 Value.nil
  let x299 := args.getD 1 Value.nil
  let x300 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x298)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x298)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x298)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x298)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x298)
      let a0 ← (pure x299)
      let a1 ← (pure x300)
      Clj.jvirt call t "clojure.lang.IPersistentVector" "assocN(int,java.lang.Object)" [a0, a1]

def fn_252 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_252_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.assoc" args.length)

def fn_253_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x113 := args.getD 0 Value.nil
  let x114 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x113)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x113)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x113)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x113)
      Clj.fieldM t "chunks")
    do
      let a0 ← (pure (Value.long (-1)))
      let a1 ← (pure x114)
      let a2 ← (do
        let t ← (pure x113)
        Clj.jvirt call t "clojure.lang.Counted" "count()" [])
      liftRun (Clj.cmpChain Clj.lt [a0, a1, a2])

def fn_253 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_253_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.containsKey" args.length)

def fn_254_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x57 := args.getD 0 Value.nil
  let x58 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x57)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x57)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x57)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x57)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x57)
      let a0 ← (pure x58)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0]

def fn_254 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_254_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.entryAt" args.length)

def fn_255_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x158 := args.getD 0 Value.nil
  let x159 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x158)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x158)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x158)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x158)
      Clj.fieldM t "chunks")
    do
      let x160 ← (do
        let a0 ← (pure x159)
        Clj.countM call a0)
      do
        let x161 ← (pure x160)
        do
          let cx ← (pure x161)
          (do
            let ct ← (pure (Value.long 0))
            if Clj.equiv cx ct then
              do
                let t ← (pure x158)
                Clj.jvirt call t "clojure.lang.IFn" "invoke()" []
            else
              (do
                let ct ← (pure (Value.long 1))
                if Clj.equiv cx ct then
                  do
                    let t ← (pure x158)
                    let a0 ← (do
                      let a0 ← (pure x159)
                      let a1 ← (pure (Value.long 0))
                      Clj.nthM call a0 a1)
                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object)" [a0]
                else
                  (do
                    let ct ← (pure (Value.long 2))
                    if Clj.equiv cx ct then
                      do
                        let t ← (pure x158)
                        let a0 ← (do
                          let a0 ← (pure x159)
                          let a1 ← (pure (Value.long 0))
                          Clj.nthM call a0 a1)
                        let a1 ← (do
                          let a0 ← (pure x159)
                          let a1 ← (pure (Value.long 1))
                          Clj.nthM call a0 a1)
                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object)" [a0, a1]
                    else
                      (do
                        let ct ← (pure (Value.long 3))
                        if Clj.equiv cx ct then
                          do
                            let t ← (pure x158)
                            let a0 ← (do
                              let a0 ← (pure x159)
                              let a1 ← (pure (Value.long 0))
                              Clj.nthM call a0 a1)
                            let a1 ← (do
                              let a0 ← (pure x159)
                              let a1 ← (pure (Value.long 1))
                              Clj.nthM call a0 a1)
                            let a2 ← (do
                              let a0 ← (pure x159)
                              let a1 ← (pure (Value.long 2))
                              Clj.nthM call a0 a1)
                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2]
                        else
                          (do
                            let ct ← (pure (Value.long 4))
                            if Clj.equiv cx ct then
                              do
                                let t ← (pure x158)
                                let a0 ← (do
                                  let a0 ← (pure x159)
                                  let a1 ← (pure (Value.long 0))
                                  Clj.nthM call a0 a1)
                                let a1 ← (do
                                  let a0 ← (pure x159)
                                  let a1 ← (pure (Value.long 1))
                                  Clj.nthM call a0 a1)
                                let a2 ← (do
                                  let a0 ← (pure x159)
                                  let a1 ← (pure (Value.long 2))
                                  Clj.nthM call a0 a1)
                                let a3 ← (do
                                  let a0 ← (pure x159)
                                  let a1 ← (pure (Value.long 3))
                                  Clj.nthM call a0 a1)
                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3]
                            else
                              (do
                                let ct ← (pure (Value.long 5))
                                if Clj.equiv cx ct then
                                  do
                                    let t ← (pure x158)
                                    let a0 ← (do
                                      let a0 ← (pure x159)
                                      let a1 ← (pure (Value.long 0))
                                      Clj.nthM call a0 a1)
                                    let a1 ← (do
                                      let a0 ← (pure x159)
                                      let a1 ← (pure (Value.long 1))
                                      Clj.nthM call a0 a1)
                                    let a2 ← (do
                                      let a0 ← (pure x159)
                                      let a1 ← (pure (Value.long 2))
                                      Clj.nthM call a0 a1)
                                    let a3 ← (do
                                      let a0 ← (pure x159)
                                      let a1 ← (pure (Value.long 3))
                                      Clj.nthM call a0 a1)
                                    let a4 ← (do
                                      let a0 ← (pure x159)
                                      let a1 ← (pure (Value.long 4))
                                      Clj.nthM call a0 a1)
                                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4]
                                else
                                  (do
                                    let ct ← (pure (Value.long 6))
                                    if Clj.equiv cx ct then
                                      do
                                        let t ← (pure x158)
                                        let a0 ← (do
                                          let a0 ← (pure x159)
                                          let a1 ← (pure (Value.long 0))
                                          Clj.nthM call a0 a1)
                                        let a1 ← (do
                                          let a0 ← (pure x159)
                                          let a1 ← (pure (Value.long 1))
                                          Clj.nthM call a0 a1)
                                        let a2 ← (do
                                          let a0 ← (pure x159)
                                          let a1 ← (pure (Value.long 2))
                                          Clj.nthM call a0 a1)
                                        let a3 ← (do
                                          let a0 ← (pure x159)
                                          let a1 ← (pure (Value.long 3))
                                          Clj.nthM call a0 a1)
                                        let a4 ← (do
                                          let a0 ← (pure x159)
                                          let a1 ← (pure (Value.long 4))
                                          Clj.nthM call a0 a1)
                                        let a5 ← (do
                                          let a0 ← (pure x159)
                                          let a1 ← (pure (Value.long 5))
                                          Clj.nthM call a0 a1)
                                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5]
                                    else
                                      (do
                                        let ct ← (pure (Value.long 7))
                                        if Clj.equiv cx ct then
                                          do
                                            let t ← (pure x158)
                                            let a0 ← (do
                                              let a0 ← (pure x159)
                                              let a1 ← (pure (Value.long 0))
                                              Clj.nthM call a0 a1)
                                            let a1 ← (do
                                              let a0 ← (pure x159)
                                              let a1 ← (pure (Value.long 1))
                                              Clj.nthM call a0 a1)
                                            let a2 ← (do
                                              let a0 ← (pure x159)
                                              let a1 ← (pure (Value.long 2))
                                              Clj.nthM call a0 a1)
                                            let a3 ← (do
                                              let a0 ← (pure x159)
                                              let a1 ← (pure (Value.long 3))
                                              Clj.nthM call a0 a1)
                                            let a4 ← (do
                                              let a0 ← (pure x159)
                                              let a1 ← (pure (Value.long 4))
                                              Clj.nthM call a0 a1)
                                            let a5 ← (do
                                              let a0 ← (pure x159)
                                              let a1 ← (pure (Value.long 5))
                                              Clj.nthM call a0 a1)
                                            let a6 ← (do
                                              let a0 ← (pure x159)
                                              let a1 ← (pure (Value.long 6))
                                              Clj.nthM call a0 a1)
                                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6]
                                        else
                                          (do
                                            let ct ← (pure (Value.long 8))
                                            if Clj.equiv cx ct then
                                              do
                                                let t ← (pure x158)
                                                let a0 ← (do
                                                  let a0 ← (pure x159)
                                                  let a1 ← (pure (Value.long 0))
                                                  Clj.nthM call a0 a1)
                                                let a1 ← (do
                                                  let a0 ← (pure x159)
                                                  let a1 ← (pure (Value.long 1))
                                                  Clj.nthM call a0 a1)
                                                let a2 ← (do
                                                  let a0 ← (pure x159)
                                                  let a1 ← (pure (Value.long 2))
                                                  Clj.nthM call a0 a1)
                                                let a3 ← (do
                                                  let a0 ← (pure x159)
                                                  let a1 ← (pure (Value.long 3))
                                                  Clj.nthM call a0 a1)
                                                let a4 ← (do
                                                  let a0 ← (pure x159)
                                                  let a1 ← (pure (Value.long 4))
                                                  Clj.nthM call a0 a1)
                                                let a5 ← (do
                                                  let a0 ← (pure x159)
                                                  let a1 ← (pure (Value.long 5))
                                                  Clj.nthM call a0 a1)
                                                let a6 ← (do
                                                  let a0 ← (pure x159)
                                                  let a1 ← (pure (Value.long 6))
                                                  Clj.nthM call a0 a1)
                                                let a7 ← (do
                                                  let a0 ← (pure x159)
                                                  let a1 ← (pure (Value.long 7))
                                                  Clj.nthM call a0 a1)
                                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7]
                                            else
                                              (do
                                                let ct ← (pure (Value.long 9))
                                                if Clj.equiv cx ct then
                                                  do
                                                    let t ← (pure x158)
                                                    let a0 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 0))
                                                      Clj.nthM call a0 a1)
                                                    let a1 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 1))
                                                      Clj.nthM call a0 a1)
                                                    let a2 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 2))
                                                      Clj.nthM call a0 a1)
                                                    let a3 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 3))
                                                      Clj.nthM call a0 a1)
                                                    let a4 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 4))
                                                      Clj.nthM call a0 a1)
                                                    let a5 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 5))
                                                      Clj.nthM call a0 a1)
                                                    let a6 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 6))
                                                      Clj.nthM call a0 a1)
                                                    let a7 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 7))
                                                      Clj.nthM call a0 a1)
                                                    let a8 ← (do
                                                      let a0 ← (pure x159)
                                                      let a1 ← (pure (Value.long 8))
                                                      Clj.nthM call a0 a1)
                                                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8]
                                                else
                                                  (do
                                                    let ct ← (pure (Value.long 10))
                                                    if Clj.equiv cx ct then
                                                      do
                                                        let t ← (pure x158)
                                                        let a0 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 0))
                                                          Clj.nthM call a0 a1)
                                                        let a1 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 1))
                                                          Clj.nthM call a0 a1)
                                                        let a2 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 2))
                                                          Clj.nthM call a0 a1)
                                                        let a3 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 3))
                                                          Clj.nthM call a0 a1)
                                                        let a4 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 4))
                                                          Clj.nthM call a0 a1)
                                                        let a5 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 5))
                                                          Clj.nthM call a0 a1)
                                                        let a6 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 6))
                                                          Clj.nthM call a0 a1)
                                                        let a7 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 7))
                                                          Clj.nthM call a0 a1)
                                                        let a8 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 8))
                                                          Clj.nthM call a0 a1)
                                                        let a9 ← (do
                                                          let a0 ← (pure x159)
                                                          let a1 ← (pure (Value.long 9))
                                                          Clj.nthM call a0 a1)
                                                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
                                                    else
                                                      (do
                                                        let ct ← (pure (Value.long 11))
                                                        if Clj.equiv cx ct then
                                                          do
                                                            let t ← (pure x158)
                                                            let a0 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 0))
                                                              Clj.nthM call a0 a1)
                                                            let a1 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 1))
                                                              Clj.nthM call a0 a1)
                                                            let a2 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 2))
                                                              Clj.nthM call a0 a1)
                                                            let a3 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 3))
                                                              Clj.nthM call a0 a1)
                                                            let a4 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 4))
                                                              Clj.nthM call a0 a1)
                                                            let a5 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 5))
                                                              Clj.nthM call a0 a1)
                                                            let a6 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 6))
                                                              Clj.nthM call a0 a1)
                                                            let a7 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 7))
                                                              Clj.nthM call a0 a1)
                                                            let a8 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 8))
                                                              Clj.nthM call a0 a1)
                                                            let a9 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 9))
                                                              Clj.nthM call a0 a1)
                                                            let a10 ← (do
                                                              let a0 ← (pure x159)
                                                              let a1 ← (pure (Value.long 10))
                                                              Clj.nthM call a0 a1)
                                                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
                                                        else
                                                          (do
                                                            let ct ← (pure (Value.long 12))
                                                            if Clj.equiv cx ct then
                                                              do
                                                                let t ← (pure x158)
                                                                let a0 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  Clj.nthM call a0 a1)
                                                                let a1 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 1))
                                                                  Clj.nthM call a0 a1)
                                                                let a2 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 2))
                                                                  Clj.nthM call a0 a1)
                                                                let a3 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 3))
                                                                  Clj.nthM call a0 a1)
                                                                let a4 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 4))
                                                                  Clj.nthM call a0 a1)
                                                                let a5 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 5))
                                                                  Clj.nthM call a0 a1)
                                                                let a6 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 6))
                                                                  Clj.nthM call a0 a1)
                                                                let a7 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 7))
                                                                  Clj.nthM call a0 a1)
                                                                let a8 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 8))
                                                                  Clj.nthM call a0 a1)
                                                                let a9 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 9))
                                                                  Clj.nthM call a0 a1)
                                                                let a10 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 10))
                                                                  Clj.nthM call a0 a1)
                                                                let a11 ← (do
                                                                  let a0 ← (pure x159)
                                                                  let a1 ← (pure (Value.long 11))
                                                                  Clj.nthM call a0 a1)
                                                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
                                                            else
                                                              (do
                                                                let ct ← (pure (Value.long 13))
                                                                if Clj.equiv cx ct then
                                                                  do
                                                                    let t ← (pure x158)
                                                                    let a0 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      Clj.nthM call a0 a1)
                                                                    let a1 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 1))
                                                                      Clj.nthM call a0 a1)
                                                                    let a2 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 2))
                                                                      Clj.nthM call a0 a1)
                                                                    let a3 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 3))
                                                                      Clj.nthM call a0 a1)
                                                                    let a4 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 4))
                                                                      Clj.nthM call a0 a1)
                                                                    let a5 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 5))
                                                                      Clj.nthM call a0 a1)
                                                                    let a6 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 6))
                                                                      Clj.nthM call a0 a1)
                                                                    let a7 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 7))
                                                                      Clj.nthM call a0 a1)
                                                                    let a8 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 8))
                                                                      Clj.nthM call a0 a1)
                                                                    let a9 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 9))
                                                                      Clj.nthM call a0 a1)
                                                                    let a10 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 10))
                                                                      Clj.nthM call a0 a1)
                                                                    let a11 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 11))
                                                                      Clj.nthM call a0 a1)
                                                                    let a12 ← (do
                                                                      let a0 ← (pure x159)
                                                                      let a1 ← (pure (Value.long 12))
                                                                      Clj.nthM call a0 a1)
                                                                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
                                                                else
                                                                  (do
                                                                    let ct ← (pure (Value.long 14))
                                                                    if Clj.equiv cx ct then
                                                                      do
                                                                        let t ← (pure x158)
                                                                        let a0 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          Clj.nthM call a0 a1)
                                                                        let a1 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 1))
                                                                          Clj.nthM call a0 a1)
                                                                        let a2 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 2))
                                                                          Clj.nthM call a0 a1)
                                                                        let a3 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 3))
                                                                          Clj.nthM call a0 a1)
                                                                        let a4 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 4))
                                                                          Clj.nthM call a0 a1)
                                                                        let a5 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 5))
                                                                          Clj.nthM call a0 a1)
                                                                        let a6 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 6))
                                                                          Clj.nthM call a0 a1)
                                                                        let a7 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 7))
                                                                          Clj.nthM call a0 a1)
                                                                        let a8 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 8))
                                                                          Clj.nthM call a0 a1)
                                                                        let a9 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 9))
                                                                          Clj.nthM call a0 a1)
                                                                        let a10 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 10))
                                                                          Clj.nthM call a0 a1)
                                                                        let a11 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 11))
                                                                          Clj.nthM call a0 a1)
                                                                        let a12 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 12))
                                                                          Clj.nthM call a0 a1)
                                                                        let a13 ← (do
                                                                          let a0 ← (pure x159)
                                                                          let a1 ← (pure (Value.long 13))
                                                                          Clj.nthM call a0 a1)
                                                                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]
                                                                    else
                                                                      (do
                                                                        let ct ← (pure (Value.long 15))
                                                                        if Clj.equiv cx ct then
                                                                          do
                                                                            let t ← (pure x158)
                                                                            let a0 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 0))
                                                                              Clj.nthM call a0 a1)
                                                                            let a1 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 1))
                                                                              Clj.nthM call a0 a1)
                                                                            let a2 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 2))
                                                                              Clj.nthM call a0 a1)
                                                                            let a3 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 3))
                                                                              Clj.nthM call a0 a1)
                                                                            let a4 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 4))
                                                                              Clj.nthM call a0 a1)
                                                                            let a5 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 5))
                                                                              Clj.nthM call a0 a1)
                                                                            let a6 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 6))
                                                                              Clj.nthM call a0 a1)
                                                                            let a7 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 7))
                                                                              Clj.nthM call a0 a1)
                                                                            let a8 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 8))
                                                                              Clj.nthM call a0 a1)
                                                                            let a9 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 9))
                                                                              Clj.nthM call a0 a1)
                                                                            let a10 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 10))
                                                                              Clj.nthM call a0 a1)
                                                                            let a11 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 11))
                                                                              Clj.nthM call a0 a1)
                                                                            let a12 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 12))
                                                                              Clj.nthM call a0 a1)
                                                                            let a13 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 13))
                                                                              Clj.nthM call a0 a1)
                                                                            let a14 ← (do
                                                                              let a0 ← (pure x159)
                                                                              let a1 ← (pure (Value.long 14))
                                                                              Clj.nthM call a0 a1)
                                                                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]
                                                                        else
                                                                          (do
                                                                            let ct ← (pure (Value.long 16))
                                                                            if Clj.equiv cx ct then
                                                                              do
                                                                                let t ← (pure x158)
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a1 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 1))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a2 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 2))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a3 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 3))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a4 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 4))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a5 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 5))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a6 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 6))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a7 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 7))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a8 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 8))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a9 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 9))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a10 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 10))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a11 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 11))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a12 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 12))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a13 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 13))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a14 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 14))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a15 ← (do
                                                                                  let a0 ← (pure x159)
                                                                                  let a1 ← (pure (Value.long 15))
                                                                                  Clj.nthM call a0 a1)
                                                                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
                                                                            else
                                                                              (do
                                                                                let ct ← (pure (Value.long 17))
                                                                                if Clj.equiv cx ct then
                                                                                  do
                                                                                    let t ← (pure x158)
                                                                                    let a0 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 0))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a1 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 1))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a2 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 2))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a3 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 3))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a4 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 4))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a5 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 5))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a6 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 6))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a7 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 7))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a8 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 8))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a9 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 9))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a10 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 10))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a11 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 11))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a12 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 12))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a13 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 13))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a14 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 14))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a15 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 15))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a16 ← (do
                                                                                      let a0 ← (pure x159)
                                                                                      let a1 ← (pure (Value.long 16))
                                                                                      Clj.nthM call a0 a1)
                                                                                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]
                                                                                else
                                                                                  (do
                                                                                    let ct ← (pure (Value.long 18))
                                                                                    if Clj.equiv cx ct then
                                                                                      do
                                                                                        let t ← (pure x158)
                                                                                        let a0 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 0))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a1 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 1))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a2 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 2))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a3 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 3))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a4 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 4))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a5 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 5))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a6 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 6))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a7 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 7))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a8 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 8))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a9 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 9))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a10 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 10))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a11 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 11))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a12 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 12))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a13 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 13))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a14 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 14))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a15 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 15))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a16 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 16))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a17 ← (do
                                                                                          let a0 ← (pure x159)
                                                                                          let a1 ← (pure (Value.long 17))
                                                                                          Clj.nthM call a0 a1)
                                                                                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]
                                                                                    else
                                                                                      (do
                                                                                        let ct ← (pure (Value.long 19))
                                                                                        if Clj.equiv cx ct then
                                                                                          do
                                                                                            let t ← (pure x158)
                                                                                            let a0 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 0))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a1 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 1))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a2 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 2))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a3 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 3))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a4 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 4))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a5 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 5))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a6 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 6))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a7 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 7))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a8 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 8))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a9 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 9))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a10 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 10))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a11 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 11))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a12 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 12))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a13 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 13))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a14 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 14))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a15 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 15))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a16 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 16))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a17 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 17))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a18 ← (do
                                                                                              let a0 ← (pure x159)
                                                                                              let a1 ← (pure (Value.long 18))
                                                                                              Clj.nthM call a0 a1)
                                                                                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18]
                                                                                        else
                                                                                          (do
                                                                                            let ct ← (pure (Value.long 20))
                                                                                            if Clj.equiv cx ct then
                                                                                              do
                                                                                                let t ← (pure x158)
                                                                                                let a0 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 0))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a1 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 1))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a2 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 2))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a3 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 3))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a4 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 4))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a5 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 5))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a6 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 6))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a7 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 7))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a8 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 8))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a9 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 9))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a10 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 10))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a11 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 11))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a12 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 12))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a13 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 13))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a14 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 14))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a15 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 15))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a16 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 16))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a17 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 17))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a18 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 18))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a19 ← (do
                                                                                                  let a0 ← (pure x159)
                                                                                                  let a1 ← (pure (Value.long 19))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]
                                                                                            else
                                                                                              do
                                                                                                let x ← (do
                                                                                                  let a0 ← (do
                                                                                                    let a0 ← (pure (Value.str "No matching clause: "))
                                                                                                    let a1 ← (pure x161)
                                                                                                    let a0r ← Clj.realize call a0
                                                                                                    let a1r ← Clj.realize call a1
                                                                                                    liftRun (Clj.strV [a0r, a1r]))
                                                                                                  pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0))
                                                                                                Clj.throwV x
                                                                                          )
                                                                                      )
                                                                                  )
                                                                              )
                                                                          )
                                                                      )
                                                                  )
                                                              )
                                                          )
                                                      )
                                                  )
                                              )
                                          )
                                      )
                                  )
                              )
                          )
                      )
                  )
              )
          )

def fn_255 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_255_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.applyTo" args.length)

def fn_256_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let x9 := args.getD 3 Value.nil
  let x10 := args.getD 4 Value.nil
  let x11 := args.getD 5 Value.nil
  let x12 := args.getD 6 Value.nil
  let x13 := args.getD 7 Value.nil
  let x14 := args.getD 8 Value.nil
  let x15 := args.getD 9 Value.nil
  let x16 := args.getD 10 Value.nil
  let x17 := args.getD 11 Value.nil
  let x18 := args.getD 12 Value.nil
  let x19 := args.getD 13 Value.nil
  do
    let x0 ← (do
      let t ← (pure x6)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x6)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x6)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x6)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (13)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x20 := args.getD 0 Value.nil
  let x21 := args.getD 1 Value.nil
  let x22 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x20)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x20)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x20)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x20)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x20)
      let a0 ← (pure x21)
      let a1 ← (pure x22)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]

def fn_256_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x26 := args.getD 0 Value.nil
  let x27 := args.getD 1 Value.nil
  let x28 := args.getD 2 Value.nil
  let x29 := args.getD 3 Value.nil
  let x30 := args.getD 4 Value.nil
  let x31 := args.getD 5 Value.nil
  let x32 := args.getD 6 Value.nil
  let x33 := args.getD 7 Value.nil
  let x34 := args.getD 8 Value.nil
  do
    let x0 ← (do
      let t ← (pure x26)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x26)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x26)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x26)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (8)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x35 := args.getD 0 Value.nil
  let x36 := args.getD 1 Value.nil
  let x37 := args.getD 2 Value.nil
  let x38 := args.getD 3 Value.nil
  let x39 := args.getD 4 Value.nil
  let x40 := args.getD 5 Value.nil
  let x41 := args.getD 6 Value.nil
  let x42 := args.getD 7 Value.nil
  let x43 := args.getD 8 Value.nil
  let x44 := args.getD 9 Value.nil
  let x45 := args.getD 10 Value.nil
  let x46 := args.getD 11 Value.nil
  let x47 := args.getD 12 Value.nil
  let x48 := args.getD 13 Value.nil
  let x49 := args.getD 14 Value.nil
  let x50 := args.getD 15 Value.nil
  let x51 := args.getD 16 Value.nil
  let x52 := args.getD 17 Value.nil
  let x53 := args.getD 18 Value.nil
  let x54 := args.getD 19 Value.nil
  let x55 := args.getD 20 Value.nil
  do
    let x0 ← (do
      let t ← (pure x35)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x35)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x35)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x35)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (20)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x59 := args.getD 0 Value.nil
  let x60 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x59)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x59)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x59)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x59)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x59)
      let a0 ← (pure x60)
      let a1 ← (pure Value.nil)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]

def fn_256_m5 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x61 := args.getD 0 Value.nil
  let x62 := args.getD 1 Value.nil
  let x63 := args.getD 2 Value.nil
  let x64 := args.getD 3 Value.nil
  let x65 := args.getD 4 Value.nil
  let x66 := args.getD 5 Value.nil
  let x67 := args.getD 6 Value.nil
  let x68 := args.getD 7 Value.nil
  let x69 := args.getD 8 Value.nil
  let x70 := args.getD 9 Value.nil
  let x71 := args.getD 10 Value.nil
  let x72 := args.getD 11 Value.nil
  let x73 := args.getD 12 Value.nil
  let x74 := args.getD 13 Value.nil
  let x75 := args.getD 14 Value.nil
  let x76 := args.getD 15 Value.nil
  let x77 := args.getD 16 Value.nil
  do
    let x0 ← (do
      let t ← (pure x61)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x61)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x61)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x61)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (16)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m6 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x78 := args.getD 0 Value.nil
  let x79 := args.getD 1 Value.nil
  let x80 := args.getD 2 Value.nil
  let x81 := args.getD 3 Value.nil
  let x82 := args.getD 4 Value.nil
  let x83 := args.getD 5 Value.nil
  let x84 := args.getD 6 Value.nil
  do
    let x0 ← (do
      let t ← (pure x78)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x78)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x78)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x78)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (6)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m7 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x85 := args.getD 0 Value.nil
  let x86 := args.getD 1 Value.nil
  let x87 := args.getD 2 Value.nil
  let x88 := args.getD 3 Value.nil
  let x89 := args.getD 4 Value.nil
  let x90 := args.getD 5 Value.nil
  let x91 := args.getD 6 Value.nil
  let x92 := args.getD 7 Value.nil
  do
    let x0 ← (do
      let t ← (pure x85)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x85)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x85)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x85)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (7)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m8 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x96 := args.getD 0 Value.nil
  let x97 := args.getD 1 Value.nil
  let x98 := args.getD 2 Value.nil
  let x99 := args.getD 3 Value.nil
  let x100 := args.getD 4 Value.nil
  let x101 := args.getD 5 Value.nil
  let x102 := args.getD 6 Value.nil
  let x103 := args.getD 7 Value.nil
  let x104 := args.getD 8 Value.nil
  let x105 := args.getD 9 Value.nil
  let x106 := args.getD 10 Value.nil
  let x107 := args.getD 11 Value.nil
  let x108 := args.getD 12 Value.nil
  let x109 := args.getD 13 Value.nil
  let x110 := args.getD 14 Value.nil
  do
    let x0 ← (do
      let t ← (pure x96)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x96)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x96)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x96)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (14)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m9 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x115 := args.getD 0 Value.nil
  let x116 := args.getD 1 Value.nil
  let x117 := args.getD 2 Value.nil
  let x118 := args.getD 3 Value.nil
  let x119 := args.getD 4 Value.nil
  let x120 := args.getD 5 Value.nil
  let x121 := args.getD 6 Value.nil
  let x122 := args.getD 7 Value.nil
  let x123 := args.getD 8 Value.nil
  let x124 := args.getD 9 Value.nil
  let x125 := args.getD 10 Value.nil
  let x126 := args.getD 11 Value.nil
  let x127 := args.getD 12 Value.nil
  let x128 := args.getD 13 Value.nil
  let x129 := args.getD 14 Value.nil
  let x130 := args.getD 15 Value.nil
  let x131 := args.getD 16 Value.nil
  let x132 := args.getD 17 Value.nil
  let x133 := args.getD 18 Value.nil
  let x134 := args.getD 19 Value.nil
  do
    let x0 ← (do
      let t ← (pure x115)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x115)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x115)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x115)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (19)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m10 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x137 := args.getD 0 Value.nil
  let x138 := args.getD 1 Value.nil
  let x139 := args.getD 2 Value.nil
  let x140 := args.getD 3 Value.nil
  let x141 := args.getD 4 Value.nil
  let x142 := args.getD 5 Value.nil
  let x143 := args.getD 6 Value.nil
  let x144 := args.getD 7 Value.nil
  let x145 := args.getD 8 Value.nil
  let x146 := args.getD 9 Value.nil
  let x147 := args.getD 10 Value.nil
  let x148 := args.getD 11 Value.nil
  let x149 := args.getD 12 Value.nil
  do
    let x0 ← (do
      let t ← (pure x137)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x137)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x137)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x137)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (12)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m11 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x162 := args.getD 0 Value.nil
  let x163 := args.getD 1 Value.nil
  let x164 := args.getD 2 Value.nil
  let x165 := args.getD 3 Value.nil
  let x166 := args.getD 4 Value.nil
  let x167 := args.getD 5 Value.nil
  let x168 := args.getD 6 Value.nil
  let x169 := args.getD 7 Value.nil
  let x170 := args.getD 8 Value.nil
  let x171 := args.getD 9 Value.nil
  let x172 := args.getD 10 Value.nil
  let x173 := args.getD 11 Value.nil
  let x174 := args.getD 12 Value.nil
  let x175 := args.getD 13 Value.nil
  let x176 := args.getD 14 Value.nil
  let x177 := args.getD 15 Value.nil
  let x178 := args.getD 16 Value.nil
  let x179 := args.getD 17 Value.nil
  let x180 := args.getD 18 Value.nil
  do
    let x0 ← (do
      let t ← (pure x162)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x162)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x162)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x162)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (18)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m12 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x184 := args.getD 0 Value.nil
  let x185 := args.getD 1 Value.nil
  let x186 := args.getD 2 Value.nil
  let x187 := args.getD 3 Value.nil
  let x188 := args.getD 4 Value.nil
  do
    let x0 ← (do
      let t ← (pure x184)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x184)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x184)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x184)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (4)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m13 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x190 := args.getD 0 Value.nil
  let x191 := args.getD 1 Value.nil
  let x192 := args.getD 2 Value.nil
  let x193 := args.getD 3 Value.nil
  let x194 := args.getD 4 Value.nil
  let x195 := args.getD 5 Value.nil
  let x196 := args.getD 6 Value.nil
  let x197 := args.getD 7 Value.nil
  let x198 := args.getD 8 Value.nil
  let x199 := args.getD 9 Value.nil
  let x200 := args.getD 10 Value.nil
  do
    let x0 ← (do
      let t ← (pure x190)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x190)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x190)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x190)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (10)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m14 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x202 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x202)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x202)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x202)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x202)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (0)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m15 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x203 := args.getD 0 Value.nil
  let x204 := args.getD 1 Value.nil
  let x205 := args.getD 2 Value.nil
  let x206 := args.getD 3 Value.nil
  let x207 := args.getD 4 Value.nil
  let x208 := args.getD 5 Value.nil
  let x209 := args.getD 6 Value.nil
  let x210 := args.getD 7 Value.nil
  let x211 := args.getD 8 Value.nil
  let x212 := args.getD 9 Value.nil
  do
    let x0 ← (do
      let t ← (pure x203)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x203)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x203)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x203)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (9)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m16 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x213 := args.getD 0 Value.nil
  let x214 := args.getD 1 Value.nil
  let x215 := args.getD 2 Value.nil
  let x216 := args.getD 3 Value.nil
  do
    let x0 ← (do
      let t ← (pure x213)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x213)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x213)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x213)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (3)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m17 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x227 := args.getD 0 Value.nil
  let x228 := args.getD 1 Value.nil
  let x229 := args.getD 2 Value.nil
  let x230 := args.getD 3 Value.nil
  let x231 := args.getD 4 Value.nil
  let x232 := args.getD 5 Value.nil
  let x233 := args.getD 6 Value.nil
  let x234 := args.getD 7 Value.nil
  let x235 := args.getD 8 Value.nil
  let x236 := args.getD 9 Value.nil
  let x237 := args.getD 10 Value.nil
  let x238 := args.getD 11 Value.nil
  let x239 := args.getD 12 Value.nil
  let x240 := args.getD 13 Value.nil
  let x241 := args.getD 14 Value.nil
  let x242 := args.getD 15 Value.nil
  let x243 := args.getD 16 Value.nil
  let x244 := args.getD 17 Value.nil
  do
    let x0 ← (do
      let t ← (pure x227)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x227)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x227)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x227)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (17)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m18 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x246 := args.getD 0 Value.nil
  let x247 := args.getD 1 Value.nil
  let x248 := args.getD 2 Value.nil
  let x249 := args.getD 3 Value.nil
  let x250 := args.getD 4 Value.nil
  let x251 := args.getD 5 Value.nil
  let x252 := args.getD 6 Value.nil
  let x253 := args.getD 7 Value.nil
  let x254 := args.getD 8 Value.nil
  let x255 := args.getD 9 Value.nil
  let x256 := args.getD 10 Value.nil
  let x257 := args.getD 11 Value.nil
  let x258 := args.getD 12 Value.nil
  let x259 := args.getD 13 Value.nil
  let x260 := args.getD 14 Value.nil
  let x261 := args.getD 15 Value.nil
  do
    let x0 ← (do
      let t ← (pure x246)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x246)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x246)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x246)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (15)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m19 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x268 := args.getD 0 Value.nil
  let x269 := args.getD 1 Value.nil
  let x270 := args.getD 2 Value.nil
  let x271 := args.getD 3 Value.nil
  let x272 := args.getD 4 Value.nil
  let x273 := args.getD 5 Value.nil
  do
    let x0 ← (do
      let t ← (pure x268)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x268)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x268)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x268)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (5)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256_m20 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x274 := args.getD 0 Value.nil
  let x275 := args.getD 1 Value.nil
  let x276 := args.getD 2 Value.nil
  let x277 := args.getD 3 Value.nil
  let x278 := args.getD 4 Value.nil
  let x279 := args.getD 5 Value.nil
  let x280 := args.getD 6 Value.nil
  let x281 := args.getD 7 Value.nil
  let x282 := args.getD 8 Value.nil
  let x283 := args.getD 9 Value.nil
  let x284 := args.getD 10 Value.nil
  let x285 := args.getD 11 Value.nil
  do
    let x0 ← (do
      let t ← (pure x274)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x274)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x274)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x274)
      Clj.fieldM t "chunks")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (11)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_256 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 14 => fn_256_m0 call env args
  | 3 => fn_256_m1 call env args
  | 9 => fn_256_m2 call env args
  | 21 => fn_256_m3 call env args
  | 2 => fn_256_m4 call env args
  | 17 => fn_256_m5 call env args
  | 7 => fn_256_m6 call env args
  | 8 => fn_256_m7 call env args
  | 15 => fn_256_m8 call env args
  | 20 => fn_256_m9 call env args
  | 13 => fn_256_m10 call env args
  | 19 => fn_256_m11 call env args
  | 5 => fn_256_m12 call env args
  | 11 => fn_256_m13 call env args
  | 1 => fn_256_m14 call env args
  | 10 => fn_256_m15 call env args
  | 4 => fn_256_m16 call env args
  | 18 => fn_256_m17 call env args
  | 16 => fn_256_m18 call env args
  | 6 => fn_256_m19 call env args
  | 12 => fn_256_m20 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.invoke" args.length)

def fn_257_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x266 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x266)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x266)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x266)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x266)
      Clj.fieldM t "chunks")
    do
      let t ← (do
        let a0 ← (pure x266)
        fn_147 call [] [a0])
      Clj.jvirt call t "clojure.lang.IHashEq" "hasheq()" []

def fn_257 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_257_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.hasheq" args.length)

def fn_258_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x218 := args.getD 0 Value.nil
  let x219 := args.getD 1 Value.nil
  let x220 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x218)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x218)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x218)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x218)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x218)
      let a0 ← (pure x219)
      let a1 ← (pure x220)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]

def fn_258_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x301 := args.getD 0 Value.nil
  let x302 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x301)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x301)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x301)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x301)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x301)
      let a0 ← (pure x302)
      let a1 ← (pure Value.nil)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]

def fn_258 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_258_m0 call env args
  | 2 => fn_258_m1 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.valAt" args.length)

def fn_259_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x150 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x150)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x150)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x150)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x150)
      Clj.fieldM t "chunks")
    pure x1

def fn_259 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_259_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.count" args.length)

def fn_260_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x181 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x181)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x181)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x181)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x181)
      Clj.fieldM t "chunks")
    pure (Value.vec [])

def fn_260 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_260_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.empty" args.length)

def fn_261_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x153 := args.getD 0 Value.nil
  let x154 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x153)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x153)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x153)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x153)
      Clj.fieldM t "chunks")
    do
      let x155 ← (do
        let a0 ← (pure x154)
        fn_148 call [] [a0])
      (do
        let t ← (pure x155)
        if truthy t then
          do
            let a0 ← (pure x154)
            let a1 ← (do
              let a0 ← (pure (Value.vec []))
              let a1 ← (pure x153)
              fn_136 call [] [a0, a1])
            Clj.equivM call a0 a1
        else
          pure x155
      )

def fn_261 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_261_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.equiv" args.length)

def fn_262_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x4)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x4)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x4)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x4)
      Clj.fieldM t "chunks")
    do
      let x5 ← (do
        let t ← (pure x4)
        Clj.jvirt call t "clojure.lang.Counted" "count()" [])
      (do
        let t ← (do
        let a0 ← (pure x5)
        let a0r ← Clj.realize call a0
        liftRun (Clj.isPosV a0r))
        if truthy t then
          do
            let a0 ← (pure x4)
            let a1 ← (do
              let a0 ← (pure x5)
              let a0r ← Clj.realize call a0
              liftRun (Clj.dec a0r))
            Clj.nthM call a0 a1
        else
          pure Value.nil
      )

def fn_262 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_262_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.peek" args.length)

def fn_263_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x262 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x262)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x262)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x262)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x262)
      Clj.fieldM t "chunks")
    do
      let a0 ← (do
        let a0 ← (pure x262)
        fn_147 call [] [a0])
      fn_139 call [] [a0]

def fn_263 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_263_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.pop" args.length)

def fn_264_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x23 := args.getD 0 Value.nil
  let x24 := args.getD 1 Value.nil
  let x25 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x23)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x23)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x23)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x23)
      Clj.fieldM t "chunks")
    do
      let t ← (do
        let a0 ← (pure x23)
        fn_147 call [] [a0])
      let a0 ← (pure x24)
      let a1 ← (pure x25)
      Clj.jvirt call t "clojure.lang.IPersistentVector" "assocN(int,java.lang.Object)" [a0, a1]

def fn_264 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_264_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.assocN" args.length)

def fn_265_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x94 := args.getD 0 Value.nil
  let x95 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x94)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x94)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x94)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x94)
      Clj.fieldM t "chunks")
    do
      let t ← (do
        let a0 ← (pure x94)
        fn_147 call [] [a0])
      let a0 ← (pure x95)
      Clj.jvirt call t "clojure.lang.IPersistentCollection" "cons(java.lang.Object)" [a0]

def fn_265 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_265_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.cons" args.length)

def fn_266_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x189 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x189)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x189)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x189)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x189)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x189)
      Clj.jvirt call t "clojure.lang.Counted" "count()" []

def fn_266 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_266_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.length" args.length)

def fn_267_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x111 := args.getD 0 Value.nil
  let x112 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x111)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x111)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x111)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x111)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x111)
      let a0 ← (pure x112)
      let a1 ← (do
        let f ← (pure x112)
        call f [])
      Clj.jvirt call t "clojure.lang.IReduceInit" "reduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_267 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_267_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.reduce" args.length)

def fn_269_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x290 := args.getD 0 Value.nil
  let x291 := args.getD 1 Value.nil
  let c287 := env.getD 0 Value.nil
  let x292 := Value.closure 269 env
  do
    let x293 ← (do
      let f ← (pure c287)
      let a0 ← (pure x290)
      let a1 ← (pure x291)
      call f [a0, a1])
    (do
      let t ← (do
      let a0 ← (pure x293)
      let a0r ← Clj.realize call a0
      liftRun (Clj.isReducedV a0r))
      if truthy t then
        do
          let a0 ← (pure x293)
          fn_142 call [] [a0]
      else
        pure x293
    )

def fn_269 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_269_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector$wrapper" args.length)

def fn_268_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x286 := args.getD 0 Value.nil
  let x287 := args.getD 1 Value.nil
  let x288 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x286)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x286)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x286)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x286)
      Clj.fieldM t "chunks")
    do
      let x289 ← (pure (Value.closure 269 [x287]))
      do
        let x294 ← (pure x288)
        let x295 ← (pure (Value.long 0))
        let rec loop_268_10 (fuel : Nat) (x294 : Value) (x295 : Value) : M Value :=
          match fuel with
          | 0 => .error .fuel
          | nfuel + 1 =>
              (do
                let t ← (do
                let a0 ← (pure x295)
                let a1 ← (do
                  let a0 ← (pure x2)
                  Clj.alengthM a0)
                Clj.equivM call a0 a1)
                if truthy t then
                  do
                    let a0 ← (pure x294)
                    fn_146 call [] [a0]
                else
                  do
                    let x296 ← (do
                      let a0 ← (pure x3)
                      let a1 ← (pure x295)
                      Clj.nthM call a0 a1)
                    let x297 ← (do
                      let a0 ← (pure x289)
                      let a1 ← (pure x294)
                      let a2 ← (pure x296)
                      Clj.reduceM call a0 a1 a2)
                    (do
                      let t ← (do
                      let a0 ← (pure x297)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.isReducedV a0r))
                      if truthy t then
                        do
                          let a0 ← (pure x297)
                          fn_146 call [] [a0]
                      else
                        do
                          let a0 ← (pure x297)
                          let a1 ← (do
                            let a0 ← (pure x295)
                            let a0r ← Clj.realize call a0
                            liftRun (Clj.inc a0r))
                          loop_268_10 nfuel a0 a1
                    )
              )
        loop_268_10 1000000 x294 x295

def fn_268 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_268_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.reduce" args.length)

def fn_270_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x221 := args.getD 0 Value.nil
  let x222 := args.getD 1 Value.nil
  let x223 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x221)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x221)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x221)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x221)
      Clj.fieldM t "chunks")
    do
      let x224 ← (do
        let t ← (pure (Value.closure 154 []))
        let a0 ← (pure x1)
        let a1 ← (pure x2)
        let a2 ← (pure x222)
        Clj.jvirt call t "clojure.lang.IFn$LOLL" "invokePrim(long,java.lang.Object,long)" [a0, a1, a2])
      let x225 ← (do
        let a0 ← (pure x3)
        let a1 ← (pure x224)
        Clj.nthM call a0 a1)
      let x226 ← (do
        let a0 ← (pure x222)
        let a1 ← (do
          let a0 ← (pure x2)
          let a1 ← (do
            let a0 ← (pure x224)
            let a0r ← Clj.realize call a0
            liftRun (Clj.intCastV a0r))
          Clj.agetM a0 a1)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.minus a0r a1r))
      do
        let a0 ← (pure x225)
        let a1 ← (pure x226)
        let a2 ← (pure x223)
        Clj.nthOrM call a0 a1 a2

def fn_270_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x263 := args.getD 0 Value.nil
  let x264 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x263)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x263)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x263)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x263)
      Clj.fieldM t "chunks")
    (do
      let t ← (do
      let x265 ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (pure x264)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.lte a0r a1r))
      (do
        let t ← (pure x265)
        if truthy t then
          do
            let a0 ← (pure x264)
            let a1 ← (do
              let t ← (pure x263)
              Clj.jvirt call t "clojure.lang.Counted" "count()" [])
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.lt a0r a1r)
        else
          pure x265
      ))
      if truthy t then
        do
          let t ← (pure x263)
          let a0 ← (pure x264)
          let a1 ← (pure Value.nil)
          Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]
      else
        do
          let x ← (do
            pure (Clj.exceptionV "java.lang.IndexOutOfBoundsException" Value.nil))
          Clj.throwV x
    )

def fn_270 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_270_m0 call env args
  | 2 => fn_270_m1 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.nth" args.length)

def fn_271_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x217 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x217)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x217)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x217)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x217)
      Clj.fieldM t "chunks")
    do
      let a0 ← (do
        let a0 ← (pure x217)
        fn_147 call [] [a0])
      fn_143 call [] [a0]

def fn_271 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_271_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.rseq" args.length)

def fn_272_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x156 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x156)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x156)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x156)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x156)
      Clj.fieldM t "chunks")
    do
      let x157 ← (do
        let a0 ← (pure (Value.closure 135 []))
        let a1 ← (pure x3)
        fn_138 call [] [a0, a1])
      (do
        let t ← (do
        let a0 ← (pure x157)
        Clj.seqM call a0)
        if truthy t then
          pure x157
        else
          pure Value.nil
      )

def fn_272 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_272_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.seq" args.length)

def fn_273_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x182 := args.getD 0 Value.nil
  let x183 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x182)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x182)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x182)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x182)
      Clj.fieldM t "chunks")
    do
      let t ← (do
        let a0 ← (pure (Value.closure 135 []))
        let a1 ← (pure x3)
        fn_138 call [] [a0, a1])
      let a0 ← (pure x183)
      Clj.jvirt call t "java.lang.Iterable" "forEach(java.util.function.Consumer)" [a0]

def fn_273 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_273_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.forEach" args.length)

def fn_274_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x201 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x201)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x201)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x201)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x201)
      Clj.fieldM t "chunks")
    do
      let t ← (do
        let a0 ← (pure (Value.closure 135 []))
        let a1 ← (pure x3)
        fn_138 call [] [a0, a1])
      (Clj.iterV call) t

def fn_274 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_274_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.iterator" args.length)

def fn_275_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x151 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x151)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x151)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x151)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x151)
      Clj.fieldM t "chunks")
    do
      let t ← (do
        let a0 ← (pure (Value.closure 135 []))
        let a1 ← (pure x3)
        fn_138 call [] [a0, a1])
      Clj.jvirt call t "java.lang.Iterable" "spliterator()" []

def fn_275 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_275_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.spliterator" args.length)

def fn_276_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x135 := args.getD 0 Value.nil
  let x136 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x135)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x135)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x135)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x135)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x135)
      let a0 ← (pure x136)
      Clj.jvirt call t "clojure.lang.IPersistentCollection" "equiv(java.lang.Object)" [a0]

def fn_276 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_276_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.equals" args.length)

def fn_277_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x267 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x267)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x267)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x267)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x267)
      Clj.fieldM t "chunks")
    do
      let t ← (do
        let a0 ← (pure x267)
        fn_147 call [] [a0])
      Clj.jvirt call t "java.lang.Object" "hashCode()" []

def fn_277 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_277_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.hashCode" args.length)

def fn_278_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x152 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x152)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x152)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x152)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x152)
      Clj.fieldM t "chunks")
    do
      let t ← (do
        let a0 ← (pure x152)
        fn_147 call [] [a0])
      Clj.jvirt call t "java.lang.Object" "toString()" []

def fn_278 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_278_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.toString" args.length)

def fn_279_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x93 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x93)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x93)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x93)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x93)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x93)
      Clj.jvirt call t "clojure.lang.IFn" "invoke()" []

def fn_279 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_279_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.run" args.length)

def fn_280_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x56 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x56)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x56)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x56)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x56)
      Clj.fieldM t "chunks")
    do
      let t ← (pure x56)
      Clj.jvirt call t "clojure.lang.IFn" "invoke()" []

def fn_280 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_280_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.call" args.length)

def fn_281_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x245 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x245)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x245)
      Clj.fieldM t "count")
    let x2 ← (do
      let t ← (pure x245)
      Clj.fieldM t "indices")
    let x3 ← (do
      let t ← (pure x245)
      Clj.fieldM t "chunks")
    pure x3

def fn_281 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_281_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftChunkedVector.chunks" args.length)

def fn_282_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x306 := args.getD 0 Value.nil
  let x307 := args.getD 1 Value.nil
  let x308 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x306)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x306)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x306)
      Clj.fieldM t "refs")
    do
      let t ← (pure x306)
      let a0 ← (pure x307)
      let a1 ← (pure x308)
      Clj.jvirt call t "clojure.lang.IPersistentVector" "assocN(int,java.lang.Object)" [a0, a1]

def fn_282 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_282_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.assoc" args.length)

def fn_283_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x112 := args.getD 0 Value.nil
  let x113 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x112)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x112)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x112)
      Clj.fieldM t "refs")
    do
      let a0 ← (pure (Value.long (-1)))
      let a1 ← (pure x113)
      let a2 ← (do
        let t ← (pure x112)
        Clj.jvirt call t "clojure.lang.Counted" "count()" [])
      liftRun (Clj.cmpChain Clj.lt [a0, a1, a2])

def fn_283 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_283_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.containsKey" args.length)

def fn_284_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x56 := args.getD 0 Value.nil
  let x57 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x56)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x56)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x56)
      Clj.fieldM t "refs")
    do
      let t ← (pure x56)
      let a0 ← (pure x57)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0]

def fn_284 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_284_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.entryAt" args.length)

def fn_285_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x168 := args.getD 0 Value.nil
  let x169 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x168)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x168)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x168)
      Clj.fieldM t "refs")
    do
      let x170 ← (do
        let a0 ← (pure x169)
        Clj.countM call a0)
      do
        let x171 ← (pure x170)
        do
          let cx ← (pure x171)
          (do
            let ct ← (pure (Value.long 0))
            if Clj.equiv cx ct then
              do
                let t ← (pure x168)
                Clj.jvirt call t "clojure.lang.IFn" "invoke()" []
            else
              (do
                let ct ← (pure (Value.long 1))
                if Clj.equiv cx ct then
                  do
                    let t ← (pure x168)
                    let a0 ← (do
                      let a0 ← (pure x169)
                      let a1 ← (pure (Value.long 0))
                      Clj.nthM call a0 a1)
                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object)" [a0]
                else
                  (do
                    let ct ← (pure (Value.long 2))
                    if Clj.equiv cx ct then
                      do
                        let t ← (pure x168)
                        let a0 ← (do
                          let a0 ← (pure x169)
                          let a1 ← (pure (Value.long 0))
                          Clj.nthM call a0 a1)
                        let a1 ← (do
                          let a0 ← (pure x169)
                          let a1 ← (pure (Value.long 1))
                          Clj.nthM call a0 a1)
                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object)" [a0, a1]
                    else
                      (do
                        let ct ← (pure (Value.long 3))
                        if Clj.equiv cx ct then
                          do
                            let t ← (pure x168)
                            let a0 ← (do
                              let a0 ← (pure x169)
                              let a1 ← (pure (Value.long 0))
                              Clj.nthM call a0 a1)
                            let a1 ← (do
                              let a0 ← (pure x169)
                              let a1 ← (pure (Value.long 1))
                              Clj.nthM call a0 a1)
                            let a2 ← (do
                              let a0 ← (pure x169)
                              let a1 ← (pure (Value.long 2))
                              Clj.nthM call a0 a1)
                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2]
                        else
                          (do
                            let ct ← (pure (Value.long 4))
                            if Clj.equiv cx ct then
                              do
                                let t ← (pure x168)
                                let a0 ← (do
                                  let a0 ← (pure x169)
                                  let a1 ← (pure (Value.long 0))
                                  Clj.nthM call a0 a1)
                                let a1 ← (do
                                  let a0 ← (pure x169)
                                  let a1 ← (pure (Value.long 1))
                                  Clj.nthM call a0 a1)
                                let a2 ← (do
                                  let a0 ← (pure x169)
                                  let a1 ← (pure (Value.long 2))
                                  Clj.nthM call a0 a1)
                                let a3 ← (do
                                  let a0 ← (pure x169)
                                  let a1 ← (pure (Value.long 3))
                                  Clj.nthM call a0 a1)
                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3]
                            else
                              (do
                                let ct ← (pure (Value.long 5))
                                if Clj.equiv cx ct then
                                  do
                                    let t ← (pure x168)
                                    let a0 ← (do
                                      let a0 ← (pure x169)
                                      let a1 ← (pure (Value.long 0))
                                      Clj.nthM call a0 a1)
                                    let a1 ← (do
                                      let a0 ← (pure x169)
                                      let a1 ← (pure (Value.long 1))
                                      Clj.nthM call a0 a1)
                                    let a2 ← (do
                                      let a0 ← (pure x169)
                                      let a1 ← (pure (Value.long 2))
                                      Clj.nthM call a0 a1)
                                    let a3 ← (do
                                      let a0 ← (pure x169)
                                      let a1 ← (pure (Value.long 3))
                                      Clj.nthM call a0 a1)
                                    let a4 ← (do
                                      let a0 ← (pure x169)
                                      let a1 ← (pure (Value.long 4))
                                      Clj.nthM call a0 a1)
                                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4]
                                else
                                  (do
                                    let ct ← (pure (Value.long 6))
                                    if Clj.equiv cx ct then
                                      do
                                        let t ← (pure x168)
                                        let a0 ← (do
                                          let a0 ← (pure x169)
                                          let a1 ← (pure (Value.long 0))
                                          Clj.nthM call a0 a1)
                                        let a1 ← (do
                                          let a0 ← (pure x169)
                                          let a1 ← (pure (Value.long 1))
                                          Clj.nthM call a0 a1)
                                        let a2 ← (do
                                          let a0 ← (pure x169)
                                          let a1 ← (pure (Value.long 2))
                                          Clj.nthM call a0 a1)
                                        let a3 ← (do
                                          let a0 ← (pure x169)
                                          let a1 ← (pure (Value.long 3))
                                          Clj.nthM call a0 a1)
                                        let a4 ← (do
                                          let a0 ← (pure x169)
                                          let a1 ← (pure (Value.long 4))
                                          Clj.nthM call a0 a1)
                                        let a5 ← (do
                                          let a0 ← (pure x169)
                                          let a1 ← (pure (Value.long 5))
                                          Clj.nthM call a0 a1)
                                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5]
                                    else
                                      (do
                                        let ct ← (pure (Value.long 7))
                                        if Clj.equiv cx ct then
                                          do
                                            let t ← (pure x168)
                                            let a0 ← (do
                                              let a0 ← (pure x169)
                                              let a1 ← (pure (Value.long 0))
                                              Clj.nthM call a0 a1)
                                            let a1 ← (do
                                              let a0 ← (pure x169)
                                              let a1 ← (pure (Value.long 1))
                                              Clj.nthM call a0 a1)
                                            let a2 ← (do
                                              let a0 ← (pure x169)
                                              let a1 ← (pure (Value.long 2))
                                              Clj.nthM call a0 a1)
                                            let a3 ← (do
                                              let a0 ← (pure x169)
                                              let a1 ← (pure (Value.long 3))
                                              Clj.nthM call a0 a1)
                                            let a4 ← (do
                                              let a0 ← (pure x169)
                                              let a1 ← (pure (Value.long 4))
                                              Clj.nthM call a0 a1)
                                            let a5 ← (do
                                              let a0 ← (pure x169)
                                              let a1 ← (pure (Value.long 5))
                                              Clj.nthM call a0 a1)
                                            let a6 ← (do
                                              let a0 ← (pure x169)
                                              let a1 ← (pure (Value.long 6))
                                              Clj.nthM call a0 a1)
                                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6]
                                        else
                                          (do
                                            let ct ← (pure (Value.long 8))
                                            if Clj.equiv cx ct then
                                              do
                                                let t ← (pure x168)
                                                let a0 ← (do
                                                  let a0 ← (pure x169)
                                                  let a1 ← (pure (Value.long 0))
                                                  Clj.nthM call a0 a1)
                                                let a1 ← (do
                                                  let a0 ← (pure x169)
                                                  let a1 ← (pure (Value.long 1))
                                                  Clj.nthM call a0 a1)
                                                let a2 ← (do
                                                  let a0 ← (pure x169)
                                                  let a1 ← (pure (Value.long 2))
                                                  Clj.nthM call a0 a1)
                                                let a3 ← (do
                                                  let a0 ← (pure x169)
                                                  let a1 ← (pure (Value.long 3))
                                                  Clj.nthM call a0 a1)
                                                let a4 ← (do
                                                  let a0 ← (pure x169)
                                                  let a1 ← (pure (Value.long 4))
                                                  Clj.nthM call a0 a1)
                                                let a5 ← (do
                                                  let a0 ← (pure x169)
                                                  let a1 ← (pure (Value.long 5))
                                                  Clj.nthM call a0 a1)
                                                let a6 ← (do
                                                  let a0 ← (pure x169)
                                                  let a1 ← (pure (Value.long 6))
                                                  Clj.nthM call a0 a1)
                                                let a7 ← (do
                                                  let a0 ← (pure x169)
                                                  let a1 ← (pure (Value.long 7))
                                                  Clj.nthM call a0 a1)
                                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7]
                                            else
                                              (do
                                                let ct ← (pure (Value.long 9))
                                                if Clj.equiv cx ct then
                                                  do
                                                    let t ← (pure x168)
                                                    let a0 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 0))
                                                      Clj.nthM call a0 a1)
                                                    let a1 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 1))
                                                      Clj.nthM call a0 a1)
                                                    let a2 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 2))
                                                      Clj.nthM call a0 a1)
                                                    let a3 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 3))
                                                      Clj.nthM call a0 a1)
                                                    let a4 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 4))
                                                      Clj.nthM call a0 a1)
                                                    let a5 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 5))
                                                      Clj.nthM call a0 a1)
                                                    let a6 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 6))
                                                      Clj.nthM call a0 a1)
                                                    let a7 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 7))
                                                      Clj.nthM call a0 a1)
                                                    let a8 ← (do
                                                      let a0 ← (pure x169)
                                                      let a1 ← (pure (Value.long 8))
                                                      Clj.nthM call a0 a1)
                                                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8]
                                                else
                                                  (do
                                                    let ct ← (pure (Value.long 10))
                                                    if Clj.equiv cx ct then
                                                      do
                                                        let t ← (pure x168)
                                                        let a0 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 0))
                                                          Clj.nthM call a0 a1)
                                                        let a1 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 1))
                                                          Clj.nthM call a0 a1)
                                                        let a2 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 2))
                                                          Clj.nthM call a0 a1)
                                                        let a3 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 3))
                                                          Clj.nthM call a0 a1)
                                                        let a4 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 4))
                                                          Clj.nthM call a0 a1)
                                                        let a5 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 5))
                                                          Clj.nthM call a0 a1)
                                                        let a6 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 6))
                                                          Clj.nthM call a0 a1)
                                                        let a7 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 7))
                                                          Clj.nthM call a0 a1)
                                                        let a8 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 8))
                                                          Clj.nthM call a0 a1)
                                                        let a9 ← (do
                                                          let a0 ← (pure x169)
                                                          let a1 ← (pure (Value.long 9))
                                                          Clj.nthM call a0 a1)
                                                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
                                                    else
                                                      (do
                                                        let ct ← (pure (Value.long 11))
                                                        if Clj.equiv cx ct then
                                                          do
                                                            let t ← (pure x168)
                                                            let a0 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 0))
                                                              Clj.nthM call a0 a1)
                                                            let a1 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 1))
                                                              Clj.nthM call a0 a1)
                                                            let a2 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 2))
                                                              Clj.nthM call a0 a1)
                                                            let a3 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 3))
                                                              Clj.nthM call a0 a1)
                                                            let a4 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 4))
                                                              Clj.nthM call a0 a1)
                                                            let a5 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 5))
                                                              Clj.nthM call a0 a1)
                                                            let a6 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 6))
                                                              Clj.nthM call a0 a1)
                                                            let a7 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 7))
                                                              Clj.nthM call a0 a1)
                                                            let a8 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 8))
                                                              Clj.nthM call a0 a1)
                                                            let a9 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 9))
                                                              Clj.nthM call a0 a1)
                                                            let a10 ← (do
                                                              let a0 ← (pure x169)
                                                              let a1 ← (pure (Value.long 10))
                                                              Clj.nthM call a0 a1)
                                                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
                                                        else
                                                          (do
                                                            let ct ← (pure (Value.long 12))
                                                            if Clj.equiv cx ct then
                                                              do
                                                                let t ← (pure x168)
                                                                let a0 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  Clj.nthM call a0 a1)
                                                                let a1 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 1))
                                                                  Clj.nthM call a0 a1)
                                                                let a2 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 2))
                                                                  Clj.nthM call a0 a1)
                                                                let a3 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 3))
                                                                  Clj.nthM call a0 a1)
                                                                let a4 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 4))
                                                                  Clj.nthM call a0 a1)
                                                                let a5 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 5))
                                                                  Clj.nthM call a0 a1)
                                                                let a6 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 6))
                                                                  Clj.nthM call a0 a1)
                                                                let a7 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 7))
                                                                  Clj.nthM call a0 a1)
                                                                let a8 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 8))
                                                                  Clj.nthM call a0 a1)
                                                                let a9 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 9))
                                                                  Clj.nthM call a0 a1)
                                                                let a10 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 10))
                                                                  Clj.nthM call a0 a1)
                                                                let a11 ← (do
                                                                  let a0 ← (pure x169)
                                                                  let a1 ← (pure (Value.long 11))
                                                                  Clj.nthM call a0 a1)
                                                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
                                                            else
                                                              (do
                                                                let ct ← (pure (Value.long 13))
                                                                if Clj.equiv cx ct then
                                                                  do
                                                                    let t ← (pure x168)
                                                                    let a0 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      Clj.nthM call a0 a1)
                                                                    let a1 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 1))
                                                                      Clj.nthM call a0 a1)
                                                                    let a2 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 2))
                                                                      Clj.nthM call a0 a1)
                                                                    let a3 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 3))
                                                                      Clj.nthM call a0 a1)
                                                                    let a4 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 4))
                                                                      Clj.nthM call a0 a1)
                                                                    let a5 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 5))
                                                                      Clj.nthM call a0 a1)
                                                                    let a6 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 6))
                                                                      Clj.nthM call a0 a1)
                                                                    let a7 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 7))
                                                                      Clj.nthM call a0 a1)
                                                                    let a8 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 8))
                                                                      Clj.nthM call a0 a1)
                                                                    let a9 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 9))
                                                                      Clj.nthM call a0 a1)
                                                                    let a10 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 10))
                                                                      Clj.nthM call a0 a1)
                                                                    let a11 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 11))
                                                                      Clj.nthM call a0 a1)
                                                                    let a12 ← (do
                                                                      let a0 ← (pure x169)
                                                                      let a1 ← (pure (Value.long 12))
                                                                      Clj.nthM call a0 a1)
                                                                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
                                                                else
                                                                  (do
                                                                    let ct ← (pure (Value.long 14))
                                                                    if Clj.equiv cx ct then
                                                                      do
                                                                        let t ← (pure x168)
                                                                        let a0 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          Clj.nthM call a0 a1)
                                                                        let a1 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 1))
                                                                          Clj.nthM call a0 a1)
                                                                        let a2 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 2))
                                                                          Clj.nthM call a0 a1)
                                                                        let a3 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 3))
                                                                          Clj.nthM call a0 a1)
                                                                        let a4 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 4))
                                                                          Clj.nthM call a0 a1)
                                                                        let a5 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 5))
                                                                          Clj.nthM call a0 a1)
                                                                        let a6 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 6))
                                                                          Clj.nthM call a0 a1)
                                                                        let a7 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 7))
                                                                          Clj.nthM call a0 a1)
                                                                        let a8 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 8))
                                                                          Clj.nthM call a0 a1)
                                                                        let a9 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 9))
                                                                          Clj.nthM call a0 a1)
                                                                        let a10 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 10))
                                                                          Clj.nthM call a0 a1)
                                                                        let a11 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 11))
                                                                          Clj.nthM call a0 a1)
                                                                        let a12 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 12))
                                                                          Clj.nthM call a0 a1)
                                                                        let a13 ← (do
                                                                          let a0 ← (pure x169)
                                                                          let a1 ← (pure (Value.long 13))
                                                                          Clj.nthM call a0 a1)
                                                                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]
                                                                    else
                                                                      (do
                                                                        let ct ← (pure (Value.long 15))
                                                                        if Clj.equiv cx ct then
                                                                          do
                                                                            let t ← (pure x168)
                                                                            let a0 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 0))
                                                                              Clj.nthM call a0 a1)
                                                                            let a1 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 1))
                                                                              Clj.nthM call a0 a1)
                                                                            let a2 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 2))
                                                                              Clj.nthM call a0 a1)
                                                                            let a3 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 3))
                                                                              Clj.nthM call a0 a1)
                                                                            let a4 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 4))
                                                                              Clj.nthM call a0 a1)
                                                                            let a5 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 5))
                                                                              Clj.nthM call a0 a1)
                                                                            let a6 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 6))
                                                                              Clj.nthM call a0 a1)
                                                                            let a7 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 7))
                                                                              Clj.nthM call a0 a1)
                                                                            let a8 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 8))
                                                                              Clj.nthM call a0 a1)
                                                                            let a9 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 9))
                                                                              Clj.nthM call a0 a1)
                                                                            let a10 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 10))
                                                                              Clj.nthM call a0 a1)
                                                                            let a11 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 11))
                                                                              Clj.nthM call a0 a1)
                                                                            let a12 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 12))
                                                                              Clj.nthM call a0 a1)
                                                                            let a13 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 13))
                                                                              Clj.nthM call a0 a1)
                                                                            let a14 ← (do
                                                                              let a0 ← (pure x169)
                                                                              let a1 ← (pure (Value.long 14))
                                                                              Clj.nthM call a0 a1)
                                                                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]
                                                                        else
                                                                          (do
                                                                            let ct ← (pure (Value.long 16))
                                                                            if Clj.equiv cx ct then
                                                                              do
                                                                                let t ← (pure x168)
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a1 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 1))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a2 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 2))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a3 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 3))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a4 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 4))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a5 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 5))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a6 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 6))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a7 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 7))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a8 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 8))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a9 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 9))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a10 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 10))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a11 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 11))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a12 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 12))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a13 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 13))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a14 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 14))
                                                                                  Clj.nthM call a0 a1)
                                                                                let a15 ← (do
                                                                                  let a0 ← (pure x169)
                                                                                  let a1 ← (pure (Value.long 15))
                                                                                  Clj.nthM call a0 a1)
                                                                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
                                                                            else
                                                                              (do
                                                                                let ct ← (pure (Value.long 17))
                                                                                if Clj.equiv cx ct then
                                                                                  do
                                                                                    let t ← (pure x168)
                                                                                    let a0 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 0))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a1 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 1))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a2 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 2))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a3 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 3))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a4 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 4))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a5 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 5))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a6 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 6))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a7 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 7))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a8 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 8))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a9 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 9))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a10 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 10))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a11 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 11))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a12 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 12))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a13 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 13))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a14 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 14))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a15 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 15))
                                                                                      Clj.nthM call a0 a1)
                                                                                    let a16 ← (do
                                                                                      let a0 ← (pure x169)
                                                                                      let a1 ← (pure (Value.long 16))
                                                                                      Clj.nthM call a0 a1)
                                                                                    Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]
                                                                                else
                                                                                  (do
                                                                                    let ct ← (pure (Value.long 18))
                                                                                    if Clj.equiv cx ct then
                                                                                      do
                                                                                        let t ← (pure x168)
                                                                                        let a0 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 0))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a1 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 1))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a2 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 2))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a3 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 3))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a4 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 4))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a5 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 5))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a6 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 6))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a7 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 7))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a8 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 8))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a9 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 9))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a10 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 10))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a11 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 11))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a12 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 12))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a13 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 13))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a14 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 14))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a15 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 15))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a16 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 16))
                                                                                          Clj.nthM call a0 a1)
                                                                                        let a17 ← (do
                                                                                          let a0 ← (pure x169)
                                                                                          let a1 ← (pure (Value.long 17))
                                                                                          Clj.nthM call a0 a1)
                                                                                        Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]
                                                                                    else
                                                                                      (do
                                                                                        let ct ← (pure (Value.long 19))
                                                                                        if Clj.equiv cx ct then
                                                                                          do
                                                                                            let t ← (pure x168)
                                                                                            let a0 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 0))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a1 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 1))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a2 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 2))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a3 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 3))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a4 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 4))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a5 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 5))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a6 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 6))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a7 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 7))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a8 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 8))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a9 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 9))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a10 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 10))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a11 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 11))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a12 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 12))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a13 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 13))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a14 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 14))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a15 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 15))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a16 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 16))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a17 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 17))
                                                                                              Clj.nthM call a0 a1)
                                                                                            let a18 ← (do
                                                                                              let a0 ← (pure x169)
                                                                                              let a1 ← (pure (Value.long 18))
                                                                                              Clj.nthM call a0 a1)
                                                                                            Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18]
                                                                                        else
                                                                                          (do
                                                                                            let ct ← (pure (Value.long 20))
                                                                                            if Clj.equiv cx ct then
                                                                                              do
                                                                                                let t ← (pure x168)
                                                                                                let a0 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 0))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a1 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 1))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a2 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 2))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a3 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 3))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a4 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 4))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a5 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 5))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a6 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 6))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a7 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 7))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a8 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 8))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a9 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 9))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a10 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 10))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a11 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 11))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a12 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 12))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a13 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 13))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a14 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 14))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a15 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 15))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a16 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 16))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a17 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 17))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a18 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 18))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                let a19 ← (do
                                                                                                  let a0 ← (pure x169)
                                                                                                  let a1 ← (pure (Value.long 19))
                                                                                                  Clj.nthM call a0 a1)
                                                                                                Clj.jvirt call t "clojure.lang.IFn" "invoke(java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object,java.lang.Object)" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]
                                                                                            else
                                                                                              do
                                                                                                let x ← (do
                                                                                                  let a0 ← (do
                                                                                                    let a0 ← (pure (Value.str "No matching clause: "))
                                                                                                    let a1 ← (pure x171)
                                                                                                    let a0r ← Clj.realize call a0
                                                                                                    let a1r ← Clj.realize call a1
                                                                                                    liftRun (Clj.strV [a0r, a1r]))
                                                                                                  pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0))
                                                                                                Clj.throwV x
                                                                                          )
                                                                                      )
                                                                                  )
                                                                              )
                                                                          )
                                                                      )
                                                                  )
                                                              )
                                                          )
                                                      )
                                                  )
                                              )
                                          )
                                      )
                                  )
                              )
                          )
                      )
                  )
              )
          )

def fn_285 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_285_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.applyTo" args.length)

def fn_286_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let x7 := args.getD 2 Value.nil
  let x8 := args.getD 3 Value.nil
  let x9 := args.getD 4 Value.nil
  let x10 := args.getD 5 Value.nil
  let x11 := args.getD 6 Value.nil
  let x12 := args.getD 7 Value.nil
  let x13 := args.getD 8 Value.nil
  let x14 := args.getD 9 Value.nil
  let x15 := args.getD 10 Value.nil
  let x16 := args.getD 11 Value.nil
  let x17 := args.getD 12 Value.nil
  let x18 := args.getD 13 Value.nil
  do
    let x0 ← (do
      let t ← (pure x5)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x5)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x5)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (13)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x19 := args.getD 0 Value.nil
  let x20 := args.getD 1 Value.nil
  let x21 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x19)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x19)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x19)
      Clj.fieldM t "refs")
    do
      let t ← (pure x19)
      let a0 ← (pure x20)
      let a1 ← (pure x21)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]

def fn_286_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x25 := args.getD 0 Value.nil
  let x26 := args.getD 1 Value.nil
  let x27 := args.getD 2 Value.nil
  let x28 := args.getD 3 Value.nil
  let x29 := args.getD 4 Value.nil
  let x30 := args.getD 5 Value.nil
  let x31 := args.getD 6 Value.nil
  let x32 := args.getD 7 Value.nil
  let x33 := args.getD 8 Value.nil
  do
    let x0 ← (do
      let t ← (pure x25)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x25)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x25)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (8)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x34 := args.getD 0 Value.nil
  let x35 := args.getD 1 Value.nil
  let x36 := args.getD 2 Value.nil
  let x37 := args.getD 3 Value.nil
  let x38 := args.getD 4 Value.nil
  let x39 := args.getD 5 Value.nil
  let x40 := args.getD 6 Value.nil
  let x41 := args.getD 7 Value.nil
  let x42 := args.getD 8 Value.nil
  let x43 := args.getD 9 Value.nil
  let x44 := args.getD 10 Value.nil
  let x45 := args.getD 11 Value.nil
  let x46 := args.getD 12 Value.nil
  let x47 := args.getD 13 Value.nil
  let x48 := args.getD 14 Value.nil
  let x49 := args.getD 15 Value.nil
  let x50 := args.getD 16 Value.nil
  let x51 := args.getD 17 Value.nil
  let x52 := args.getD 18 Value.nil
  let x53 := args.getD 19 Value.nil
  let x54 := args.getD 20 Value.nil
  do
    let x0 ← (do
      let t ← (pure x34)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x34)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x34)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (20)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x58 := args.getD 0 Value.nil
  let x59 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x58)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x58)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x58)
      Clj.fieldM t "refs")
    do
      let t ← (pure x58)
      let a0 ← (pure x59)
      let a1 ← (pure Value.nil)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]

def fn_286_m5 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x60 := args.getD 0 Value.nil
  let x61 := args.getD 1 Value.nil
  let x62 := args.getD 2 Value.nil
  let x63 := args.getD 3 Value.nil
  let x64 := args.getD 4 Value.nil
  let x65 := args.getD 5 Value.nil
  let x66 := args.getD 6 Value.nil
  let x67 := args.getD 7 Value.nil
  let x68 := args.getD 8 Value.nil
  let x69 := args.getD 9 Value.nil
  let x70 := args.getD 10 Value.nil
  let x71 := args.getD 11 Value.nil
  let x72 := args.getD 12 Value.nil
  let x73 := args.getD 13 Value.nil
  let x74 := args.getD 14 Value.nil
  let x75 := args.getD 15 Value.nil
  let x76 := args.getD 16 Value.nil
  do
    let x0 ← (do
      let t ← (pure x60)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x60)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x60)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (16)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m6 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x77 := args.getD 0 Value.nil
  let x78 := args.getD 1 Value.nil
  let x79 := args.getD 2 Value.nil
  let x80 := args.getD 3 Value.nil
  let x81 := args.getD 4 Value.nil
  let x82 := args.getD 5 Value.nil
  let x83 := args.getD 6 Value.nil
  do
    let x0 ← (do
      let t ← (pure x77)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x77)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x77)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (6)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m7 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x84 := args.getD 0 Value.nil
  let x85 := args.getD 1 Value.nil
  let x86 := args.getD 2 Value.nil
  let x87 := args.getD 3 Value.nil
  let x88 := args.getD 4 Value.nil
  let x89 := args.getD 5 Value.nil
  let x90 := args.getD 6 Value.nil
  let x91 := args.getD 7 Value.nil
  do
    let x0 ← (do
      let t ← (pure x84)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x84)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x84)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (7)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m8 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x95 := args.getD 0 Value.nil
  let x96 := args.getD 1 Value.nil
  let x97 := args.getD 2 Value.nil
  let x98 := args.getD 3 Value.nil
  let x99 := args.getD 4 Value.nil
  let x100 := args.getD 5 Value.nil
  let x101 := args.getD 6 Value.nil
  let x102 := args.getD 7 Value.nil
  let x103 := args.getD 8 Value.nil
  let x104 := args.getD 9 Value.nil
  let x105 := args.getD 10 Value.nil
  let x106 := args.getD 11 Value.nil
  let x107 := args.getD 12 Value.nil
  let x108 := args.getD 13 Value.nil
  let x109 := args.getD 14 Value.nil
  do
    let x0 ← (do
      let t ← (pure x95)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x95)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x95)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (14)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m9 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x114 := args.getD 0 Value.nil
  let x115 := args.getD 1 Value.nil
  let x116 := args.getD 2 Value.nil
  let x117 := args.getD 3 Value.nil
  let x118 := args.getD 4 Value.nil
  let x119 := args.getD 5 Value.nil
  let x120 := args.getD 6 Value.nil
  let x121 := args.getD 7 Value.nil
  let x122 := args.getD 8 Value.nil
  let x123 := args.getD 9 Value.nil
  let x124 := args.getD 10 Value.nil
  let x125 := args.getD 11 Value.nil
  let x126 := args.getD 12 Value.nil
  let x127 := args.getD 13 Value.nil
  let x128 := args.getD 14 Value.nil
  let x129 := args.getD 15 Value.nil
  let x130 := args.getD 16 Value.nil
  let x131 := args.getD 17 Value.nil
  let x132 := args.getD 18 Value.nil
  let x133 := args.getD 19 Value.nil
  do
    let x0 ← (do
      let t ← (pure x114)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x114)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x114)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (19)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m10 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x136 := args.getD 0 Value.nil
  let x137 := args.getD 1 Value.nil
  let x138 := args.getD 2 Value.nil
  let x139 := args.getD 3 Value.nil
  let x140 := args.getD 4 Value.nil
  let x141 := args.getD 5 Value.nil
  let x142 := args.getD 6 Value.nil
  let x143 := args.getD 7 Value.nil
  let x144 := args.getD 8 Value.nil
  let x145 := args.getD 9 Value.nil
  let x146 := args.getD 10 Value.nil
  let x147 := args.getD 11 Value.nil
  let x148 := args.getD 12 Value.nil
  do
    let x0 ← (do
      let t ← (pure x136)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x136)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x136)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (12)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m11 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x172 := args.getD 0 Value.nil
  let x173 := args.getD 1 Value.nil
  let x174 := args.getD 2 Value.nil
  let x175 := args.getD 3 Value.nil
  let x176 := args.getD 4 Value.nil
  let x177 := args.getD 5 Value.nil
  let x178 := args.getD 6 Value.nil
  let x179 := args.getD 7 Value.nil
  let x180 := args.getD 8 Value.nil
  let x181 := args.getD 9 Value.nil
  let x182 := args.getD 10 Value.nil
  let x183 := args.getD 11 Value.nil
  let x184 := args.getD 12 Value.nil
  let x185 := args.getD 13 Value.nil
  let x186 := args.getD 14 Value.nil
  let x187 := args.getD 15 Value.nil
  let x188 := args.getD 16 Value.nil
  let x189 := args.getD 17 Value.nil
  let x190 := args.getD 18 Value.nil
  do
    let x0 ← (do
      let t ← (pure x172)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x172)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x172)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (18)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m12 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x192 := args.getD 0 Value.nil
  let x193 := args.getD 1 Value.nil
  let x194 := args.getD 2 Value.nil
  let x195 := args.getD 3 Value.nil
  let x196 := args.getD 4 Value.nil
  do
    let x0 ← (do
      let t ← (pure x192)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x192)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x192)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (4)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m13 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x198 := args.getD 0 Value.nil
  let x199 := args.getD 1 Value.nil
  let x200 := args.getD 2 Value.nil
  let x201 := args.getD 3 Value.nil
  let x202 := args.getD 4 Value.nil
  let x203 := args.getD 5 Value.nil
  let x204 := args.getD 6 Value.nil
  let x205 := args.getD 7 Value.nil
  let x206 := args.getD 8 Value.nil
  let x207 := args.getD 9 Value.nil
  let x208 := args.getD 10 Value.nil
  do
    let x0 ← (do
      let t ← (pure x198)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x198)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x198)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (10)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m14 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x209 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x209)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x209)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x209)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (0)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m15 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x210 := args.getD 0 Value.nil
  let x211 := args.getD 1 Value.nil
  let x212 := args.getD 2 Value.nil
  let x213 := args.getD 3 Value.nil
  let x214 := args.getD 4 Value.nil
  let x215 := args.getD 5 Value.nil
  let x216 := args.getD 6 Value.nil
  let x217 := args.getD 7 Value.nil
  let x218 := args.getD 8 Value.nil
  let x219 := args.getD 9 Value.nil
  do
    let x0 ← (do
      let t ← (pure x210)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x210)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x210)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (9)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m16 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x220 := args.getD 0 Value.nil
  let x221 := args.getD 1 Value.nil
  let x222 := args.getD 2 Value.nil
  let x223 := args.getD 3 Value.nil
  do
    let x0 ← (do
      let t ← (pure x220)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x220)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x220)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (3)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m17 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x241 := args.getD 0 Value.nil
  let x242 := args.getD 1 Value.nil
  let x243 := args.getD 2 Value.nil
  let x244 := args.getD 3 Value.nil
  let x245 := args.getD 4 Value.nil
  let x246 := args.getD 5 Value.nil
  let x247 := args.getD 6 Value.nil
  let x248 := args.getD 7 Value.nil
  let x249 := args.getD 8 Value.nil
  let x250 := args.getD 9 Value.nil
  let x251 := args.getD 10 Value.nil
  let x252 := args.getD 11 Value.nil
  let x253 := args.getD 12 Value.nil
  let x254 := args.getD 13 Value.nil
  let x255 := args.getD 14 Value.nil
  let x256 := args.getD 15 Value.nil
  let x257 := args.getD 16 Value.nil
  let x258 := args.getD 17 Value.nil
  do
    let x0 ← (do
      let t ← (pure x241)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x241)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x241)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (17)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m18 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x260 := args.getD 0 Value.nil
  let x261 := args.getD 1 Value.nil
  let x262 := args.getD 2 Value.nil
  let x263 := args.getD 3 Value.nil
  let x264 := args.getD 4 Value.nil
  let x265 := args.getD 5 Value.nil
  let x266 := args.getD 6 Value.nil
  let x267 := args.getD 7 Value.nil
  let x268 := args.getD 8 Value.nil
  let x269 := args.getD 9 Value.nil
  let x270 := args.getD 10 Value.nil
  let x271 := args.getD 11 Value.nil
  let x272 := args.getD 12 Value.nil
  let x273 := args.getD 13 Value.nil
  let x274 := args.getD 14 Value.nil
  let x275 := args.getD 15 Value.nil
  do
    let x0 ← (do
      let t ← (pure x260)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x260)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x260)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (15)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m19 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x282 := args.getD 0 Value.nil
  let x283 := args.getD 1 Value.nil
  let x284 := args.getD 2 Value.nil
  let x285 := args.getD 3 Value.nil
  let x286 := args.getD 4 Value.nil
  let x287 := args.getD 5 Value.nil
  do
    let x0 ← (do
      let t ← (pure x282)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x282)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x282)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (5)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286_m20 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x288 := args.getD 0 Value.nil
  let x289 := args.getD 1 Value.nil
  let x290 := args.getD 2 Value.nil
  let x291 := args.getD 3 Value.nil
  let x292 := args.getD 4 Value.nil
  let x293 := args.getD 5 Value.nil
  let x294 := args.getD 6 Value.nil
  let x295 := args.getD 7 Value.nil
  let x296 := args.getD 8 Value.nil
  let x297 := args.getD 9 Value.nil
  let x298 := args.getD 10 Value.nil
  let x299 := args.getD 11 Value.nil
  do
    let x0 ← (do
      let t ← (pure x288)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x288)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x288)
      Clj.fieldM t "refs")
    do
      let x ← (do
        let a0 ← (pure (Value.str "Wrong number of args (11)"))
        pure (Clj.exceptionV "java.lang.RuntimeException" a0))
      Clj.throwV x

def fn_286 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 14 => fn_286_m0 call env args
  | 3 => fn_286_m1 call env args
  | 9 => fn_286_m2 call env args
  | 21 => fn_286_m3 call env args
  | 2 => fn_286_m4 call env args
  | 17 => fn_286_m5 call env args
  | 7 => fn_286_m6 call env args
  | 8 => fn_286_m7 call env args
  | 15 => fn_286_m8 call env args
  | 20 => fn_286_m9 call env args
  | 13 => fn_286_m10 call env args
  | 19 => fn_286_m11 call env args
  | 5 => fn_286_m12 call env args
  | 11 => fn_286_m13 call env args
  | 1 => fn_286_m14 call env args
  | 10 => fn_286_m15 call env args
  | 4 => fn_286_m16 call env args
  | 18 => fn_286_m17 call env args
  | 16 => fn_286_m18 call env args
  | 6 => fn_286_m19 call env args
  | 12 => fn_286_m20 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.invoke" args.length)

def fn_287_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x280 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x280)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x280)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x280)
      Clj.fieldM t "refs")
    do
      let t ← (do
        let a0 ← (pure x280)
        fn_147 call [] [a0])
      Clj.jvirt call t "clojure.lang.IHashEq" "hasheq()" []

def fn_287 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_287_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.hasheq" args.length)

def fn_288_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x225 := args.getD 0 Value.nil
  let x226 := args.getD 1 Value.nil
  let x227 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x225)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x225)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x225)
      Clj.fieldM t "refs")
    do
      let t ← (pure x225)
      let a0 ← (pure x226)
      let a1 ← (pure x227)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]

def fn_288_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x309 := args.getD 0 Value.nil
  let x310 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x309)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x309)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x309)
      Clj.fieldM t "refs")
    do
      let t ← (pure x309)
      let a0 ← (pure x310)
      let a1 ← (pure Value.nil)
      Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]

def fn_288 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_288_m0 call env args
  | 2 => fn_288_m1 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.valAt" args.length)

def fn_289_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x149 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x149)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x149)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x149)
      Clj.fieldM t "refs")
    do
      let a0 ← (pure x2)
      Clj.alengthM a0

def fn_289 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_289_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.count" args.length)

def fn_290_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x191 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x191)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x191)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x191)
      Clj.fieldM t "refs")
    pure (Value.vec [])

def fn_290 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_290_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.empty" args.length)

def fn_291_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x161 := args.getD 0 Value.nil
  let x162 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x161)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x161)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x161)
      Clj.fieldM t "refs")
    do
      let x163 ← (do
        let a0 ← (pure x162)
        fn_148 call [] [a0])
      (do
        let t ← (pure x163)
        if truthy t then
          do
            let a0 ← (pure x162)
            let a1 ← (do
              let a0 ← (pure (Value.vec []))
              let a1 ← (pure x161)
              fn_136 call [] [a0, a1])
            Clj.equivM call a0 a1
        else
          pure x163
      )

def fn_291 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_291_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.equiv" args.length)

def fn_292_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x3)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x3)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x3)
      Clj.fieldM t "refs")
    do
      let x4 ← (do
        let t ← (pure x3)
        Clj.jvirt call t "clojure.lang.Counted" "count()" [])
      (do
        let t ← (do
        let a0 ← (pure x4)
        let a0r ← Clj.realize call a0
        liftRun (Clj.isPosV a0r))
        if truthy t then
          do
            let a0 ← (pure x3)
            let a1 ← (do
              let a0 ← (pure x4)
              let a0r ← Clj.realize call a0
              liftRun (Clj.dec a0r))
            Clj.nthM call a0 a1
        else
          pure Value.nil
      )

def fn_292 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_292_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.peek" args.length)

def fn_293_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x276 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x276)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x276)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x276)
      Clj.fieldM t "refs")
    do
      let a0 ← (do
        let a0 ← (pure x276)
        fn_147 call [] [a0])
      fn_139 call [] [a0]

def fn_293 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_293_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.pop" args.length)

def fn_294_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x22 := args.getD 0 Value.nil
  let x23 := args.getD 1 Value.nil
  let x24 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x22)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x22)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x22)
      Clj.fieldM t "refs")
    do
      let t ← (do
        let a0 ← (pure x22)
        fn_147 call [] [a0])
      let a0 ← (pure x23)
      let a1 ← (pure x24)
      Clj.jvirt call t "clojure.lang.IPersistentVector" "assocN(int,java.lang.Object)" [a0, a1]

def fn_294 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_294_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.assocN" args.length)

def fn_295_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x93 := args.getD 0 Value.nil
  let x94 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x93)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x93)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x93)
      Clj.fieldM t "refs")
    do
      let t ← (do
        let a0 ← (pure x93)
        fn_147 call [] [a0])
      let a0 ← (pure x94)
      Clj.jvirt call t "clojure.lang.IPersistentCollection" "cons(java.lang.Object)" [a0]

def fn_295 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_295_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.cons" args.length)

def fn_296_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x197 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x197)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x197)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x197)
      Clj.fieldM t "refs")
    do
      let t ← (pure x197)
      Clj.jvirt call t "clojure.lang.Counted" "count()" []

def fn_296 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_296_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.length" args.length)

def fn_297_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x110 := args.getD 0 Value.nil
  let x111 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x110)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x110)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x110)
      Clj.fieldM t "refs")
    do
      let t ← (pure x110)
      let a0 ← (pure x111)
      let a1 ← (do
        let f ← (pure x111)
        call f [])
      Clj.jvirt call t "clojure.lang.IReduceInit" "reduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_297 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_297_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.reduce" args.length)

def fn_298_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x300 := args.getD 0 Value.nil
  let x301 := args.getD 1 Value.nil
  let x302 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x300)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x300)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x300)
      Clj.fieldM t "refs")
    do
      let x303 ← (pure x302)
      let x304 ← (pure (Value.long 0))
      let rec loop_298_11 (fuel : Nat) (x303 : Value) (x304 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            (do
              let t ← (do
              let a0 ← (pure x304)
              let a1 ← (do
                let a0 ← (pure x2)
                Clj.alengthM a0)
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              liftRun (Clj.lt a0r a1r))
              if truthy t then
                do
                  let x305 ← (do
                    let f ← (pure x301)
                    let a0 ← (pure x303)
                    let a1 ← (do
                      let t ← (pure x300)
                      let a0 ← (pure x304)
                      Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                    call f [a0, a1])
                  (do
                    let t ← (do
                    let a0 ← (pure x305)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.isReducedV a0r))
                    if truthy t then
                      do
                        let a0 ← (pure x305)
                        Clj.derefM call a0
                    else
                      do
                        let a0 ← (pure x305)
                        let a1 ← (do
                          let a0 ← (pure x304)
                          let a0r ← Clj.realize call a0
                          liftRun (Clj.inc a0r))
                        loop_298_11 nfuel a0 a1
                  )
              else
                pure x303
            )
      loop_298_11 1000000 x303 x304

def fn_298 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_298_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.reduce" args.length)

def fn_300_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c1 := env.getD 0 Value.nil
  let c2 := env.getD 1 Value.nil
  let c229 := env.getD 2 Value.nil
  let c235 := env.getD 3 Value.nil
  do
    let x236 ← (pure c235)
    do
      let _ ← (do
        let x ← (pure x236)
        Clj.monitorEnterV x)
      Clj.tryV
        (
          do
            let x237 ← (do
              let x238 ← (do
                let a0 ← (pure c2)
                let a1 ← (do
                  let a0 ← (pure c229)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.intCastV a0r))
                Clj.agetM a0 a1)
              (do
                let t ← (pure x238)
                if truthy t then
                  do
                    let x239 ← (pure x238)
                    do
                      let t ← (pure x239)
                      (fun r => Clj.getF r "referent") t
                else
                  pure Value.nil
              ))
            (do
              let t ← (pure x237)
              if truthy t then
                pure x237
              else
                do
                  let x240 ← (do
                    let f ← (pure c1)
                    let a0 ← (pure c229)
                    call f [a0])
                  do
                    let _ ← (do
                      let a0 ← (pure c2)
                      let a1 ← (do
                        let a0 ← (pure c229)
                        let a0r ← Clj.realize call a0
                        liftRun (Clj.intCastV a0r))
                      let a2 ← (do
                        let a0 ← (pure x240)
                        Clj.newObj "java.lang.ref.SoftReference" [("referent", a0)])
                      Clj.asetM a0 a1 a2)
                    pure x240
            )
        )
        []
        (some (
          do
            let x ← (pure x236)
            Clj.monitorExitV x
        ))

def fn_300 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_300_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector$fn" args.length)

def fn_299_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x228 := args.getD 0 Value.nil
  let x229 := args.getD 1 Value.nil
  let x230 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x228)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x228)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x228)
      Clj.fieldM t "refs")
    do
      let x231 ← (do
        let a0 ← (pure x2)
        let a1 ← (do
          let a0 ← (pure x229)
          let a0r ← Clj.realize call a0
          liftRun (Clj.intCastV a0r))
        Clj.agetM a0 a1)
      let x232 ← ((do
        let t ← (pure x231)
        if truthy t then
          do
            let t ← (pure x231)
            (fun r => Clj.getF r "referent") t
        else
          pure Value.nil
      ))
      do
        let x233 ← (pure x232)
        (do
          let t ← (pure x233)
          if truthy t then
            pure x233
          else
            do
              let x234 ← (do
                let x235 ← (pure x231)
                do
                  fn_300 call [x1, x2, x229, x235] [])
              (do
                let t ← (pure x234)
                if truthy t then
                  pure x234
                else
                  pure x230
              )
        )

def fn_299_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x277 := args.getD 0 Value.nil
  let x278 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x277)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x277)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x277)
      Clj.fieldM t "refs")
    (do
      let t ← (do
      let x279 ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (pure x278)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.lte a0r a1r))
      (do
        let t ← (pure x279)
        if truthy t then
          do
            let a0 ← (pure x278)
            let a1 ← (do
              let t ← (pure x277)
              Clj.jvirt call t "clojure.lang.Counted" "count()" [])
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.lt a0r a1r)
        else
          pure x279
      ))
      if truthy t then
        do
          let t ← (pure x277)
          let a0 ← (pure x278)
          let a1 ← (pure Value.nil)
          Clj.jvirt call t "clojure.lang.Indexed" "nth(int,java.lang.Object)" [a0, a1]
      else
        do
          let x ← (do
            pure (Clj.exceptionV "java.lang.IndexOutOfBoundsException" Value.nil))
          Clj.throwV x
    )

def fn_299 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_299_m0 call env args
  | 2 => fn_299_m1 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.nth" args.length)

def fn_301_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x224 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x224)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x224)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x224)
      Clj.fieldM t "refs")
    do
      let a0 ← (do
        let a0 ← (pure x224)
        fn_147 call [] [a0])
      fn_143 call [] [a0]

def fn_301 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_301_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.rseq" args.length)

def fn_304_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c164 := env.getD 0 Value.nil
  let c166 := env.getD 1 Value.nil
  let c167 := env.getD 2 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure c164)
      let a1 ← (pure c166)
      Clj.nthM call a0 a1)
    let a1 ← (do
      let f ← (pure c167)
      let a0 ← (do
        let a0 ← (pure c166)
        let a0r ← Clj.realize call a0
        liftRun (Clj.inc a0r))
      call f [a0])
    Clj.consM a0 a1

def fn_304 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_304_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector$seq_from$fn" args.length)

def fn_303_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x166 := args.getD 0 Value.nil
  let c2 := env.getD 0 Value.nil
  let c164 := env.getD 1 Value.nil
  let x167 := Value.closure 303 env
  (do
    let t ← (do
    let a0 ← (pure x166)
    let a1 ← (do
      let a0 ← (pure c2)
      Clj.alengthM a0)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.lt a0r a1r))
    if truthy t then
      do
        let a0 ← (pure (Value.closure 304 [c164, x166, x167]))
        Clj.lazySeq a0
    else
      pure Value.nil
  )

def fn_303 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_303_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector$seq_from" args.length)

def fn_302_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x164 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x164)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x164)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x164)
      Clj.fieldM t "refs")
    do
      let x20000002 ← (Clj.newObj "clj2lean.LetFn" [])
      let x165 ← (pure (Value.closure 303 [x2, x164]))
      let x20000003 ← (do
        let _ ← Clj.setF x20000002 "165" x165
        pure Value.nil)
      do
        let f ← (pure x165)
        let a0 ← (pure (Value.long 0))
        call f [a0]

def fn_302 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_302_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.seq" args.length)

def fn_305_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x134 := args.getD 0 Value.nil
  let x135 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x134)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x134)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x134)
      Clj.fieldM t "refs")
    do
      let a0 ← (pure x134)
      let a1 ← (pure x135)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1

def fn_305 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_305_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.equals" args.length)

def fn_306_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x281 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x281)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x281)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x281)
      Clj.fieldM t "refs")
    do
      let t ← (do
        let a0 ← (pure x281)
        fn_147 call [] [a0])
      Clj.jvirt call t "java.lang.Object" "hashCode()" []

def fn_306 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_306_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.hashCode" args.length)

def fn_307_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x150 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x150)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x150)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x150)
      Clj.fieldM t "refs")
    do
      let x151 ← (liftRun (Clj.externalV "unmodeled new java.lang.StringBuilder"))
      do
        let _ ← (do
          let t ← (pure x151)
          let a0 ← (pure (Value.str "(SoftVector "))
          Clj.jvirt call t "java.lang.StringBuilder" "append(java.lang.String)" [a0])
        let _ ← (do
          let t ← (pure x151)
          let a0 ← (do
            let a0 ← (pure x0)
            fn_140 call [] [a0])
          Clj.jvirt call t "java.lang.StringBuilder" "append(java.lang.String)" [a0])
        let _ ← (do
          let t ← (pure x151)
          let a0 ← (pure (Value.str " ["))
          Clj.jvirt call t "java.lang.StringBuilder" "append(java.lang.String)" [a0])
        let _ ← (do
          let x152 ← (do
            let a0 ← (pure x2)
            Clj.seqM call a0)
          let x153 ← (pure Value.nil)
          let x154 ← (pure (Value.long 0))
          let x155 ← (pure (Value.long 0))
          let rec loop_307_12 (fuel : Nat) (x152 : Value) (x153 : Value) (x154 : Value) (x155 : Value) : M Value :=
            match fuel with
            | 0 => .error .fuel
            | nfuel + 1 =>
                (do
                  let t ← (do
                  let a0 ← (pure x155)
                  let a1 ← (pure x154)
                  let a0r ← Clj.realize call a0
                  let a1r ← Clj.realize call a1
                  liftRun (Clj.lt a0r a1r))
                  if truthy t then
                    do
                      let x156 ← (do
                        let t ← (pure x153)
                        let a0 ← (pure x155)
                        Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                      do
                        let _ ← (do
                          let t ← (pure x151)
                          let a0 ← ((do
                            let t ← (do
                            let t ← (pure x156)
                            (fun r => Clj.getF r "referent") t)
                            if truthy t then
                              pure (Value.str "▒")
                            else
                              pure (Value.str " ")
                          ))
                          Clj.jvirt call t "java.lang.StringBuilder" "append(java.lang.String)" [a0])
                        do
                          let a0 ← (pure x152)
                          let a1 ← (pure x153)
                          let a2 ← (pure x154)
                          let a3 ← (do
                            let a0 ← (pure x155)
                            let a0r ← Clj.realize call a0
                            liftRun (Clj.uncheckedIncV a0r))
                          loop_307_12 nfuel a0 a1 a2 a3
                  else
                    do
                      let x157 ← (do
                        let a0 ← (pure x152)
                        Clj.seqM call a0)
                      (do
                        let t ← (pure x157)
                        if truthy t then
                          do
                            let x158 ← (pure x157)
                            (do
                              let t ← (do
                              let a0 ← (pure x158)
                              fn_130 call [] [a0])
                              if truthy t then
                                do
                                  let x159 ← (do
                                    let a0 ← (pure x158)
                                    fn_128 call [] [a0])
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x158)
                                      fn_129 call [] [a0])
                                    let a1 ← (pure x159)
                                    let a2 ← (do
                                      let a0 ← (do
                                        let a0 ← (pure x159)
                                        Clj.countM call a0)
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.intCastV a0r))
                                    let a3 ← (do
                                      let a0 ← (pure (Value.long 0))
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.intCastV a0r))
                                    loop_307_12 nfuel a0 a1 a2 a3
                              else
                                do
                                  let x160 ← (do
                                    let a0 ← (pure x158)
                                    Clj.firstM call a0)
                                  do
                                    let _ ← (do
                                      let t ← (pure x151)
                                      let a0 ← ((do
                                        let t ← (do
                                        let t ← (pure x160)
                                        (fun r => Clj.getF r "referent") t)
                                        if truthy t then
                                          pure (Value.str "▒")
                                        else
                                          pure (Value.str " ")
                                      ))
                                      Clj.jvirt call t "java.lang.StringBuilder" "append(java.lang.String)" [a0])
                                    do
                                      let a0 ← (do
                                        let a0 ← (pure x158)
                                        Clj.nextM call a0)
                                      let a1 ← (pure Value.nil)
                                      let a2 ← (pure (Value.long 0))
                                      let a3 ← (pure (Value.long 0))
                                      loop_307_12 nfuel a0 a1 a2 a3
                            )
                        else
                          pure Value.nil
                      )
                )
          loop_307_12 1000000 x152 x153 x154 x155)
        do
          let t ← (pure x151)
          let a0 ← (pure (Value.str "])"))
          Clj.jvirt call t "java.lang.StringBuilder" "append(java.lang.String)" [a0]

def fn_307 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_307_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.toString" args.length)

def fn_308_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x92 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x92)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x92)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x92)
      Clj.fieldM t "refs")
    do
      let t ← (pure x92)
      Clj.jvirt call t "clojure.lang.IFn" "invoke()" []

def fn_308 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_308_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.run" args.length)

def fn_309_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x55 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x55)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x55)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x55)
      Clj.fieldM t "refs")
    do
      let t ← (pure x55)
      Clj.jvirt call t "clojure.lang.IFn" "invoke()" []

def fn_309 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_309_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.call" args.length)

def fn_310_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x259 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x259)
      Clj.fieldM t "name")
    let x1 ← (do
      let t ← (pure x259)
      Clj.fieldM t "load-nth")
    let x2 ← (do
      let t ← (pure x259)
      Clj.fieldM t "refs")
    pure x259

def fn_310 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_310_m0 call env args
  | _ => .error (.arity "jepsen.history.core.SoftVector.chunks" args.length)

def fn_311_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  do
    do
      let t ← (pure x10)
      Clj.fieldM t "a"

def fn_311 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_311_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.a" args.length)

def fn_312_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  do
    do
      let t ← (pure x9)
      Clj.fieldM t "b"

def fn_312 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_312_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.b" args.length)

def fn_313_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_313 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_313_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.set_a_BANG_" args.length)

def fn_314_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_314 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_314_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.set_b_BANG_" args.length)

def fn_315_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_315 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_315_m0 call env args
  | _ => .error (.arity "tesser.utils.UnsafePair.set_both_BANG_" args.length)

def fn_316_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.util.Date" "getTime()" []

def fn_316 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_316_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_317_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.time.Instant" "toEpochMilli()" []

def fn_317 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_317_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_318_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_318 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_318_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_320_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_320 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_320_m0 call env args
  | _ => .error (.arity "clojure.core$fn$fn" args.length)

def fn_319_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 320 [x4]))
    let a1 ← (pure x5)
    let a2 ← (pure x3)
    Clj.reduceM call a0 a1 a2

def fn_319 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_319_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_321_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  let x10 := args.getD 2 Value.nil
  do
    let t ← (pure x8)
    let a0 ← (pure x9)
    let a1 ← (pure x10)
    Clj.jvirt call t "clojure.lang.IKVReduce" "kvreduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_321 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_321_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_322_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure (Value.vec [])

def fn_322 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_322_m0 call env args
  | _ => .error (.arity "jepsen.history.core$fn" args.length)

def fn_323_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let t ← (pure (Value.closure 158 []))
    let a0 ← (call (Value.closure 156 []) [])
    let a1 ← (pure x1)
    Clj.jvirt call t "clojure.lang.IFn$LOO" "invokePrim(long,java.lang.Object)" [a0, a1]

def fn_323 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_323_m0 call env args
  | _ => .error (.arity "jepsen.history.core$fn" args.length)

def fn_324_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let t ← (pure (Value.closure 160 []))
    let a0 ← (call (Value.closure 156 []) [])
    let a1 ← (pure x2)
    Clj.jvirt call t "clojure.lang.IFn$LOO" "invokePrim(long,java.lang.Object)" [a0, a1]

def fn_324 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_324_m0 call env args
  | _ => .error (.arity "jepsen.history.core$fn" args.length)

/-- `clojure.core.protocols/coll-reduce`: protocol `clojure.core.protocols/CollReduce`'s method, dispatched on its first argument. -/
def fn_325 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core.protocols/CollReduce" "clojure.core.protocols.CollReduce" "coll_reduce" [] args

/-- `clojure.core.protocols/kv-reduce`: protocol `clojure.core.protocols/IKVReduce`'s method, dispatched on its first argument. -/
def fn_326 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core.protocols/IKVReduce" "clojure.core.protocols.IKVReduce" "kv_reduce" [("nil", Value.closure 318 []), ("java.lang.Object", Value.closure 319 []), ("clojure.lang.IKVReduce", Value.closure 321 [])] args

/-- `clojure.core/inst-ms*`: protocol `clojure.core/Inst`'s method, dispatched on its first argument. -/
def fn_327 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "clojure.core/Inst" "clojure.core.Inst" "inst_ms_STAR_" [("java.util.Date", Value.closure 316 []), ("java.time.Instant", Value.closure 317 [])] args

/-- `jepsen.history.core/chunks`: protocol `jepsen.history.core/Chunkable`'s method, dispatched on its first argument. -/
def fn_328 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "jepsen.history.core/Chunkable" "jepsen.history.core.Chunkable" "chunks" [("jepsen.history.core.Chunked", Value.closure 244 []), ("jepsen.history.core.SoftChunkedVector", Value.closure 245 []), ("jepsen.history.core.SoftVector", Value.closure 246 []), ("nil", Value.closure 322 []), ("clojure.lang.IPersistentVector", Value.closure 323 []), ("clojure.lang.Seqable", Value.closure 324 [])] args

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 152 => some (fn_152 call env args)
  | 157 => some (fn_157 call env args)
  | 151 => some (fn_151 call env args)
  | 100 => some (fn_100 call env args)
  | 101 => some (fn_101 call env args)
  | 102 => some (fn_102 call env args)
  | 148 => some (fn_148 call env args)
  | 147 => some (fn_147 call env args)
  | 103 => some (fn_103 call env args)
  | 104 => some (fn_104 call env args)
  | 105 => some (fn_105 call env args)
  | 131 => some (fn_131 call env args)
  | 134 => some (fn_134 call env args)
  | 144 => some (fn_144 call env args)
  | 106 => some (fn_106 call env args)
  | 107 => some (fn_107 call env args)
  | 108 => some (fn_108 call env args)
  | 109 => some (fn_109 call env args)
  | 111 => some (fn_111 call env args)
  | 110 => some (fn_110 call env args)
  | 112 => some (fn_112 call env args)
  | 113 => some (fn_113 call env args)
  | 137 => some (fn_137 call env args)
  | 145 => some (fn_145 call env args)
  | 136 => some (fn_136 call env args)
  | 114 => some (fn_114 call env args)
  | 115 => some (fn_115 call env args)
  | 116 => some (fn_116 call env args)
  | 153 => some (fn_153 call env args)
  | 117 => some (fn_117 call env args)
  | 173 => some (fn_173 call env args)
  | 174 => some (fn_174 call env args)
  | 141 => some (fn_141 call env args)
  | 118 => some (fn_118 call env args)
  | 150 => some (fn_150 call env args)
  | 193 => some (fn_193 call env args)
  | 149 => some (fn_149 call env args)
  | 120 => some (fn_120 call env args)
  | 119 => some (fn_119 call env args)
  | 121 => some (fn_121 call env args)
  | 122 => some (fn_122 call env args)
  | 123 => some (fn_123 call env args)
  | 124 => some (fn_124 call env args)
  | 125 => some (fn_125 call env args)
  | 127 => some (fn_127 call env args)
  | 126 => some (fn_126 call env args)
  | 128 => some (fn_128 call env args)
  | 129 => some (fn_129 call env args)
  | 130 => some (fn_130 call env args)
  | 133 => some (fn_133 call env args)
  | 132 => some (fn_132 call env args)
  | 135 => some (fn_135 call env args)
  | 164 => some (fn_164 call env args)
  | 242 => some (fn_242 call env args)
  | 201 => some (fn_201 call env args)
  | 237 => some (fn_237 call env args)
  | 212 => some (fn_212 call env args)
  | 163 => some (fn_163 call env args)
  | 177 => some (fn_177 call env args)
  | 176 => some (fn_176 call env args)
  | 178 => some (fn_178 call env args)
  | 179 => some (fn_179 call env args)
  | 180 => some (fn_180 call env args)
  | 196 => some (fn_196 call env args)
  | 197 => some (fn_197 call env args)
  | 198 => some (fn_198 call env args)
  | 199 => some (fn_199 call env args)
  | 181 => some (fn_181 call env args)
  | 183 => some (fn_183 call env args)
  | 182 => some (fn_182 call env args)
  | 175 => some (fn_175 call env args)
  | 138 => some (fn_138 call env args)
  | 139 => some (fn_139 call env args)
  | 171 => some (fn_171 call env args)
  | 189 => some (fn_189 call env args)
  | 191 => some (fn_191 call env args)
  | 140 => some (fn_140 call env args)
  | 142 => some (fn_142 call env args)
  | 143 => some (fn_143 call env args)
  | 146 => some (fn_146 call env args)
  | 155 => some (fn_155 call env args)
  | 184 => some (fn_184 call env args)
  | 154 => some (fn_154 call env args)
  | 156 => some (fn_156 call env args)
  | 192 => some (fn_192 call env args)
  | 159 => some (fn_159 call env args)
  | 158 => some (fn_158 call env args)
  | 238 => some (fn_238 call env args)
  | 200 => some (fn_200 call env args)
  | 203 => some (fn_203 call env args)
  | 202 => some (fn_202 call env args)
  | 214 => some (fn_214 call env args)
  | 239 => some (fn_239 call env args)
  | 241 => some (fn_241 call env args)
  | 216 => some (fn_216 call env args)
  | 243 => some (fn_243 call env args)
  | 215 => some (fn_215 call env args)
  | 213 => some (fn_213 call env args)
  | 186 => some (fn_186 call env args)
  | 188 => some (fn_188 call env args)
  | 187 => some (fn_187 call env args)
  | 185 => some (fn_185 call env args)
  | 160 => some (fn_160 call env args)
  | 162 => some (fn_162 call env args)
  | 211 => some (fn_211 call env args)
  | 210 => some (fn_210 call env args)
  | 161 => some (fn_161 call env args)
  | 167 => some (fn_167 call env args)
  | 166 => some (fn_166 call env args)
  | 168 => some (fn_168 call env args)
  | 169 => some (fn_169 call env args)
  | 170 => some (fn_170 call env args)
  | 165 => some (fn_165 call env args)
  | 172 => some (fn_172 call env args)
  | 209 => some (fn_209 call env args)
  | 190 => some (fn_190 call env args)
  | 195 => some (fn_195 call env args)
  | 205 => some (fn_205 call env args)
  | 206 => some (fn_206 call env args)
  | 207 => some (fn_207 call env args)
  | 208 => some (fn_208 call env args)
  | 204 => some (fn_204 call env args)
  | 240 => some (fn_240 call env args)
  | 217 => some (fn_217 call env args)
  | 218 => some (fn_218 call env args)
  | 219 => some (fn_219 call env args)
  | 220 => some (fn_220 call env args)
  | 221 => some (fn_221 call env args)
  | 236 => some (fn_236 call env args)
  | 194 => some (fn_194 call env args)
  | 223 => some (fn_223 call env args)
  | 222 => some (fn_222 call env args)
  | 225 => some (fn_225 call env args)
  | 224 => some (fn_224 call env args)
  | 227 => some (fn_227 call env args)
  | 226 => some (fn_226 call env args)
  | 229 => some (fn_229 call env args)
  | 228 => some (fn_228 call env args)
  | 231 => some (fn_231 call env args)
  | 230 => some (fn_230 call env args)
  | 233 => some (fn_233 call env args)
  | 232 => some (fn_232 call env args)
  | 235 => some (fn_235 call env args)
  | 234 => some (fn_234 call env args)
  | 244 => some (fn_244 call env args)
  | 245 => some (fn_245 call env args)
  | 246 => some (fn_246 call env args)
  | 247 => some (fn_247 call env args)
  | 248 => some (fn_248 call env args)
  | 250 => some (fn_250 call env args)
  | 249 => some (fn_249 call env args)
  | 251 => some (fn_251 call env args)
  | 252 => some (fn_252 call env args)
  | 253 => some (fn_253 call env args)
  | 254 => some (fn_254 call env args)
  | 255 => some (fn_255 call env args)
  | 256 => some (fn_256 call env args)
  | 257 => some (fn_257 call env args)
  | 258 => some (fn_258 call env args)
  | 259 => some (fn_259 call env args)
  | 260 => some (fn_260 call env args)
  | 261 => some (fn_261 call env args)
  | 262 => some (fn_262 call env args)
  | 263 => some (fn_263 call env args)
  | 264 => some (fn_264 call env args)
  | 265 => some (fn_265 call env args)
  | 266 => some (fn_266 call env args)
  | 267 => some (fn_267 call env args)
  | 269 => some (fn_269 call env args)
  | 268 => some (fn_268 call env args)
  | 270 => some (fn_270 call env args)
  | 271 => some (fn_271 call env args)
  | 272 => some (fn_272 call env args)
  | 273 => some (fn_273 call env args)
  | 274 => some (fn_274 call env args)
  | 275 => some (fn_275 call env args)
  | 276 => some (fn_276 call env args)
  | 277 => some (fn_277 call env args)
  | 278 => some (fn_278 call env args)
  | 279 => some (fn_279 call env args)
  | 280 => some (fn_280 call env args)
  | 281 => some (fn_281 call env args)
  | 282 => some (fn_282 call env args)
  | 283 => some (fn_283 call env args)
  | 284 => some (fn_284 call env args)
  | 285 => some (fn_285 call env args)
  | 286 => some (fn_286 call env args)
  | 287 => some (fn_287 call env args)
  | 288 => some (fn_288 call env args)
  | 289 => some (fn_289 call env args)
  | 290 => some (fn_290 call env args)
  | 291 => some (fn_291 call env args)
  | 292 => some (fn_292 call env args)
  | 293 => some (fn_293 call env args)
  | 294 => some (fn_294 call env args)
  | 295 => some (fn_295 call env args)
  | 296 => some (fn_296 call env args)
  | 297 => some (fn_297 call env args)
  | 298 => some (fn_298 call env args)
  | 300 => some (fn_300 call env args)
  | 299 => some (fn_299 call env args)
  | 301 => some (fn_301 call env args)
  | 304 => some (fn_304 call env args)
  | 303 => some (fn_303 call env args)
  | 302 => some (fn_302 call env args)
  | 305 => some (fn_305 call env args)
  | 306 => some (fn_306 call env args)
  | 307 => some (fn_307 call env args)
  | 308 => some (fn_308 call env args)
  | 309 => some (fn_309 call env args)
  | 310 => some (fn_310 call env args)
  | 311 => some (fn_311 call env args)
  | 312 => some (fn_312 call env args)
  | 313 => some (fn_313 call env args)
  | 314 => some (fn_314 call env args)
  | 315 => some (fn_315 call env args)
  | 316 => some (fn_316 call env args)
  | 317 => some (fn_317 call env args)
  | 318 => some (fn_318 call env args)
  | 320 => some (fn_320 call env args)
  | 319 => some (fn_319 call env args)
  | 321 => some (fn_321 call env args)
  | 322 => some (fn_322 call env args)
  | 323 => some (fn_323 call env args)
  | 324 => some (fn_324 call env args)
  | 325 => some (fn_325 call env args)
  | 326 => some (fn_326 call env args)
  | 327 => some (fn_327 call env args)
  | 328 => some (fn_328 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | "clojure.core.Eduction", "iterator", 0 => some 248
  | "clojure.core.Eduction", "reduce", 2 => some 247
  | "jepsen.history.core.Chunked", "chunks", 0 => some 251
  | "jepsen.history.core.Chunked", "reduce", 2 => some 249
  | "jepsen.history.core.SoftChunkedVector", "applyTo", 1 => some 255
  | "jepsen.history.core.SoftChunkedVector", "assoc", 2 => some 252
  | "jepsen.history.core.SoftChunkedVector", "assocN", 2 => some 264
  | "jepsen.history.core.SoftChunkedVector", "call", 0 => some 280
  | "jepsen.history.core.SoftChunkedVector", "chunks", 0 => some 281
  | "jepsen.history.core.SoftChunkedVector", "cons", 1 => some 265
  | "jepsen.history.core.SoftChunkedVector", "containsKey", 1 => some 253
  | "jepsen.history.core.SoftChunkedVector", "count", 0 => some 259
  | "jepsen.history.core.SoftChunkedVector", "empty", 0 => some 260
  | "jepsen.history.core.SoftChunkedVector", "entryAt", 1 => some 254
  | "jepsen.history.core.SoftChunkedVector", "equals", 1 => some 276
  | "jepsen.history.core.SoftChunkedVector", "equiv", 1 => some 261
  | "jepsen.history.core.SoftChunkedVector", "forEach", 1 => some 273
  | "jepsen.history.core.SoftChunkedVector", "hashCode", 0 => some 277
  | "jepsen.history.core.SoftChunkedVector", "hasheq", 0 => some 257
  | "jepsen.history.core.SoftChunkedVector", "invoke", 0 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 1 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 2 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 3 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 4 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 5 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 6 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 7 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 8 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 9 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 10 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 11 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 12 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 13 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 14 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 15 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 16 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 17 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 18 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 19 => some 256
  | "jepsen.history.core.SoftChunkedVector", "invoke", 20 => some 256
  | "jepsen.history.core.SoftChunkedVector", "iterator", 0 => some 274
  | "jepsen.history.core.SoftChunkedVector", "length", 0 => some 266
  | "jepsen.history.core.SoftChunkedVector", "nth", 1 => some 270
  | "jepsen.history.core.SoftChunkedVector", "nth", 2 => some 270
  | "jepsen.history.core.SoftChunkedVector", "peek", 0 => some 262
  | "jepsen.history.core.SoftChunkedVector", "pop", 0 => some 263
  | "jepsen.history.core.SoftChunkedVector", "reduce", 1 => some 267
  | "jepsen.history.core.SoftChunkedVector", "reduce", 2 => some 268
  | "jepsen.history.core.SoftChunkedVector", "rseq", 0 => some 271
  | "jepsen.history.core.SoftChunkedVector", "run", 0 => some 279
  | "jepsen.history.core.SoftChunkedVector", "seq", 0 => some 272
  | "jepsen.history.core.SoftChunkedVector", "spliterator", 0 => some 275
  | "jepsen.history.core.SoftChunkedVector", "toString", 0 => some 278
  | "jepsen.history.core.SoftChunkedVector", "valAt", 1 => some 258
  | "jepsen.history.core.SoftChunkedVector", "valAt", 2 => some 258
  | "jepsen.history.core.SoftVector", "applyTo", 1 => some 285
  | "jepsen.history.core.SoftVector", "assoc", 2 => some 282
  | "jepsen.history.core.SoftVector", "assocN", 2 => some 294
  | "jepsen.history.core.SoftVector", "call", 0 => some 309
  | "jepsen.history.core.SoftVector", "chunks", 0 => some 310
  | "jepsen.history.core.SoftVector", "cons", 1 => some 295
  | "jepsen.history.core.SoftVector", "containsKey", 1 => some 283
  | "jepsen.history.core.SoftVector", "count", 0 => some 289
  | "jepsen.history.core.SoftVector", "empty", 0 => some 290
  | "jepsen.history.core.SoftVector", "entryAt", 1 => some 284
  | "jepsen.history.core.SoftVector", "equals", 1 => some 305
  | "jepsen.history.core.SoftVector", "equiv", 1 => some 291
  | "jepsen.history.core.SoftVector", "hashCode", 0 => some 306
  | "jepsen.history.core.SoftVector", "hasheq", 0 => some 287
  | "jepsen.history.core.SoftVector", "invoke", 0 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 1 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 2 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 3 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 4 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 5 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 6 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 7 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 8 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 9 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 10 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 11 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 12 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 13 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 14 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 15 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 16 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 17 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 18 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 19 => some 286
  | "jepsen.history.core.SoftVector", "invoke", 20 => some 286
  | "jepsen.history.core.SoftVector", "length", 0 => some 296
  | "jepsen.history.core.SoftVector", "nth", 1 => some 299
  | "jepsen.history.core.SoftVector", "nth", 2 => some 299
  | "jepsen.history.core.SoftVector", "peek", 0 => some 292
  | "jepsen.history.core.SoftVector", "pop", 0 => some 293
  | "jepsen.history.core.SoftVector", "reduce", 1 => some 297
  | "jepsen.history.core.SoftVector", "reduce", 2 => some 298
  | "jepsen.history.core.SoftVector", "rseq", 0 => some 301
  | "jepsen.history.core.SoftVector", "run", 0 => some 308
  | "jepsen.history.core.SoftVector", "seq", 0 => some 302
  | "jepsen.history.core.SoftVector", "toString", 0 => some 307
  | "jepsen.history.core.SoftVector", "valAt", 1 => some 288
  | "jepsen.history.core.SoftVector", "valAt", 2 => some 288
  | "tesser.utils.UnsafePair", "a", 0 => some 311
  | "tesser.utils.UnsafePair", "b", 0 => some 312
  | "tesser.utils.UnsafePair", "set_a_BANG_", 1 => some 313
  | "tesser.utils.UnsafePair", "set_b_BANG_", 1 => some 314
  | "tesser.utils.UnsafePair", "set_both_BANG_", 2 => some 315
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

def defNames : List (String × Nat) := [("clojure.core.protocols/coll-reduce", 325), ("clojure.core.protocols/kv-reduce", 326), ("clojure.core/bytes?", 195), ("clojure.core/cat", 161), ("clojure.core/chunk", 196), ("clojure.core/chunk-append", 197), ("clojure.core/chunk-buffer", 198), ("clojure.core/chunk-cons", 199), ("clojure.core/chunk-first", 128), ("clojure.core/chunk-next", 237), ("clojure.core/chunk-rest", 129), ("clojure.core/chunked-seq?", 130), ("clojure.core/coll?", 131), ("clojure.core/comp", 163), ("clojure.core/completing", 132), ("clojure.core/concat", 165), ("clojure.core/counted?", 134), ("clojure.core/doall", 200), ("clojure.core/dorun", 238), ("clojure.core/ensure-reduced", 239), ("clojure.core/hash-map", 171), ("clojure.core/identity", 135), ("clojure.core/inc'", 172), ("clojure.core/inst-ms*", 327), ("clojure.core/instance?", 240), ("clojure.core/int?", 173), ("clojure.core/into", 136), ("clojure.core/iterate", 174), ("clojure.core/list*", 201), ("clojure.core/map", 175), ("clojure.core/map?", 184), ("clojure.core/mapcat", 138), ("clojure.core/not", 241), ("clojure.core/nthrest", 202), ("clojure.core/partial", 204), ("clojure.core/partition-all", 185), ("clojure.core/pop", 139), ("clojure.core/pop-thread-bindings", 189), ("clojure.core/pr", 190), ("clojure.core/pr-on", 209), ("clojure.core/pr-str", 140), ("clojure.core/preserving-reduced", 210), ("clojure.core/push-thread-bindings", 191), ("clojure.core/range", 141), ("clojure.core/reduce0", 212), ("clojure.core/reduced", 142), ("clojure.core/rseq", 143), ("clojure.core/sequential?", 144), ("clojure.core/spread", 242), ("clojure.core/subvec", 192), ("clojure.core/take", 213), ("clojure.core/transduce", 145), ("clojure.core/unreduced", 146), ("clojure.core/vec", 147), ("clojure.core/vector?", 148), ("clojure.core/volatile!", 243), ("hcore/chunk-id", 126), ("hcore/chunked-reduce", 117), ("hcore/chunks-vec", 118), ("hcore/scv", 149), ("hcore/scv-count", 121), ("hcore/scv-eq", 125), ("hcore/scv-into", 124), ("hcore/scv-nth", 119), ("hcore/scv-reduce", 122), ("hcore/scv-seq", 123), ("hcore/sv", 151), ("hcore/sv-chunks", 109), ("hcore/sv-conj", 115), ("hcore/sv-count", 100), ("hcore/sv-eq", 107), ("hcore/sv-eq-left", 116), ("hcore/sv-get", 104), ("hcore/sv-into", 114), ("hcore/sv-invoke", 105), ("hcore/sv-loads-once", 110), ("hcore/sv-nth", 101), ("hcore/sv-nth-default", 102), ("hcore/sv-peek", 108), ("hcore/sv-reduce", 112), ("hcore/sv-reduce-init", 113), ("hcore/sv-seq", 103), ("hcore/sv-vector?", 106), ("jepsen.history.core/chunked", 153), ("jepsen.history.core/chunked-vector-chunk-id", 154), ("jepsen.history.core/chunks", 328), ("jepsen.history.core/default-chunk-size", 156), ("jepsen.history.core/soft-chunked-vector", 193), ("jepsen.history.core/soft-vector", 157), ("tesser.utils/chunk-array", 194), ("tesser.utils/chunk-vec", 158), ("tesser.utils/doubles?", 217), ("tesser.utils/floats?", 218), ("tesser.utils/ints?", 219), ("tesser.utils/longs?", 220), ("tesser.utils/objects?", 221), ("tesser.utils/reducible-chunk", 160), ("tesser.utils/reducible-slice-bytes", 222), ("tesser.utils/reducible-slice-doubles", 224), ("tesser.utils/reducible-slice-floats", 226), ("tesser.utils/reducible-slice-ints", 228), ("tesser.utils/reducible-slice-longs", 230), ("tesser.utils/reducible-slice-objects", 232), ("tesser.utils/reducible-slice-shorts", 234), ("tesser.utils/shorts?", 236)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenHCoreFixed
