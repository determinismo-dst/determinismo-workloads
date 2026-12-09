import Clj
import JGenBifurcan

set_option linter.unusedVariables false

namespace GenBclj

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | "bifurcan_clj.core.Functional" => some ["clojure.lang.IType", "java.util.function.ToLongFunction", "java.util.function.BiFunction", "java.util.function.Function", "java.util.function.BinaryOperator", "java.util.function.Predicate", "java.util.function.UnaryOperator", "java.util.function.ToDoubleFunction", "java.util.function.Supplier", "java.util.function.Consumer", "java.util.function.BiPredicate", "java.lang.Object"]
  | "bifurcan_clj.core.Functional1" => some ["clojure.lang.IType", "java.util.function.Function", "java.util.function.UnaryOperator", "java.lang.Object"]
  | "bifurcan_clj.core.Functional2" => some ["clojure.lang.IType", "java.util.function.Function", "java.util.function.UnaryOperator", "java.lang.Object"]
  | "bifurcan_clj.core.FunctionalN" => some ["clojure.lang.IType", "java.util.function.Function", "java.util.function.UnaryOperator", "java.lang.Object"]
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

/-- A value's classes, most specific first, for protocol dispatch: a deftype's instance's
(`chainT`), a translated Java object's supertypes (its class, then its superclasses and
interfaces, breadth first), else the runtime's. -/
def chainJ (x : Value) : List String :=
  if (match x with | .jobj _ [("@", _), ("type", _)] => true | _ => false) then chainT x
  else if Clj.isJavaObject x then
    (JGenBifurcan.allSupers (Java.classOf x)).filter (· != "java.lang.Object") ++ ["java.lang.Object"]
  else Clj.classChain x

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    let a1 ← (pure x2)
    Clj.jvirt call t "io.lacuna.bifurcan.IMap" "get(java.lang.Object,java.lang.Object)" [a0, a1]

def fn_116_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let t ← (do
      let t ← (pure x3)
      let a0 ← (pure x4)
      Clj.jvirt call t "io.lacuna.bifurcan.IMap" "get(java.lang.Object)" [a0])
    let a0 ← (pure Value.nil)
    Clj.jvirt call t "java.util.Optional" "orElse(java.lang.Object)" [a0]

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_116_m0 call env args
  | 2 => fn_116_m1 call env args
  | _ => .error (.arity "bifurcan-clj.map/get" args.length)

def fn_155_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := if args.length > 3 then Value.lst (args.drop 3) else Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    let a2 ← (pure x2)
    let a3 ← (pure x3)
    Clj.newTypeObj "bifurcan_clj.core.FunctionalN" [("f", a0), ("a", a1), ("b", a2), ("more", a3)]

def fn_155_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := args.getD 2 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (pure x5)
    let a2 ← (pure x6)
    Clj.newTypeObj "bifurcan_clj.core.Functional2" [("f", a0), ("a", a1), ("b", a2)]

def fn_155_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  let x8 := args.getD 1 Value.nil
  do
    let a0 ← (pure x7)
    let a1 ← (pure x8)
    Clj.newTypeObj "bifurcan_clj.core.Functional1" [("f", a0), ("a", a1)]

def fn_155_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  do
    let a0 ← (pure x9)
    Clj.newTypeObj "bifurcan_clj.core.Functional" [("f", a0)]

def fn_155 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_155_m1 call env args
  | 2 => fn_155_m2 call env args
  | 1 => fn_155_m3 call env args
  | _ => if args.length ≥ 3 then fn_155_m0 call env args
    else .error (.arity "bifurcan-clj.core/functional" args.length)

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    let a1 ← (pure x2)
    let a2 ← (do
      let a0 ← (pure x3)
      fn_155 call [] [a0])
    Clj.jvirt call t "io.lacuna.bifurcan.IMap" "put(java.lang.Object,java.lang.Object,java.util.function.BinaryOperator)" [a0, a1, a2]

def fn_117_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := args.getD 2 Value.nil
  do
    let t ← (pure x4)
    let a0 ← (pure x5)
    let a1 ← (pure x6)
    Clj.jvirt call t "io.lacuna.bifurcan.IMap" "put(java.lang.Object,java.lang.Object)" [a0, a1]

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_117_m0 call env args
  | 3 => fn_117_m1 call env args
  | _ => .error (.arity "bifurcan-clj.map/put" args.length)

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (call (Value.closure 113 []) [])
        let a1 ← (pure (Value.kw "a"))
        let a2 ← (pure (Value.long 1))
        fn_117 call [] [a0, a1, a2])
      let a1 ← (pure (Value.kw "b"))
      let a2 ← (pure (Value.long 2))
      fn_117 call [] [a0, a1, a2])
    let a1 ← (pure (Value.kw "a"))
    fn_116 call [] [a0, a1]

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_100_m0 call env args
  | _ => .error (.arity "bclj/map-put-get" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let t ← (pure (Value.closure 109 []))
    let a0 ← (do
      let a0 ← (do
        let k0 ← (pure (Value.kw "a"))
        let v0 ← (pure (Value.long 1))
        let k1 ← (pure (Value.kw "b"))
        let v1 ← (pure (Value.long 2))
        let k2 ← (pure (Value.kw "c"))
        let v2 ← (pure (Value.long 3))
        pure (Value.mapv [(k0, v0), (k1, v1), (k2, v2)]))
      call (Value.closure 361 []) [a0])
    Clj.jvirt call t "clojure.lang.IFn$OL" "invokePrim(java.lang.Object)" [a0]

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_101_m0 call env args
  | _ => .error (.arity "bclj/map-from-size" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "io.lacuna.bifurcan.IMap" "remove(java.lang.Object)" [a0]

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_118_m0 call env args
  | _ => .error (.arity "bifurcan-clj.map/remove" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        let a0 ← (do
          let k0 ← (pure (Value.kw "a"))
          let v0 ← (pure (Value.long 1))
          let k1 ← (pure (Value.kw "b"))
          let v1 ← (pure (Value.long 2))
          pure (Value.mapv [(k0, v0), (k1, v1)]))
        call (Value.closure 361 []) [a0])
      let a1 ← (pure (Value.kw "a"))
      fn_118 call [] [a0, a1])
    do
      let a0 ← (do
        let t ← (pure (Value.closure 109 []))
        let a0 ← (pure x0)
        Clj.jvirt call t "clojure.lang.IFn$OL" "invokePrim(java.lang.Object)" [a0])
      let a1 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure (Value.kw "a"))
        let a2 ← (pure (Value.kw "none"))
        fn_116 call [] [a0, a1, a2])
      let a2 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure (Value.kw "b"))
        fn_116 call [] [a0, a1])
      pure (Value.vec [a0, a1, a2])

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.arity "bclj/map-remove" args.length)

def fn_154_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let x9 := args.getD 3 Value.nil
  do
    let a0 ← (pure x6)
    let a1 ← (pure x7)
    let a2 ← (pure x8)
    let a3 ← (pure x9)
    Clj.newTypeObj "bifurcan_clj.core.FunctionalN" [("f", a0), ("a", a1), ("b", a2), ("more", a3)]

def fn_154 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_154_m0 call env args
  | _ => .error (.arity "bifurcan-clj.core/->FunctionalN" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := args.getD 4 Value.nil
  let x5 := if args.length > 5 then Value.lst (args.drop 5) else Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    let a1 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure x3)
      let a2 ← (pure x4)
      let a3 ← (pure x5)
      fn_154 call [] [a0, a1, a2, a3])
    Clj.jvirt call t "io.lacuna.bifurcan.IMap" "update(java.lang.Object,java.util.function.UnaryOperator)" [a0, a1]

def fn_119_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let x9 := args.getD 3 Value.nil
  let x10 := args.getD 4 Value.nil
  do
    let t ← (pure x6)
    let a0 ← (pure x7)
    let a1 ← (do
      let a0 ← (pure x8)
      let a1 ← (pure x9)
      let a2 ← (pure x10)
      fn_155 call [] [a0, a1, a2])
    Clj.jvirt call t "io.lacuna.bifurcan.IMap" "update(java.lang.Object,java.util.function.UnaryOperator)" [a0, a1]

def fn_119_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  let x12 := args.getD 1 Value.nil
  let x13 := args.getD 2 Value.nil
  let x14 := args.getD 3 Value.nil
  do
    let t ← (pure x11)
    let a0 ← (pure x12)
    let a1 ← (do
      let a0 ← (pure x13)
      let a1 ← (pure x14)
      fn_155 call [] [a0, a1])
    Clj.jvirt call t "io.lacuna.bifurcan.IMap" "update(java.lang.Object,java.util.function.UnaryOperator)" [a0, a1]

def fn_119_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x15 := args.getD 0 Value.nil
  let x16 := args.getD 1 Value.nil
  let x17 := args.getD 2 Value.nil
  do
    let t ← (pure x15)
    let a0 ← (pure x16)
    let a1 ← (do
      let a0 ← (pure x17)
      fn_155 call [] [a0])
    Clj.jvirt call t "io.lacuna.bifurcan.IMap" "update(java.lang.Object,java.util.function.UnaryOperator)" [a0, a1]

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 5 => fn_119_m1 call env args
  | 4 => fn_119_m2 call env args
  | 3 => fn_119_m3 call env args
  | _ => if args.length ≥ 5 then fn_119_m0 call env args
    else .error (.arity "bifurcan-clj.map/update" args.length)

def fn_134_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := args.getD 2 Value.nil
  let x7 := if args.length > 3 then Value.lst (args.drop 3) else Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  let c3 := env.getD 3 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← ((do
      let t ← (do
      let a0 ← (pure x4)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c1
      else
        pure x4
    ))
    let a2 ← ((do
      let t ← (do
      let a0 ← (pure x5)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c2
      else
        pure x5
    ))
    let a3 ← ((do
      let t ← (do
      let a0 ← (pure x6)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c3
      else
        pure x6
    ))
    let a4 ← (pure x7)
    let a4r ← Clj.realizeColl call a4
    Clj.applyV call a0 [a1, a2, a3] a4r

def fn_134_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  let x10 := args.getD 2 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  let c3 := env.getD 3 Value.nil
  do
    let f ← (pure c0)
    let a0 ← ((do
      let t ← (do
      let a0 ← (pure x8)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c1
      else
        pure x8
    ))
    let a1 ← ((do
      let t ← (do
      let a0 ← (pure x9)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c2
      else
        pure x9
    ))
    let a2 ← ((do
      let t ← (do
      let a0 ← (pure x10)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c3
      else
        pure x10
    ))
    call f [a0, a1, a2]

def fn_134_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  let x12 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  let c3 := env.getD 3 Value.nil
  do
    let f ← (pure c0)
    let a0 ← ((do
      let t ← (do
      let a0 ← (pure x11)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c1
      else
        pure x11
    ))
    let a1 ← ((do
      let t ← (do
      let a0 ← (pure x12)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c2
      else
        pure x12
    ))
    call f [a0, a1]

def fn_134 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_134_m1 call env args
  | 2 => fn_134_m2 call env args
  | _ => if args.length ≥ 3 then fn_134_m0 call env args
    else .error (.arity "clojure.core$fnil$fn" args.length)

def fn_135_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  let x17 := args.getD 1 Value.nil
  let x18 := args.getD 2 Value.nil
  let x19 := if args.length > 3 then Value.lst (args.drop 3) else Value.nil
  let c13 := env.getD 0 Value.nil
  let c14 := env.getD 1 Value.nil
  let c15 := env.getD 2 Value.nil
  do
    let a0 ← (pure c13)
    let a1 ← ((do
      let t ← (do
      let a0 ← (pure x16)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c14
      else
        pure x16
    ))
    let a2 ← ((do
      let t ← (do
      let a0 ← (pure x17)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c15
      else
        pure x17
    ))
    let a3 ← (pure x18)
    let a4 ← (pure x19)
    let a4r ← Clj.realizeColl call a4
    Clj.applyV call a0 [a1, a2, a3] a4r

def fn_135_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x20 := args.getD 0 Value.nil
  let x21 := args.getD 1 Value.nil
  let x22 := args.getD 2 Value.nil
  let c13 := env.getD 0 Value.nil
  let c14 := env.getD 1 Value.nil
  let c15 := env.getD 2 Value.nil
  do
    let f ← (pure c13)
    let a0 ← ((do
      let t ← (do
      let a0 ← (pure x20)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c14
      else
        pure x20
    ))
    let a1 ← ((do
      let t ← (do
      let a0 ← (pure x21)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c15
      else
        pure x21
    ))
    let a2 ← (pure x22)
    call f [a0, a1, a2]

def fn_135_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x23 := args.getD 0 Value.nil
  let x24 := args.getD 1 Value.nil
  let c13 := env.getD 0 Value.nil
  let c14 := env.getD 1 Value.nil
  let c15 := env.getD 2 Value.nil
  do
    let f ← (pure c13)
    let a0 ← ((do
      let t ← (do
      let a0 ← (pure x23)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c14
      else
        pure x23
    ))
    let a1 ← ((do
      let t ← (do
      let a0 ← (pure x24)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c15
      else
        pure x24
    ))
    call f [a0, a1]

def fn_135 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_135_m1 call env args
  | 2 => fn_135_m2 call env args
  | _ => if args.length ≥ 3 then fn_135_m0 call env args
    else .error (.arity "clojure.core$fnil$fn" args.length)

def fn_136_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x27 := args.getD 0 Value.nil
  let x28 := args.getD 1 Value.nil
  let x29 := args.getD 2 Value.nil
  let x30 := if args.length > 3 then Value.lst (args.drop 3) else Value.nil
  let c25 := env.getD 0 Value.nil
  let c26 := env.getD 1 Value.nil
  do
    let a0 ← (pure c25)
    let a1 ← ((do
      let t ← (do
      let a0 ← (pure x27)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c26
      else
        pure x27
    ))
    let a2 ← (pure x28)
    let a3 ← (pure x29)
    let a4 ← (pure x30)
    let a4r ← Clj.realizeColl call a4
    Clj.applyV call a0 [a1, a2, a3] a4r

def fn_136_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x31 := args.getD 0 Value.nil
  let x32 := args.getD 1 Value.nil
  let x33 := args.getD 2 Value.nil
  let c25 := env.getD 0 Value.nil
  let c26 := env.getD 1 Value.nil
  do
    let f ← (pure c25)
    let a0 ← ((do
      let t ← (do
      let a0 ← (pure x31)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c26
      else
        pure x31
    ))
    let a1 ← (pure x32)
    let a2 ← (pure x33)
    call f [a0, a1, a2]

def fn_136_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x34 := args.getD 0 Value.nil
  let x35 := args.getD 1 Value.nil
  let c25 := env.getD 0 Value.nil
  let c26 := env.getD 1 Value.nil
  do
    let f ← (pure c25)
    let a0 ← ((do
      let t ← (do
      let a0 ← (pure x34)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c26
      else
        pure x34
    ))
    let a1 ← (pure x35)
    call f [a0, a1]

def fn_136_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x36 := args.getD 0 Value.nil
  let c25 := env.getD 0 Value.nil
  let c26 := env.getD 1 Value.nil
  do
    let f ← (pure c25)
    let a0 ← ((do
      let t ← (do
      let a0 ← (pure x36)
      let a1 ← (pure Value.nil)
      (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      if truthy t then
        pure c26
      else
        pure x36
    ))
    call f [a0]

def fn_136 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_136_m1 call env args
  | 2 => fn_136_m2 call env args
  | 1 => fn_136_m3 call env args
  | _ => if args.length ≥ 3 then fn_136_m0 call env args
    else .error (.arity "clojure.core$fnil$fn" args.length)

def fn_133_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  pure (Value.closure 134 [x0, x1, x2, x3])

def fn_133_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let x15 := args.getD 2 Value.nil
  pure (Value.closure 135 [x13, x14, x15])

def fn_133_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x25 := args.getD 0 Value.nil
  let x26 := args.getD 1 Value.nil
  pure (Value.closure 136 [x25, x26])

def fn_133 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_133_m0 call env args
  | 3 => fn_133_m1 call env args
  | 2 => fn_133_m2 call env args
  | _ => .error (.arity "clojure.core/fnil" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (do
            let k0 ← (pure (Value.kw "a"))
            let v0 ← (pure (Value.long 1))
            pure (Value.mapv [(k0, v0)]))
          call (Value.closure 361 []) [a0])
        let a1 ← (pure (Value.kw "a"))
        let a2 ← (pure (Value.closure 3 []))
        fn_119 call [] [a0, a1, a2])
      let a1 ← (pure (Value.kw "b"))
      let a2 ← (do
        let a0 ← (pure (Value.closure 3 []))
        let a1 ← (pure (Value.long 10))
        fn_133 call [] [a0, a1])
      fn_119 call [] [a0, a1, a2])
    call (Value.closure 365 []) [a0]

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_103_m0 call env args
  | _ => .error (.arity "bclj/map-update" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let k0 ← (pure (Value.kw "x"))
        let v0 ← (do
          let a0 ← (pure (Value.long 1))
          let a1 ← (pure (Value.long 2))
          pure (Value.vec [a0, a1]))
        let k1 ← (pure (Value.kw "y"))
        let v1 ← (pure (Value.str "z"))
        pure (Value.mapv [(k0, v0), (k1, v1)]))
      call (Value.closure 361 []) [a0])
    call (Value.closure 365 []) [a0]

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_104_m0 call env args
  | _ => .error (.arity "bclj/map-datafy" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "io.lacuna.bifurcan.IList" "addFirst(java.lang.Object)" [a0]

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_110_m0 call env args
  | _ => .error (.arity "bifurcan-clj.list/add-first" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "io.lacuna.bifurcan.IList" "addLast(java.lang.Object)" [a0]

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_111_m0 call env args
  | _ => .error (.arity "bifurcan-clj.list/add-last" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        let a2 ← (pure (Value.long 3))
        pure (Value.vec [a0, a1, a2]))
      call (Value.closure 359 []) [a0])
    do
      let a0 ← (do
        let t ← (pure (Value.closure 109 []))
        let a0 ← (pure x0)
        Clj.jvirt call t "clojure.lang.IFn$OL" "invokePrim(java.lang.Object)" [a0])
      let a1 ← (do
        let t ← (pure (Value.closure 108 []))
        let a0 ← (pure x0)
        let a1 ← (pure (Value.long 1))
        Clj.jvirt call t "clojure.lang.IFn$OLO" "invokePrim(java.lang.Object,long)" [a0, a1])
      let a2 ← (do
        let a0 ← (do
          let a0 ← (pure x0)
          let a1 ← (pure (Value.long 4))
          fn_111 call [] [a0, a1])
        call (Value.closure 365 []) [a0])
      let a3 ← (do
        let a0 ← (do
          let a0 ← (pure x0)
          let a1 ← (pure (Value.long 0))
          fn_110 call [] [a0, a1])
        call (Value.closure 365 []) [a0])
      pure (Value.vec [a0, a1, a2, a3])

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.arity "bclj/list-ops" args.length)

def fn_162_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let x ← (pure x0)
      let b ← Clj.instanceOfM call "java.lang.Long" x
      pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Long"))))
    (do
      let t ← (pure x1)
      if truthy t then
        pure x1
      else
        do
          let x2 ← (do
            let x ← (pure x0)
            let b ← Clj.instanceOfM call "java.lang.Integer" x
            pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Integer"))))
          (do
            let t ← (pure x2)
            if truthy t then
              pure x2
            else
              do
                let x3 ← (do
                  let x ← (pure x0)
                  let b ← Clj.instanceOfM call "java.lang.Short" x
                  pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Short"))))
                (do
                  let t ← (pure x3)
                  if truthy t then
                    pure x3
                  else
                    do
                      let x ← (pure x0)
                      let b ← Clj.instanceOfM call "java.lang.Byte" x
                      pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Byte")))
                )
          )
    )

def fn_162 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_162_m0 call env args
  | _ => .error (.arity "clojure.core/int?" args.length)

def fn_163_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    Clj.iterateSeq a0 a1

def fn_163 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_163_m0 call env args
  | _ => .error (.arity "clojure.core/iterate" args.length)

def fn_147_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x3 ← (do
      let a0 ← (pure x0)
      fn_162 call [] [a0])
    (do
      let t ← (pure x3)
      if truthy t then
        do
          let x4 ← (do
            let a0 ← (pure x1)
            fn_162 call [] [a0])
          (do
            let t ← (pure x4)
            if truthy t then
              do
                let a0 ← (pure x2)
                fn_162 call [] [a0]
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

def fn_147_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x7 ← (do
      let a0 ← (pure x5)
      fn_162 call [] [a0])
    (do
      let t ← (pure x7)
      if truthy t then
        do
          let a0 ← (pure x6)
          fn_162 call [] [a0]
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

def fn_147_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x8)
    fn_162 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
    else
      do
        let a0 ← (pure x8)
        liftRun (Clj.rangeV [a0])
  )

def fn_147_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 160 []))
    let a1 ← (pure (Value.long 0))
    fn_163 call [] [a0, a1]

def fn_147 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_147_m0 call env args
  | 2 => fn_147_m1 call env args
  | 1 => fn_147_m2 call env args
  | 0 => fn_147_m3 call env args
  | _ => .error (.arity "clojure.core/range" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure (Value.long 10))
          fn_147 call [] [a0])
        call (Value.closure 359 []) [a0])
      Clj.seqM call a0)
    Clj.reduce2M call a0 a1

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_106_m0 call env args
  | _ => .error (.arity "bclj/list-seq" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0]

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_121_m0 call env args
  | _ => .error (.arity "bifurcan-clj.set/contains?" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "intersection(io.lacuna.bifurcan.ISet)" [a0]

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_123_m0 call env args
  | _ => .error (.arity "bifurcan-clj.set/intersection" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "union(io.lacuna.bifurcan.ISet)" [a0]

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_124_m0 call env args
  | _ => .error (.arity "bifurcan-clj.set/union" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        let a2 ← (pure (Value.long 3))
        pure (Value.vec [a0, a1, a2]))
      call (Value.closure 363 []) [a0])
    let x1 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 2))
        let a1 ← (pure (Value.long 3))
        let a2 ← (pure (Value.long 4))
        pure (Value.vec [a0, a1, a2]))
      call (Value.closure 363 []) [a0])
    do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (do
            let a0 ← (pure x0)
            let a1 ← (pure x1)
            fn_124 call [] [a0, a1])
          call (Value.closure 365 []) [a0])
        let a0r ← Clj.realizeColl call a0
        Clj.sort1M call a0r)
      let a1 ← (do
        let a0 ← (do
          let a0 ← (do
            let a0 ← (pure x0)
            let a1 ← (pure x1)
            fn_123 call [] [a0, a1])
          call (Value.closure 365 []) [a0])
        let a0r ← Clj.realizeColl call a0
        Clj.sort1M call a0r)
      let a2 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure (Value.long 1))
        fn_121 call [] [a0, a1])
      pure (Value.vec [a0, a1, a2])

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.arity "bclj/set-ops" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    let a1 ← (pure x2)
    Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "nth(long,java.lang.Object)" [a0, a1]

def fn_108_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let t ← (pure x3)
    let a0 ← (pure x4)
    Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "nth(long)" [a0]

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_108_m0 call env args
  | 2 => fn_108_m1 call env args
  | _ => .error (.arity "bifurcan-clj.core/nth" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" []

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_109_m0 call env args
  | _ => .error (.arity "bifurcan-clj.core/size" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let s ← JGenBifurcan.statics call "io.lacuna.bifurcan.List"
    Clj.getF s "EMPTY@io.lacuna.bifurcan.List"

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_112_m0 call env args
  | _ => .error (.arity "bifurcan-clj.list/empty" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let s ← JGenBifurcan.statics call "io.lacuna.bifurcan.Map"
    Clj.getF s "EMPTY@io.lacuna.bifurcan.Map"

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_113_m0 call env args
  | _ => .error (.arity "bifurcan-clj.map/empty" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  do
    let x4 ← (do
      let a0 ← (pure x3)
      call (Value.closure 360 []) [a0])
    do
      let t ← (pure x2)
      let a0 ← (do
        let t ← (pure x4)
        Clj.jvirt call t "io.lacuna.bifurcan.IEntry" "key()" [])
      let a1 ← (do
        let t ← (pure x4)
        Clj.jvirt call t "io.lacuna.bifurcan.IEntry" "value()" [])
      Clj.jvirt call t "io.lacuna.bifurcan.IMap" "put(java.lang.Object,java.lang.Object)" [a0, a1]

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_115_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$from_reduce$fn" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (do
      let a0 ← (pure (Value.closure 115 []))
      let a1 ← (do
        let t ← (pure x0)
        Clj.jvirt call t "io.lacuna.bifurcan.IMap" "linear()" [])
      let a2 ← (pure x1)
      Clj.reduceM call a0 a1 a2)
    Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "forked()" []

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_114_m0 call env args
  | _ => .error (.arity "bifurcan-clj.map/from-reduce" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "add(java.lang.Object)" [a0]

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_120_m0 call env args
  | _ => .error (.arity "bifurcan-clj.set/add" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let s ← JGenBifurcan.statics call "io.lacuna.bifurcan.Set"
    Clj.getF s "EMPTY@io.lacuna.bifurcan.Set"

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_122_m0 call env args
  | _ => .error (.arity "bifurcan-clj.set/empty" args.length)

def fn_157_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let x3 ← (do
      let a0 ← (pure x0)
      Clj.seqM call a0)
    let x4 ← (pure x2)
    let rec loop_157_0 (fuel : Nat) (x3 : Value) (x4 : Value) : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          (do
            let t ← (pure x3)
            if truthy t then
              do
                let x5 ← (do
                  let f ← (pure x1)
                  let a0 ← (pure x4)
                  let a1 ← (do
                    let a0 ← (pure x3)
                    Clj.firstM call a0)
                  call f [a0, a1])
                (do
                  let t ← (do
                  let a0 ← (pure x5)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.isReducedV a0r))
                  if truthy t then
                    do
                      let a0 ← (pure x5)
                      Clj.derefM call a0
                  else
                    do
                      let a0 ← (do
                        let a0 ← (pure x3)
                        Clj.nextM call a0)
                      let a1 ← (pure x5)
                      loop_157_0 nfuel a0 a1
                )
            else
              pure x4
          )
    loop_157_0 1000000 x3 x4

def fn_157 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_157_m0 call env args
  | _ => .error (.arity "clojure.core.protocols/naive-seq-reduce" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.IReduceInit" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IReduceInit"))))
    if truthy t then
      do
        let t ← (pure x0)
        let a0 ← (pure x1)
        let a1 ← (pure x2)
        Clj.jvirt call t "clojure.lang.IReduceInit" "reduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]
    else
      do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        let a2 ← (pure x2)
        fn_157 call [] [a0, a1, a2]
  )

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_125_m0 call env args
  | _ => .error (.arity "clojure.core.protocols/interface-or-naive-reduce" args.length)

def fn_156_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let x3 ← (pure x2)
    let rec loop_156_1 (fuel : Nat) (x3 : Value) : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          (do
            let t ← (do
            let t ← (pure x0)
            (Clj.iterHasNextV call) t)
            if truthy t then
              do
                let x4 ← (do
                  let f ← (pure x1)
                  let a0 ← (pure x3)
                  let a1 ← (do
                    let t ← (pure x0)
                    (Clj.iterNextV call) t)
                  call f [a0, a1])
                (do
                  let t ← (do
                  let a0 ← (pure x4)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.isReducedV a0r))
                  if truthy t then
                    do
                      let a0 ← (pure x4)
                      Clj.derefM call a0
                  else
                    do
                      let a0 ← (pure x4)
                      loop_156_1 nfuel a0
                )
            else
              pure x3
          )
    loop_156_1 1000000 x3

def fn_156_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  (do
    let t ← (do
    let t ← (pure x5)
    (Clj.iterHasNextV call) t)
    if truthy t then
      do
        let a0 ← (pure x5)
        let a1 ← (pure x6)
        let a2 ← (do
          let t ← (pure x5)
          (Clj.iterNextV call) t)
        call (Value.closure 156 []) [a0, a1, a2]
    else
      do
        let f ← (pure x6)
        call f []
  )

def fn_156 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_156_m0 call env args
  | 2 => fn_156_m1 call env args
  | _ => .error (.arity "clojure.core.protocols/iterator-reduce!" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (do
      let t ← (pure x0)
      (Clj.iterV call) t)
    let a1 ← (pure x1)
    let a2 ← (pure x2)
    fn_156 call [] [a0, a1, a2]

def fn_126_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let t ← (pure x3)
      (Clj.iterV call) t)
    let a1 ← (pure x4)
    fn_156 call [] [a0, a1]

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_126_m0 call env args
  | 2 => fn_126_m1 call env args
  | _ => .error (.arity "clojure.core.protocols/iter-reduce" args.length)

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let x3 ← (do
      let a0 ← (pure x0)
      Clj.seqM call a0)
    do
      let a0 ← (pure x3)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      call (Value.closure 366 []) [a0, a1, a2]

def fn_127_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure x4)
      Clj.seqM call a0)
    (do
      let t ← (pure x6)
      if truthy t then
        do
          let x7 ← (pure x6)
          do
            let a0 ← (do
              let a0 ← (pure x7)
              Clj.nextM call a0)
            let a1 ← (pure x5)
            let a2 ← (do
              let a0 ← (pure x7)
              Clj.firstM call a0)
            call (Value.closure 366 []) [a0, a1, a2]
      else
        do
          let f ← (pure x5)
          call f []
    )

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_127_m0 call env args
  | 2 => fn_127_m1 call env args
  | _ => .error (.arity "clojure.core.protocols/seq-reduce" args.length)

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
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedNext()" []

def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_129_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-next" args.length)

def fn_130_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.IChunkedSeq" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IChunkedSeq")))

def fn_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_130_m0 call env args
  | _ => .error (.arity "clojure.core/chunked-seq?" args.length)

def fn_132_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    let a0 ← (pure x2)
    let a1 ← (pure x3)
    call f [a0, a1]

def fn_132_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c1)
    let a0 ← (pure x4)
    call f [a0]

def fn_132_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    call f []

def fn_132 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_132_m0 call env args
  | 1 => fn_132_m1 call env args
  | 0 => fn_132_m2 call env args
  | _ => .error (.arity "clojure.core$completing$fn" args.length)

def fn_131_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  pure (Value.closure 132 [x0, x1])

def fn_131_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let a0 ← (pure x5)
    let a1 ← (pure (Value.closure 159 []))
    call (Value.closure 131 []) [a0, a1]

def fn_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_131_m0 call env args
  | 1 => fn_131_m1 call env args
  | _ => .error (.arity "clojure.core/completing" args.length)

def fn_138_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let x4 ← (do
      let f ← (pure c0)
      let a0 ← (pure x3)
      call f [a0])
    do
      let a0 ← (pure x2)
      let a1 ← (pure x4)
      let a2 ← (do
        let a0 ← (do
          let a0 ← (pure x2)
          let a1 ← (pure x4)
          let a2 ← (pure (Value.vec []))
          Clj.getOrM call a0 a1 a2)
        let a1 ← (pure x3)
        Clj.conjM call a0 a1)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      liftRun (Clj.assocV a0r a1r a2r)

def fn_138 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_138_m0 call env args
  | _ => .error (.arity "clojure.core$group_by$fn" args.length)

def fn_137_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 138 [x0]))
      let a1 ← (do
        let a0 ← (pure (Value.mapv []))
        let a0r ← Clj.realize call a0
        liftRun (Clj.transientV a0r))
      let a2 ← (pure x1)
      Clj.reduceM call a0 a1 a2)
    let a0r ← Clj.realize call a0
    liftRun (Clj.persistentV a0r)

def fn_137 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_137_m0 call env args
  | _ => .error (.arity "clojure.core/group-by" args.length)

def fn_140_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (pure x5)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.conjV a0r a1r)

def fn_140_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let a0 ← (pure x6)
    let a0r ← Clj.realize call a0
    liftRun (Clj.persistentV a0r)

def fn_140 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_140_m0 call env args
  | 1 => fn_140_m1 call env args
  | _ => .error (.arity "clojure.core$into$rf" args.length)

def fn_151_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
      let b ← Clj.instanceOfM call "clojure.lang.IReduceInit" x
      pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IReduceInit"))))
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
          call (Value.closure 364 []) [a0, a1, a2]
    ))
    do
      let f ← (pure x4)
      let a0 ← (pure x5)
      call f [a0]

def fn_151_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
    call (Value.closure 151 []) [a0, a1, a2, a3]

def fn_151 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_151_m0 call env args
  | 3 => fn_151_m1 call env args
  | _ => .error (.arity "clojure.core/transduce" args.length)

def fn_139_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.IEditableCollection" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IEditableCollection"))))
    if truthy t then
      do
        let x3 ← (pure (Value.closure 140 []))
        do
          let a0 ← (pure x1)
          let a1 ← (pure x3)
          let a2 ← (do
            let a0 ← (pure x0)
            let a0r ← Clj.realize call a0
            liftRun (Clj.transientV a0r))
          let a3 ← (pure x2)
          fn_151 call [] [a0, a1, a2, a3]
    else
      do
        let a0 ← (pure x1)
        let a1 ← (pure (Value.closure 15 []))
        let a2 ← (pure x0)
        let a3 ← (pure x2)
        fn_151 call [] [a0, a1, a2, a3]
  )

def fn_139_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  let x8 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x9 ← (do
      let x ← (pure x8)
      let b ← Clj.instanceOfM call "clojure.lang.IKVReduce" x
      pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IKVReduce"))))
    (do
      let t ← (pure x9)
      if truthy t then
        do
          let x10 ← (do
            let x ← (pure x8)
            let b ← Clj.instanceOfM call "clojure.lang.IPersistentMap" x
            pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IPersistentMap"))))
          (do
            let t ← (pure x10)
            if truthy t then
              do
                let x ← (pure x7)
                let b ← Clj.instanceOfM call "clojure.lang.IPersistentMap" x
                pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IPersistentMap")))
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
        let b ← Clj.instanceOfM call "clojure.lang.IEditableCollection" x
        pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IEditableCollection"))))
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
        let b ← Clj.instanceOfM call "clojure.lang.IEditableCollection" x
        pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IEditableCollection"))))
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

def fn_139_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  pure x11

def fn_139_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.vec [])

def fn_139 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_139_m0 call env args
  | 2 => fn_139_m1 call env args
  | 1 => fn_139_m2 call env args
  | 0 => fn_139_m3 call env args
  | _ => .error (.arity "clojure.core/into" args.length)

def fn_141_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.util.Map$Entry" "getKey()" []

def fn_141 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_141_m0 call env args
  | _ => .error (.arity "clojure.core/key" args.length)

def fn_152_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.util.Map$Entry" "getValue()" []

def fn_152 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_152_m0 call env args
  | _ => .error (.arity "clojure.core/val" args.length)

def fn_158_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let x3 ← (pure (Value.mapv []))
    let x4 ← (do
      let a0 ← (pure x2)
      Clj.seqM call a0)
    let rec loop_158_2 (fuel : Nat) (x3 : Value) (x4 : Value) : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          (do
            let t ← (pure x4)
            if truthy t then
              (do
                let t ← (do
                let f ← (pure x1)
                let a0 ← (do
                  let f ← (pure x0)
                  let a0 ← (do
                    let a0 ← (pure x4)
                    Clj.firstM call a0)
                  call f [a0])
                call f [a0])
                if truthy t then
                  do
                    let a0 ← (do
                      let a0 ← (pure x3)
                      let a1 ← (do
                        let a0 ← (do
                          let a0 ← (pure x4)
                          Clj.firstM call a0)
                        fn_141 call [] [a0])
                      let a2 ← (do
                        let a0 ← (do
                          let a0 ← (pure x4)
                          Clj.firstM call a0)
                        fn_152 call [] [a0])
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      let a2r ← Clj.realize call a2
                      liftRun (Clj.assocV a0r a1r a2r))
                    let a1 ← (do
                      let a0 ← (pure x4)
                      Clj.nextM call a0)
                    loop_158_2 nfuel a0 a1
                else
                  do
                    let a0 ← (pure x3)
                    let a1 ← (do
                      let a0 ← (pure x4)
                      Clj.nextM call a0)
                    loop_158_2 nfuel a0 a1
              )
            else
              pure x3
          )
    loop_158_2 1000000 x3 x4

def fn_158 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_158_m0 call env args
  | _ => .error (.arity "clojure.core/filter-key" args.length)

def fn_183_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Namespace/find")

def fn_183 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_183_m0 call env args
  | _ => .error (.arity "clojure.core/find-ns" args.length)

def fn_176_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.Namespace" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.Namespace"))))
    if truthy t then
      pure x0
    else
      do
        let x1 ← (do
          let a0 ← (pure x0)
          fn_183 call [] [a0])
        (do
          let t ← (pure x1)
          if truthy t then
            pure x1
          else
            do
              let x ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.str "No namespace: "))
                  let a1 ← (pure x0)
                  let a2 ← (pure (Value.str " found"))
                  let a0r ← Clj.realize call a0
                  let a1r ← Clj.realize call a1
                  let a2r ← Clj.realize call a2
                  liftRun (Clj.strV [a0r, a1r, a2r]))
                pure (Clj.exceptionV "java.lang.Exception" a0))
              Clj.throwV x
        )
  )

def fn_176 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_176_m0 call env args
  | _ => .error (.arity "clojure.core/the-ns" args.length)

def fn_165_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (do
      let a0 ← (pure x0)
      fn_176 call [] [a0])
    Clj.jvirt call t "clojure.lang.Namespace" "getMappings()" []

def fn_165 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_165_m0 call env args
  | _ => .error (.arity "clojure.core/ns-map" args.length)

def fn_186_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_186 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_186_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-cons" args.length)

def fn_187_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedMore()" []

def fn_187 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_187_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-rest" args.length)

def fn_179_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
                  fn_187 call [] [a0])
                let a1 ← (pure c5)
                call f [a0, a1])
              fn_186 call [] [a0, a1]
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

def fn_179 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_179_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat$fn" args.length)

def fn_178_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := Value.closure 178 env
  do
    let a0 ← (pure (Value.closure 179 [x4, x5, x6]))
    Clj.lazySeq a0

def fn_178 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_178_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat" args.length)

def fn_180_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
                  fn_187 call [] [a0])
                let a1 ← (pure c9)
                call (Value.closure 177 []) [a0, a1])
              fn_186 call [] [a0, a1]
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
                call (Value.closure 177 []) [a0, a1])
              Clj.consM a0 a1
        )
      else
        pure c9
    )

def fn_180 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_180_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_181_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c11 := env.getD 0 Value.nil
  pure c11

def fn_181 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_181_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_182_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_182 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_182_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_177_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let x3 ← (pure (Value.closure 178 []))
    do
      let f ← (pure x3)
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        call (Value.closure 177 []) [a0, a1])
      let a1 ← (pure x2)
      call f [a0, a1]

def fn_177_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 180 [x8, x9]))
    Clj.lazySeq a0

def fn_177_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 181 [x11]))
    Clj.lazySeq a0

def fn_177_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 182 []))
    Clj.lazySeq a0

def fn_177 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_177_m1 call env args
  | 1 => fn_177_m2 call env args
  | 0 => fn_177_m3 call env args
  | _ => if args.length ≥ 2 then fn_177_m0 call env args
    else .error (.arity "clojure.core/concat" args.length)

def fn_167_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
      fn_177 call [] [a0, a1])
    let a4r ← Clj.realizeColl call a4
    Clj.applyV call a0 [a1, a2, a3] a4r

def fn_167 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_167_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_168_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_168_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_168_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_168_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_168_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_168 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_168_m1 call env args
  | 2 => fn_168_m2 call env args
  | 1 => fn_168_m3 call env args
  | 0 => fn_168_m4 call env args
  | _ => if args.length ≥ 3 then fn_168_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_169_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_169_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_169_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_169_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_169_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c20 := env.getD 0 Value.nil
  let c21 := env.getD 1 Value.nil
  let c22 := env.getD 2 Value.nil
  do
    let f ← (pure c20)
    let a0 ← (pure c21)
    let a1 ← (pure c22)
    call f [a0, a1]

def fn_169 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_169_m1 call env args
  | 2 => fn_169_m2 call env args
  | 1 => fn_169_m3 call env args
  | 0 => fn_169_m4 call env args
  | _ => if args.length ≥ 3 then fn_169_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_170_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_170_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_170_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_170_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x44 := args.getD 0 Value.nil
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let f ← (pure c33)
    let a0 ← (pure c34)
    let a1 ← (pure x44)
    call f [a0, a1]

def fn_170_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let f ← (pure c33)
    let a0 ← (pure c34)
    call f [a0]

def fn_170 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_170_m1 call env args
  | 2 => fn_170_m2 call env args
  | 1 => fn_170_m3 call env args
  | 0 => fn_170_m4 call env args
  | _ => if args.length ≥ 3 then fn_170_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_166_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  pure (Value.closure 167 [x0, x1, x2, x3, x4])

def fn_166_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let x9 := args.getD 3 Value.nil
  pure (Value.closure 168 [x6, x7, x8, x9])

def fn_166_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x20 := args.getD 0 Value.nil
  let x21 := args.getD 1 Value.nil
  let x22 := args.getD 2 Value.nil
  pure (Value.closure 169 [x20, x21, x22])

def fn_166_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x33 := args.getD 0 Value.nil
  let x34 := args.getD 1 Value.nil
  pure (Value.closure 170 [x33, x34])

def fn_166_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x45 := args.getD 0 Value.nil
  pure x45

def fn_166 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_166_m1 call env args
  | 3 => fn_166_m2 call env args
  | 2 => fn_166_m3 call env args
  | 1 => fn_166_m4 call env args
  | _ => if args.length ≥ 4 then fn_166_m0 call env args
    else .error (.arity "clojure.core/partial" args.length)

def fn_142_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 152 []))
    let a1 ← (do
      let a0 ← (pure (Value.closure 161 []))
      let a1 ← (pure (Value.jobj "java.lang.Class" [("name", Value.str "java.lang.Class")]))
      fn_166 call [] [a0, a1])
    let a2 ← (do
      let a0 ← (pure x0)
      fn_165 call [] [a0])
    fn_158 call [] [a0, a1, a2]

def fn_142 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_142_m0 call env args
  | _ => .error (.arity "clojure.core/ns-imports" args.length)

def fn_144_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c1 := env.getD 0 Value.nil
  do
    let x3 ← (do
      let x ← (pure x2)
      let b ← Clj.instanceOfM call "clojure.lang.Var" x
      pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.Var"))))
    (do
      let t ← (pure x3)
      if truthy t then
        do
          let a0 ← (pure c1)
          let a1 ← (do
            let t ← (pure x2)
            Clj.fieldM t "ns")
          Clj.equivM call a0 a1
      else
        pure x3
    )

def fn_144 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_144_m0 call env args
  | _ => .error (.arity "clojure.core$ns_interns$fn" args.length)

def fn_143_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure x0)
      fn_176 call [] [a0])
    do
      let a0 ← (pure (Value.closure 152 []))
      let a1 ← (pure (Value.closure 144 [x1]))
      let a2 ← (do
        let a0 ← (pure x1)
        fn_165 call [] [a0])
      fn_158 call [] [a0, a1, a2]

def fn_143 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_143_m0 call env args
  | _ => .error (.arity "clojure.core/ns-interns" args.length)

def fn_146_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c1 := env.getD 0 Value.nil
  do
    let x3 ← (do
      let x ← (pure x2)
      let b ← Clj.instanceOfM call "clojure.lang.Var" x
      pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.Var"))))
    (do
      let t ← (pure x3)
      if truthy t then
        do
          let x4 ← (do
            let a0 ← (pure c1)
            let a1 ← (do
              let t ← (pure x2)
              Clj.fieldM t "ns")
            Clj.equivM call a0 a1)
          (do
            let t ← (pure x4)
            if truthy t then
              do
                let t ← (pure x2)
                Clj.jvirt call t "clojure.lang.Var" "isPublic()" []
            else
              pure x4
          )
      else
        pure x3
    )

def fn_146 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_146_m0 call env args
  | _ => .error (.arity "clojure.core$ns_publics$fn" args.length)

def fn_145_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure x0)
      fn_176 call [] [a0])
    do
      let a0 ← (pure (Value.closure 152 []))
      let a1 ← (pure (Value.closure 146 [x1]))
      let a2 ← (do
        let a0 ← (pure x1)
        fn_165 call [] [a0])
      fn_158 call [] [a0, a1, a2]

def fn_145 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_145_m0 call env args
  | _ => .error (.arity "clojure.core/ns-publics" args.length)

def fn_175_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.Symbol" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.Symbol")))

def fn_175 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_175_m0 call env args
  | _ => .error (.arity "clojure.core/symbol?" args.length)

def fn_149_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let _ ← (pure x0)
    let _ ← (pure x1)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Symbol/intern")

def fn_149_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x2)
    fn_175 call [] [a0])
    if truthy t then
      pure x2
    else
      (do
        let t ← (do
        let x ← (pure x2)
        let b ← Clj.instanceOfM call "java.lang.String" x
        pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.String"))))
        if truthy t then
          do
            let _ ← (pure x2)
            liftRun (Clj.externalV "unmodeled static call: clojure.lang.Symbol/intern")
        else
          (do
            let t ← (do
            let x ← (pure x2)
            let b ← Clj.instanceOfM call "clojure.lang.Var" x
            pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.Var"))))
            if truthy t then
              do
                let t ← (pure x2)
                Clj.jvirt call t "clojure.lang.Var" "toSymbol()" []
            else
              (do
                let t ← (do
                let x ← (pure x2)
                let b ← Clj.instanceOfM call "clojure.lang.Keyword" x
                pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.Keyword"))))
                if truthy t then
                  do
                    let t ← (pure x2)
                    Clj.fieldM t "sym"
                else
                  (do
                    let t ← (pure (Value.kw "else"))
                    if truthy t then
                      do
                        let x ← (do
                          let a0 ← (pure (Value.str "no conversion to symbol"))
                          pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0))
                        Clj.throwV x
                    else
                      pure Value.nil
                  )
              )
          )
      )
  )

def fn_149 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_149_m0 call env args
  | 1 => fn_149_m1 call env args
  | _ => .error (.arity "clojure.core/symbol" args.length)

def fn_164_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.Named" "getNamespace()" []

def fn_164 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_164_m0 call env args
  | _ => .error (.arity "clojure.core/namespace" args.length)

def fn_171_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let x1 ← (do
        let a0 ← (pure x0)
        fn_175 call [] [a0])
      (do
        let t ← (pure x1)
        if truthy t then
          do
            let x2 ← (do
              let a0 ← (pure x0)
              fn_164 call [] [a0])
            (do
              let t ← (pure x2)
              if truthy t then
                pure (Value.bool true)
              else
                pure x2
            )
        else
          pure x1
      ))
    let a0r ← Clj.realize call a0
    liftRun (Clj.booleanCastV a0r)

def fn_171 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_171_m0 call env args
  | _ => .error (.arity "clojure.core/qualified-symbol?" args.length)

def fn_184_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x1)
    let a1 ← (pure x2)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.containsV a0r a1r))
    if truthy t then
      pure Value.nil
    else
      do
        let _ ← (do
          let a0 ← (pure x0)
          fn_176 call [] [a0])
        let _ ← (pure x2)
        liftRun (Clj.externalV "unmodeled static call: clojure.lang.Compiler/maybeResolveIn")
  )

def fn_184_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let a0 ← (pure x3)
    let a1 ← (pure Value.nil)
    let a2 ← (pure x4)
    call (Value.closure 184 []) [a0, a1, a2]

def fn_184 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_184_m0 call env args
  | 2 => fn_184_m1 call env args
  | _ => .error (.arity "clojure.core/ns-resolve" args.length)

def fn_172_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*ns*"))
    let a1 ← (pure x0)
    let a2 ← (pure x1)
    fn_184 call [] [a0, a1, a2]

def fn_172_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*ns*"))
    let a1 ← (pure x2)
    fn_184 call [] [a0, a1]

def fn_172 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_172_m0 call env args
  | 1 => fn_172_m1 call env args
  | _ => .error (.arity "clojure.core/resolve" args.length)

def fn_173_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: no rule for static-field")

def fn_173 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_173_m0 call env args
    else .error (.arity "clojure.core/serialized-require" args.length)

def fn_148_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_171 call [] [a0])
    if truthy t then
      do
        let x1 ← (do
          let a0 ← (pure x0)
          fn_172 call [] [a0])
        (do
          let t ← (pure x1)
          if truthy t then
            pure x1
          else
            do
              let _ ← (do
                let a0 ← (do
                  let a0 ← (do
                    let a0 ← (pure x0)
                    fn_164 call [] [a0])
                  fn_149 call [] [a0])
                fn_173 call [] [a0])
              do
                let a0 ← (pure x0)
                fn_172 call [] [a0]
        )
    else
      do
        let x ← (do
          let a0 ← (do
            let a0 ← (pure (Value.str "Not a qualified symbol: "))
            let a1 ← (pure x0)
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.strV [a0r, a1r]))
          pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0))
        Clj.throwV x
  )

def fn_148 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_148_m0 call env args
  | _ => .error (.arity "clojure.core/requiring-resolve" args.length)

def fn_150_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    Clj.toArrayM call a0

def fn_150 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_150_m0 call env args
  | _ => .error (.arity "clojure.core/to-array" args.length)

def fn_174_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentTreeMap/create")

def fn_174 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_174_m0 call env args
    else .error (.arity "clojure.core/sorted-map" args.length)

def fn_153_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      fn_174 call [] [])
    let a1 ← (pure x0)
    fn_139 call [] [a0, a1]

def fn_153 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_153_m0 call env args
  | _ => .error (.arity "clojure.datafy/sortmap" args.length)

def fn_159_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure x0

def fn_159 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_159_m0 call env args
  | _ => .error (.arity "clojure.core/identity" args.length)

def fn_160_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a0r ← Clj.realize call a0
    liftRun (Clj.inc a0r)

def fn_160 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_160_m0 call env args
  | _ => .error (.arity "clojure.core/inc'" args.length)

def fn_161_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := Value.closure 161 env
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "java.lang.Class" "isInstance(java.lang.Object)" [a0]

def fn_161 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_161_m0 call env args
  | _ => .error (.arity "clojure.core/instance?" args.length)

def fn_185_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let a0 ← (pure (Value.closure 188 []))
    let a1 ← (pure (Value.kw "require"))
    let a2 ← (pure x0)
    let a2r ← Clj.realizeColl call a2
    Clj.applyV call a0 [a1] a2r

def fn_185 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_185_m0 call env args
    else .error (.arity "clojure.core/require" args.length)

def fn_203_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (pure x0)
    if truthy t then
      pure (Value.bool false)
    else
      pure (Value.bool true)
  )

def fn_203 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_203_m0 call env args
  | _ => .error (.arity "clojure.core/not" args.length)

def fn_190_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
    fn_203 call [] [a0]

def fn_190_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let f ← (pure c0)
      let a0 ← (pure x4)
      let a1 ← (pure x5)
      call f [a0, a1])
    fn_203 call [] [a0]

def fn_190_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let f ← (pure c0)
      let a0 ← (pure x6)
      call f [a0])
    fn_203 call [] [a0]

def fn_190_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let f ← (pure c0)
      call f [])
    fn_203 call [] [a0]

def fn_190 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_190_m1 call env args
  | 1 => fn_190_m2 call env args
  | 0 => fn_190_m3 call env args
  | _ => if args.length ≥ 2 then fn_190_m0 call env args
    else .error (.arity "clojure.core$complement$fn" args.length)

def fn_189_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure (Value.closure 190 [x0])

def fn_189 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_189_m0 call env args
  | _ => .error (.arity "clojure.core/complement" args.length)

def fn_259_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  do
    let x8 ← (do
      let a0 ← (pure (Value.closure 20 []))
      let a1 ← (pure c6)
      call (Value.closure 257 []) [a0, a1])
    (do
      let t ← (do
      let a0 ← (pure (Value.closure 159 []))
      let a1 ← (pure x8)
      let a1r ← Clj.realizeColl call a1
      Clj.everyV call a0 a1r)
      if truthy t then
        do
          let a0 ← (do
            let a0 ← (pure (Value.closure 11 []))
            let a1 ← (pure x8)
            call (Value.closure 257 []) [a0, a1])
          let a1 ← (do
            let f ← (pure c7)
            let a0 ← (do
              let a0 ← (pure (Value.closure 12 []))
              let a1 ← (pure x8)
              call (Value.closure 257 []) [a0, a1])
            call f [a0])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_259 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_259_m0 call env args
  | _ => .error (.arity "clojure.core$map$step$fn" args.length)

def fn_258_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := Value.closure 258 env
  do
    let a0 ← (pure (Value.closure 259 [x6, x7]))
    Clj.lazySeq a0

def fn_258 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_258_m0 call env args
  | _ => .error (.arity "clojure.core$map$step" args.length)

def fn_260_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (pure c0)
    let a1 ← (pure x9)
    let a1r ← Clj.realizeColl call a1
    Clj.applyV call a0 [] a1r

def fn_260 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_260_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_261_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            call (Value.closure 257 []) [a0, a1, a2, a3])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_261 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_261_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_262_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            call (Value.closure 257 []) [a0, a1, a2])
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_262 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_262_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_249_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.ChunkBuffer" "chunk()" []

def fn_249 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_249_m0 call env args
  | _ => .error (.arity "clojure.core/chunk" args.length)

def fn_250_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.jvirt call t "clojure.lang.ChunkBuffer" "add(java.lang.Object)" [a0]

def fn_250 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_250_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-append" args.length)

def fn_251_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.ChunkBuffer")

def fn_251 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_251_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-buffer" args.length)

def fn_263_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
                  fn_251 call [] [a0])
                do
                  let _ ← (do
                    let x32 ← (do
                      let a0 ← (pure x30)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.longCastV a0r))
                    do
                      let x33 ← (pure (Value.long 0))
                      let rec loop_263_3 (fuel : Nat) (x33 : Value) : M Value :=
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
                                    fn_250 call [] [a0, a1])
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x33)
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.uncheckedIncV a0r))
                                    loop_263_3 nfuel a0
                              else
                                pure Value.nil
                            )
                      loop_263_3 1000000 x33)
                  do
                    let a0 ← (do
                      let a0 ← (pure x31)
                      fn_249 call [] [a0])
                    let a1 ← (do
                      let a0 ← (pure c25)
                      let a1 ← (do
                        let a0 ← (pure x28)
                        fn_187 call [] [a0])
                      call (Value.closure 257 []) [a0, a1])
                    fn_186 call [] [a0, a1]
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
                  call (Value.closure 257 []) [a0, a1])
                Clj.consM a0 a1
          )
      else
        pure Value.nil
    )

def fn_263 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_263_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_265_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_265_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_265_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x41 := args.getD 0 Value.nil
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    let a0 ← (pure x41)
    call f [a0]

def fn_265_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c34 := env.getD 0 Value.nil
  let c35 := env.getD 1 Value.nil
  do
    let f ← (pure c35)
    call f []

def fn_265 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_265_m1 call env args
  | 1 => fn_265_m2 call env args
  | 0 => fn_265_m3 call env args
  | _ => if args.length ≥ 2 then fn_265_m0 call env args
    else .error (.arity "clojure.core$map$fn$fn" args.length)

def fn_264_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x35 := args.getD 0 Value.nil
  let c34 := env.getD 0 Value.nil
  pure (Value.closure 265 [c34, x35])

def fn_264 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_264_m0 call env args
  | _ => .error (.arity "clojure.core$map$fn" args.length)

def fn_257_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  do
    let x5 ← (pure (Value.closure 258 []))
    do
      let a0 ← (pure (Value.closure 260 [x0]))
      let a1 ← (do
        let f ← (pure x5)
        let a0 ← (do
          let a0 ← (pure x4)
          let a1 ← (pure x3)
          let a2 ← (pure x2)
          let a3 ← (pure x1)
          liftRun ([a1, a2, a3].foldlM Clj.conjV a0))
        call f [a0])
      call (Value.closure 257 []) [a0, a1]

def fn_257_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let x12 := args.getD 2 Value.nil
  let x13 := args.getD 3 Value.nil
  do
    let a0 ← (pure (Value.closure 261 [x10, x11, x12, x13]))
    Clj.lazySeq a0

def fn_257_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x19 := args.getD 0 Value.nil
  let x20 := args.getD 1 Value.nil
  let x21 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 262 [x19, x20, x21]))
    Clj.lazySeq a0

def fn_257_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x25 := args.getD 0 Value.nil
  let x26 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 263 [x25, x26]))
    Clj.lazySeq a0

def fn_257_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x34 := args.getD 0 Value.nil
  pure (Value.closure 264 [x34])

def fn_257 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_257_m1 call env args
  | 3 => fn_257_m2 call env args
  | 2 => fn_257_m3 call env args
  | 1 => fn_257_m4 call env args
  | _ => if args.length ≥ 4 then fn_257_m0 call env args
    else .error (.arity "clojure.core/map" args.length)

def fn_192_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let x3 ← (do
      let a0 ← (pure (Value.closure 20 []))
      let a1 ← (do
        let a0 ← (pure c2)
        let a1 ← (pure c1)
        let a2 ← (pure c0)
        liftRun ([a1, a2].foldlM Clj.conjV a0))
      fn_257 call [] [a0, a1])
    (do
      let t ← (do
      let a0 ← (pure (Value.closure 159 []))
      let a1 ← (pure x3)
      let a1r ← Clj.realizeColl call a1
      Clj.everyV call a0 a1r)
      if truthy t then
        do
          let a0 ← (do
            let a0 ← (pure (Value.closure 11 []))
            let a1 ← (pure x3)
            fn_257 call [] [a0, a1])
          let a1 ← (do
            let a0 ← (pure (Value.closure 191 []))
            let a1 ← (do
              let a0 ← (pure (Value.closure 12 []))
              let a1 ← (pure x3)
              fn_257 call [] [a0, a1])
            let a1r ← Clj.realizeColl call a1
            Clj.applyV call a0 [] a1r)
          fn_177 call [] [a0, a1]
      else
        pure Value.nil
    )

def fn_192 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_192_m0 call env args
  | _ => .error (.arity "clojure.core$interleave$fn" args.length)

def fn_193_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c4 := env.getD 0 Value.nil
  let c5 := env.getD 1 Value.nil
  do
    let x6 ← (do
      let a0 ← (pure c4)
      Clj.seqM call a0)
    let x7 ← (do
      let a0 ← (pure c5)
      Clj.seqM call a0)
    (do
      let t ← (do
      let x8 ← (pure x6)
      (do
        let t ← (pure x8)
        if truthy t then
          pure x7
        else
          pure x8
      ))
      if truthy t then
        do
          let a0 ← (do
            let a0 ← (pure x6)
            Clj.firstM call a0)
          let a1 ← (do
            let a0 ← (do
              let a0 ← (pure x7)
              Clj.firstM call a0)
            let a1 ← (do
              let a0 ← (do
                let a0 ← (pure x6)
                Clj.moreM call a0)
              let a1 ← (do
                let a0 ← (pure x7)
                Clj.moreM call a0)
              call (Value.closure 191 []) [a0, a1])
            Clj.consM a0 a1)
          Clj.consM a0 a1
      else
        pure Value.nil
    )

def fn_193 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_193_m0 call env args
  | _ => .error (.arity "clojure.core$interleave$fn" args.length)

def fn_194_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c9 := env.getD 0 Value.nil
  pure c9

def fn_194 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_194_m0 call env args
  | _ => .error (.arity "clojure.core$interleave$fn" args.length)

def fn_191_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let a0 ← (pure (Value.closure 192 [x0, x1, x2]))
    Clj.lazySeq a0

def fn_191_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 193 [x4, x5]))
    Clj.lazySeq a0

def fn_191_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 194 [x9]))
    Clj.lazySeq a0

def fn_191_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.lst [])

def fn_191 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_191_m1 call env args
  | 1 => fn_191_m2 call env args
  | 0 => fn_191_m3 call env args
  | _ => if args.length ≥ 2 then fn_191_m0 call env args
    else .error (.arity "clojure.core/interleave" args.length)

def fn_246_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.volatileReset t a0

def fn_246 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_246_m0 call env args
  | _ => .error (.arity "clojure.core/vreset!" args.length)

def fn_197_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let c2 := env.getD 0 Value.nil
  let c3 := env.getD 1 Value.nil
  let c4 := env.getD 2 Value.nil
  (do
    let t ← (do
    let a0 ← (pure c4)
    Clj.derefM call a0)
    if truthy t then
      do
        let x7 ← (do
          let f ← (pure c3)
          let a0 ← (pure x5)
          let a1 ← (pure c2)
          call f [a0, a1])
        (do
          let t ← (do
          let a0 ← (pure x7)
          let a0r ← Clj.realize call a0
          liftRun (Clj.isReducedV a0r))
          if truthy t then
            pure x7
          else
            do
              let f ← (pure c3)
              let a0 ← (pure x7)
              let a1 ← (pure x6)
              call f [a0, a1]
        )
    else
      do
        let _ ← (do
          let a0 ← (pure c4)
          let a1 ← (pure (Value.bool true))
          fn_246 call [] [a0, a1])
        do
          let f ← (pure c3)
          let a0 ← (pure x5)
          let a1 ← (pure x6)
          call f [a0, a1]
  )

def fn_197_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let c2 := env.getD 0 Value.nil
  let c3 := env.getD 1 Value.nil
  let c4 := env.getD 2 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (pure x8)
    call f [a0]

def fn_197_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c2 := env.getD 0 Value.nil
  let c3 := env.getD 1 Value.nil
  let c4 := env.getD 2 Value.nil
  do
    let f ← (pure c3)
    call f []

def fn_197 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_197_m0 call env args
  | 1 => fn_197_m1 call env args
  | 0 => fn_197_m2 call env args
  | _ => .error (.arity "clojure.core$interpose$fn$fn" args.length)

def fn_245_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    Clj.newObj "clojure.lang.Volatile" [("val", a0)]

def fn_245 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_245_m0 call env args
  | _ => .error (.arity "clojure.core/volatile!" args.length)

def fn_196_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let c2 := env.getD 0 Value.nil
  do
    let x4 ← (do
      let a0 ← (pure (Value.bool false))
      fn_245 call [] [a0])
    pure (Value.closure 197 [c2, x3, x4])

def fn_196 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_196_m0 call env args
  | _ => .error (.arity "clojure.core$interpose$fn" args.length)

def fn_206_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  liftRun (Clj.externalV "unsupported: line 3032: clojure.lang.Repeat/create arity 2 != 1")

def fn_206_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (pure x2)
    Clj.repeatSeq a0

def fn_206 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_206_m0 call env args
  | 1 => fn_206_m1 call env args
  | _ => .error (.arity "clojure.core/repeat" args.length)

def fn_212_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let rec fn_212_m0_loop (fuel : Nat) (x4 : Value) (x5 : Value) : M Value :=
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
                fn_212_m0_loop nfuel a0 a1
            else
              pure x6
          )
  fn_212_m0_loop 1000000 x4 x5

def fn_212 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_212_m0 call env args
  | _ => .error (.arity "clojure.core$drop$step" args.length)

def fn_213_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c3 := env.getD 2 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (pure c0)
    let a1 ← (pure c1)
    call f [a0, a1]

def fn_213 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_213_m0 call env args
  | _ => .error (.arity "clojure.core$drop$fn" args.length)

def fn_215_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_215_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let c9 := env.getD 0 Value.nil
  let c10 := env.getD 1 Value.nil
  do
    let f ← (pure c9)
    let a0 ← (pure x14)
    call f [a0]

def fn_215_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c9 := env.getD 0 Value.nil
  let c10 := env.getD 1 Value.nil
  do
    let f ← (pure c9)
    call f []

def fn_215 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_215_m0 call env args
  | 1 => fn_215_m1 call env args
  | 0 => fn_215_m2 call env args
  | _ => .error (.arity "clojure.core$drop$fn$fn" args.length)

def fn_214_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let c8 := env.getD 0 Value.nil
  do
    let x10 ← (do
      let a0 ← (pure c8)
      fn_245 call [] [a0])
    pure (Value.closure 215 [x9, x10])

def fn_214 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_214_m0 call env args
  | _ => .error (.arity "clojure.core$drop$fn" args.length)

def fn_211_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  (do
    let t ← (do
    let x ← (pure x1)
    let b ← Clj.instanceOfM call "clojure.lang.IDrop" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IDrop"))))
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
                fn_162 call [] [a0])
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
        let x3 ← (pure (Value.closure 212 []))
        do
          let a0 ← (pure (Value.closure 213 [x0, x1, x3]))
          Clj.lazySeq a0
  )

def fn_211_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  pure (Value.closure 214 [x8])

def fn_211 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_211_m0 call env args
  | 1 => fn_211_m1 call env args
  | _ => .error (.arity "clojure.core/drop" args.length)

def fn_195_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.long 1))
    let a1 ← (do
      let a0 ← (do
        let a0 ← (pure x0)
        fn_206 call [] [a0])
      let a1 ← (pure x1)
      fn_191 call [] [a0, a1])
    fn_211 call [] [a0, a1]

def fn_195_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  pure (Value.closure 196 [x2])

def fn_195 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_195_m0 call env args
  | 1 => fn_195_m1 call env args
  | _ => .error (.arity "clojure.core/interpose" args.length)

def fn_198_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.Keyword" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.Keyword")))

def fn_198 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_198_m0 call env args
  | _ => .error (.arity "clojure.core/keyword?" args.length)

def fn_244_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := Value.closure 244 env
  do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.IPersistentVector" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IPersistentVector")))

def fn_244 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_244_m0 call env args
  | _ => .error (.arity "clojure.core/vector?" args.length)

def fn_199_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure x0)
      fn_175 call [] [a0])
    (do
      let t ← (pure x1)
      if truthy t then
        pure x1
      else
        do
          let x2 ← (do
            let a0 ← (pure x0)
            fn_244 call [] [a0])
          (do
            let t ← (pure x2)
            if truthy t then
              do
                let x3 ← (do
                  let a0 ← (do
                    let a0 ← (pure x0)
                    Clj.secondM call a0)
                  let a1 ← (pure Value.nil)
                  (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
                (do
                  let t ← (pure x3)
                  if truthy t then
                    pure x3
                  else
                    do
                      let a0 ← (do
                        let a0 ← (pure x0)
                        Clj.secondM call a0)
                      fn_198 call [] [a0]
                )
            else
              pure x2
          )
    )

def fn_199 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_199_m0 call env args
  | _ => .error (.arity "clojure.core/libspec?" args.length)

def fn_204_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_175 call [] [a0])
    if truthy t then
      do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        Clj.consM a0 a1
    else
      do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        fn_177 call [] [a0, a1]
  )

def fn_204 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_204_m0 call env args
  | _ => .error (.arity "clojure.core/prependss" args.length)

def fn_222_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            fn_130 call [] [a0])
            if truthy t then
              do
                let x4 ← (do
                  let a0 ← (pure x3)
                  fn_128 call [] [a0])
                let x5 ← (do
                  let a0 ← (pure x4)
                  Clj.countM call a0)
                let x6 ← (do
                  let a0 ← (pure x5)
                  fn_251 call [] [a0])
                do
                  let _ ← (do
                    let x7 ← (do
                      let a0 ← (pure x5)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.longCastV a0r))
                    do
                      let x8 ← (pure (Value.long 0))
                      let rec loop_222_4 (fuel : Nat) (x8 : Value) : M Value :=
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
                                          fn_250 call [] [a0, a1]
                                      else
                                        pure Value.nil
                                    ))
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x8)
                                      let a0r ← Clj.realize call a0
                                      liftRun (Clj.uncheckedIncV a0r))
                                    loop_222_4 nfuel a0
                              else
                                pure Value.nil
                            )
                      loop_222_4 1000000 x8)
                  do
                    let a0 ← (do
                      let a0 ← (pure x6)
                      fn_249 call [] [a0])
                    let a1 ← (do
                      let a0 ← (pure c0)
                      let a1 ← (do
                        let a0 ← (pure x3)
                        fn_187 call [] [a0])
                      call (Value.closure 221 []) [a0, a1])
                    fn_186 call [] [a0, a1]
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
                        call (Value.closure 221 []) [a0, a1])
                      Clj.consM a0 a1
                  else
                    do
                      let a0 ← (pure c0)
                      let a1 ← (pure x11)
                      call (Value.closure 221 []) [a0, a1]
                )
          )
      else
        pure Value.nil
    )

def fn_222 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_222_m0 call env args
  | _ => .error (.arity "clojure.core$filter$fn" args.length)

def fn_224_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_224_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  let c12 := env.getD 0 Value.nil
  let c13 := env.getD 1 Value.nil
  do
    let f ← (pure c13)
    let a0 ← (pure x16)
    call f [a0]

def fn_224_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c12 := env.getD 0 Value.nil
  let c13 := env.getD 1 Value.nil
  do
    let f ← (pure c13)
    call f []

def fn_224 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_224_m0 call env args
  | 1 => fn_224_m1 call env args
  | 0 => fn_224_m2 call env args
  | _ => .error (.arity "clojure.core$filter$fn$fn" args.length)

def fn_223_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let c12 := env.getD 0 Value.nil
  pure (Value.closure 224 [c12, x13])

def fn_223 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_223_m0 call env args
  | _ => .error (.arity "clojure.core$filter$fn" args.length)

def fn_221_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 222 [x0, x1]))
    Clj.lazySeq a0

def fn_221_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  pure (Value.closure 223 [x12])

def fn_221 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_221_m0 call env args
  | 1 => fn_221_m1 call env args
  | _ => .error (.arity "clojure.core/filter" args.length)

def fn_205_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x0)
      fn_189 call [] [a0])
    let a1 ← (pure x1)
    fn_221 call [] [a0, a1]

def fn_205_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x2)
      fn_189 call [] [a0])
    fn_221 call [] [a0]

def fn_205 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_205_m0 call env args
  | 1 => fn_205_m1 call env args
  | _ => .error (.arity "clojure.core/remove" args.length)

def fn_236_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
    fn_203 call [] [a0]

def fn_236_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x3)
      let a1 ← (pure x4)
      Clj.equivM call a0 a1)
    fn_203 call [] [a0]

def fn_236_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  pure (Value.bool false)

def fn_236 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_236_m1 call env args
  | 1 => fn_236_m2 call env args
  | _ => if args.length ≥ 2 then fn_236_m0 call env args
    else .error (.arity "clojure.core/not=" args.length)

def fn_208_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let t ← (pure x7)
      Clj.jvirt call t "java.lang.StackTraceElement" "getMethodName()" [])
    let a1 ← (pure (Value.str "doInvoke"))
    fn_236 call [] [a0, a1]

def fn_208 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_208_m0 call env args
  | _ => .error (.arity "clojure.core$throw_if$boring_QMARK_" args.length)

def fn_217_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let rec fn_217_m0_loop (fuel : Nat) (x3 : Value) (x4 : Value) : M Value :=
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
                fn_217_m0_loop nfuel a0 a1
            else
              pure x5
          )
  fn_217_m0_loop 1000000 x3 x4

def fn_217 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_217_m0 call env args
  | _ => .error (.arity "clojure.core$drop_while$step" args.length)

def fn_218_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let f ← (pure c2)
    let a0 ← (pure c0)
    let a1 ← (pure c1)
    call f [a0, a1]

def fn_218 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_218_m0 call env args
  | _ => .error (.arity "clojure.core$drop_while$fn" args.length)

def fn_220_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            fn_246 call [] [a0, a1])
          do
            let f ← (pure c8)
            let a0 ← (pure x10)
            let a1 ← (pure x11)
            call f [a0, a1]
    )

def fn_220_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  let c7 := env.getD 0 Value.nil
  let c8 := env.getD 1 Value.nil
  let c9 := env.getD 2 Value.nil
  do
    let f ← (pure c8)
    let a0 ← (pure x14)
    call f [a0]

def fn_220_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c7 := env.getD 0 Value.nil
  let c8 := env.getD 1 Value.nil
  let c9 := env.getD 2 Value.nil
  do
    let f ← (pure c8)
    call f []

def fn_220 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_220_m0 call env args
  | 1 => fn_220_m1 call env args
  | 0 => fn_220_m2 call env args
  | _ => .error (.arity "clojure.core$drop_while$fn$fn" args.length)

def fn_219_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let c7 := env.getD 0 Value.nil
  do
    let x9 ← (do
      let a0 ← (pure (Value.bool true))
      fn_245 call [] [a0])
    pure (Value.closure 220 [c7, x8, x9])

def fn_219 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_219_m0 call env args
  | _ => .error (.arity "clojure.core$drop_while$fn" args.length)

def fn_216_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (pure (Value.closure 217 []))
    do
      let a0 ← (pure (Value.closure 218 [x0, x1, x2]))
      Clj.lazySeq a0

def fn_216_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  pure (Value.closure 219 [x7])

def fn_216 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_216_m0 call env args
  | 1 => fn_216_m1 call env args
  | _ => .error (.arity "clojure.core/drop-while" args.length)

def fn_227_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let _ ← (pure x0)
    let _ ← (do
      let a0 ← (pure x1)
      Clj.seqM call a0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.RT/seqToTypedArray")

def fn_227_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let _ ← (do
      let a0 ← (pure x2)
      Clj.seqM call a0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.RT/seqToTypedArray")

def fn_227 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_227_m0 call env args
  | 1 => fn_227_m1 call env args
  | _ => .error (.arity "clojure.core/into-array" args.length)

def fn_207_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: no rule for static-field")

def fn_207 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 2 then fn_207_m0 call env args
    else .error (.arity "clojure.core/throw-if" args.length)

def fn_188_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_188 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_188_m0 call env args
    else .error (.arity "clojure.core/load-libs" args.length)

def fn_210_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Namespace/findOrCreate")

def fn_210 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_210_m0 call env args
  | _ => .error (.arity "clojure.core/create-ns" args.length)

def fn_201_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x19 := args.getD 0 Value.nil
  let x20 := args.getD 1 Value.nil
  let x21 := args.getD 2 Value.nil
  do
    let a0 ← (pure x19)
    fn_210 call [] [a0]

def fn_201 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_201_m0 call env args
  | _ => .error (.arity "clojure.core$load_lib$fn" args.length)

def fn_243_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Namespace/remove")

def fn_243 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_243_m0 call env args
  | _ => .error (.arity "clojure.core/remove-ns" args.length)

def fn_202_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c4 := env.getD 0 Value.nil
  let c11 := env.getD 1 Value.nil
  let c16 := env.getD 2 Value.nil
  let c18 := env.getD 3 Value.nil
  let c23 := env.getD 4 Value.nil
  Clj.tryV
    (
      do
        let f ← (pure c18)
        let a0 ← (pure c4)
        let a1 ← (pure c16)
        let a2 ← (pure c11)
        call f [a0, a1, a2]
    )
    [
      ("java.lang.Exception", fun x25 => (
        do
          let _ ← ((do
            let t ← (pure c23)
            if truthy t then
              do
                let a0 ← (pure c4)
                fn_243 call [] [a0]
            else
              pure Value.nil
          ))
          do
            let x ← (pure x25)
            Clj.throwV x
      ))
    ]
    none

def fn_202 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_202_m0 call env args
  | _ => .error (.arity "clojure.core$load_lib$fn" args.length)

def fn_209_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*ns*"))
    let a0 ← (pure x0)
    let a1 ← (do
      let a0 ← (pure x1)
      fn_176 call [] [a0])
    Clj.jvirt call t "clojure.lang.Namespace" "addAlias(clojure.lang.Symbol,clojure.lang.Namespace)" [a0, a1]

def fn_209 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_209_m0 call env args
  | _ => .error (.arity "clojure.core/alias" args.length)

def fn_226_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentHashMap/create")

def fn_226_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.mapv [])

def fn_226 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_226_m1 call env args
  | _ => if args.length ≥ 0 then fn_226_m0 call env args
    else .error (.arity "clojure.core/hash-map" args.length)

def fn_253_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_253_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_253_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_253_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_253_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c3 := env.getD 0 Value.nil
  let c4 := env.getD 1 Value.nil
  do
    let f ← (pure c3)
    let a0 ← (do
      let f ← (pure c4)
      call f [])
    call f [a0]

def fn_253 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_253_m1 call env args
  | 2 => fn_253_m2 call env args
  | 1 => fn_253_m3 call env args
  | 0 => fn_253_m4 call env args
  | _ => if args.length ≥ 3 then fn_253_m0 call env args
    else .error (.arity "clojure.core$comp$fn" args.length)

def fn_267_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let rec fn_267_m0_loop (fuel : Nat) (x0 : Value) (x1 : Value) (x2 : Value) : M Value :=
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
                      fn_129 call [] [a0])
                    fn_267_m0_loop nfuel a0 a1 a2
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
                    fn_267_m0_loop nfuel a0 a1 a2
              )
            else
              pure x1
          )
  fn_267_m0_loop 1000000 x0 x1 x2

def fn_267_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          call (Value.closure 267 []) [a0, a1, a2]
      else
        do
          let f ← (pure x4)
          call f []
    )

def fn_267 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_267_m0 call env args
  | 2 => fn_267_m1 call env args
  | _ => .error (.arity "clojure.core/reduce0" args.length)

def fn_282_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
                  call (Value.closure 282 []) [a0])
                Clj.consM a0 a1
            else
              pure Value.nil
          )
      )
  )

def fn_282 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_282_m0 call env args
  | _ => .error (.arity "clojure.core/spread" args.length)

def fn_274_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
            fn_282 call [] [a0])
          Clj.consM a0 a1)
        Clj.consM a0 a1)
      Clj.consM a0 a1)
    Clj.consM a0 a1

def fn_274_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_274_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_274_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let x13 := args.getD 1 Value.nil
  do
    let a0 ← (pure x12)
    let a1 ← (pure x13)
    Clj.consM a0 a1

def fn_274_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  do
    let a0 ← (pure x14)
    Clj.seqM call a0

def fn_274 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_274_m1 call env args
  | 3 => fn_274_m2 call env args
  | 2 => fn_274_m3 call env args
  | 1 => fn_274_m4 call env args
  | _ => if args.length ≥ 4 then fn_274_m0 call env args
    else .error (.arity "clojure.core/list*" args.length)

def fn_252_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let a0 ← (pure (Value.closure 252 []))
    let a1 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      fn_274 call [] [a0, a1, a2])
    fn_267 call [] [a0, a1]

def fn_252_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  pure (Value.closure 253 [x3, x4])

def fn_252_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x15 := args.getD 0 Value.nil
  pure x15

def fn_252_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.closure 159 [])

def fn_252 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_252_m1 call env args
  | 1 => fn_252_m2 call env args
  | 0 => fn_252_m3 call env args
  | _ => if args.length ≥ 2 then fn_252_m0 call env args
    else .error (.arity "clojure.core/comp" args.length)

def fn_234_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  do
    let a0 ← (pure (Value.closure 177 []))
    let a1 ← (do
      let a0 ← (pure (Value.closure 257 []))
      let a1 ← (pure x0)
      let a2 ← (pure x1)
      let a2r ← Clj.realizeColl call a2
      Clj.applyV call a0 [a1] a2r)
    let a1r ← Clj.realizeColl call a1
    Clj.applyV call a0 [] a1r

def fn_234_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x2)
      fn_257 call [] [a0])
    let a1 ← (pure (Value.closure 247 []))
    fn_252 call [] [a0, a1]

def fn_234 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_234_m1 call env args
  | _ => if args.length ≥ 1 then fn_234_m0 call env args
    else .error (.arity "clojure.core/mapcat" args.length)

def fn_270_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := Value.closure 270 env
  do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "java.lang.String" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.String")))

def fn_270 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_270_m0 call env args
  | _ => .error (.arity "clojure.core/string?" args.length)

def fn_235_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_270 call [] [a0])
    if truthy t then
      pure x0
    else
      do
        let t ← (pure x0)
        Clj.jvirt call t "clojure.lang.Named" "getName()" []
  )

def fn_235 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_235_m0 call env args
  | _ => .error (.arity "clojure.core/name" args.length)

def fn_237_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (do
      let a0 ← (pure x0)
      fn_176 call [] [a0])
    Clj.jvirt call t "clojure.lang.Namespace" "getName()" []

def fn_237 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_237_m0 call env args
  | _ => .error (.arity "clojure.core/ns-name" args.length)

def fn_238_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/popThreadBindings")

def fn_238 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_238_m0 call env args
  | _ => .error (.arity "clojure.core/pop-thread-bindings" args.length)

def fn_241_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/pushThreadBindings")

def fn_241 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_241_m0 call env args
  | _ => .error (.arity "clojure.core/push-thread-bindings" args.length)

def fn_239_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let x1 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
    do
      do
        let _ ← (do
          let a0 ← (do
            let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
            let a1 ← (pure x1)
            fn_226 call [] [a0, a1])
          fn_241 call [] [a0])
        Clj.tryV
          (
            do
              let _ ← (do
                let a0 ← (pure (Value.closure 266 []))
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
              fn_238 call [] []
          ))

def fn_239 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_239_m0 call env args
    else .error (.arity "clojure.core/print-str" args.length)

def fn_266_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    do
      let _ ← (do
        let a0 ← (do
          let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*print-readably*")]))
          let a1 ← (pure Value.nil)
          fn_226 call [] [a0, a1])
        fn_241 call [] [a0])
      Clj.tryV
        (
          do
            let a0 ← (pure (Value.closure 275 []))
            let a1 ← (pure x0)
            let a1r ← Clj.realizeColl call a1
            Clj.applyV call a0 [] a1r
        )
        []
        (some (
          do
            fn_238 call [] []
        ))

def fn_266 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_266_m0 call env args
    else .error (.arity "clojure.core/print" args.length)

def fn_240_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 225 []))
      let a1 ← (pure x0)
      let a2 ← (pure x1)
      let a2r ← Clj.realizeColl call a2
      Clj.applyV call a0 [a1] a2r)
    fn_266 call [] [a0]

def fn_240 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 1 then fn_240_m0 call env args
    else .error (.arity "clojure.core/printf" args.length)

def fn_200_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_200 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 2 then fn_200_m0 call env args
    else .error (.arity "clojure.core/load-lib" args.length)

def fn_225_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  do
    let _ ← (pure x0)
    let _ ← (do
      let a0 ← (pure x1)
      fn_150 call [] [a0])
    liftRun (Clj.externalV "unmodeled static call: java.lang.String/format")

def fn_225 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 1 then fn_225_m0 call env args
    else .error (.arity "clojure.core/format" args.length)

def fn_230_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 15 []))
    let a1 ← (pure x3)
    let a2 ← (pure x4)
    fn_267 call [] [a0, a1, a2]

def fn_230 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_230_m0 call env args
  | _ => .error (.arity "clojure.core$load_all$fn$fn" args.length)

def fn_233_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  do
    let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*loaded-libs*"))
    let a1 ← (pure (Value.closure 15 []))
    let a2 ← (pure c0)
    Clj.commuteV call a0 a1 [a2]

def fn_233 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_233_m0 call env args
  | _ => .error (.arity "clojure.core$load_one$fn" args.length)

def fn_255_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  Clj.tryV
    (
      do
        let _ ← (do
          let t ← (pure c6)
          let a0 ← (pure (Value.long 1))
          Clj.jvirt call t "java.lang.String" "substring(int)" [a0])
        liftRun (Clj.externalV "unmodeled static call: clojure.lang.RT/load")
    )
    []
    (some (
      do
        fn_238 call [] []
    ))

def fn_255 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_255_m0 call env args
  | _ => .error (.arity "clojure.core$load$fn" args.length)

def fn_256_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c11 := env.getD 0 Value.nil
  Clj.tryV
    (
      do
        let _ ← (do
          let t ← (pure c11)
          let a0 ← (pure (Value.long 1))
          Clj.jvirt call t "java.lang.String" "substring(int)" [a0])
        liftRun (Clj.externalV "unmodeled static call: clojure.lang.RT/load")
    )
    []
    (some (
      do
        fn_238 call [] []
    ))

def fn_256 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_256_m0 call env args
  | _ => .error (.arity "clojure.core$load$fn" args.length)

def fn_272_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x2)
    let a1 ← (pure c0)
    Clj.equivM call a0 a1)
    if truthy t then
      do
        let a0 ← (pure (Value.str "[ "))
        let a1 ← (pure x2)
        let a2 ← (pure (Value.str " ]"))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        let a2r ← Clj.realize call a2
        liftRun (Clj.strV [a0r, a1r, a2r])
    else
      pure x2
  )

def fn_272 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_272_m0 call env args
  | _ => .error (.arity "clojure.core$check_cyclic_dependency$fn" args.length)

def fn_281_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let rec fn_281_m0_loop (fuel : Nat) (x0 : Value) (x1 : Value) : M Value :=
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
                        fn_281_m0_loop nfuel a0 a1
                  )
            else
              pure Value.nil
          )
  fn_281_m0_loop 1000000 x0 x1

def fn_281 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_281_m0 call env args
  | _ => .error (.arity "clojure.core/some" args.length)

def fn_271_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (do
      let a0 ← (pure x0)
      pure (Value.setv [a0]))
    let a1 ← (do
      let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*pending-paths*"))
      Clj.moreM call a0)
    fn_281 call [] [a0, a1])
    if truthy t then
      do
        let x1 ← (do
          let a0 ← (pure (Value.closure 272 [x0]))
          let a1 ← (do
            let a0 ← (pure x0)
            let a1 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*pending-paths*"))
            Clj.consM a0 a1)
          fn_257 call [] [a0, a1])
        let x3 ← (do
          let a0 ← (pure (Value.closure 62 []))
          let a1 ← (do
            let a0 ← (pure (Value.str "->"))
            let a1 ← (pure x1)
            fn_195 call [] [a0, a1])
          let a1r ← Clj.realizeColl call a1
          Clj.applyV call a0 [] a1r)
        do
          let a0 ← (pure (Value.bool true))
          let a1 ← (pure (Value.str "Cyclic load dependency: %s"))
          let a2 ← (pure x3)
          fn_207 call [] [a0, a1, a2]
    else
      pure Value.nil
  )

def fn_271 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_271_m0 call env args
  | _ => .error (.arity "clojure.core/check-cyclic-dependency" args.length)

def fn_273_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let _ ← (do
      let t ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*out*"))
      Clj.jvirt call t "java.io.Writer" "flush()" [])
    pure Value.nil

def fn_273 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_273_m0 call env args
  | _ => .error (.arity "clojure.core/flush" args.length)

def fn_268_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_268 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_268_m0 call env args
  | _ => .error (.arity "clojure.core/root-resource" args.length)

def fn_283_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_270 call [] [a0])
    if truthy t then
      do
        let t ← (pure x0)
        let a0 ← (pure x1)
        let a1 ← (pure x2)
        Clj.jvirt call t "java.lang.String" "substring(int,int)" [a0, a1]
    else
      do
        let t ← (do
          let t ← (pure x0)
          let a0 ← (pure x1)
          let a1 ← (pure x2)
          Clj.jvirt call t "java.lang.CharSequence" "subSequence(int,int)" [a0, a1])
        Clj.jvirt call t "java.lang.Object" "toString()" []
  )

def fn_283_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x3)
    fn_270 call [] [a0])
    if truthy t then
      do
        let t ← (pure x3)
        let a0 ← (pure x4)
        Clj.jvirt call t "java.lang.String" "substring(int)" [a0]
    else
      do
        let t ← (do
          let t ← (pure x3)
          let a0 ← (pure x4)
          let a1 ← (do
            let t ← (pure x3)
            Clj.jvirt call t "java.lang.CharSequence" "length()" [])
          Clj.jvirt call t "java.lang.CharSequence" "subSequence(int,int)" [a0, a1])
        Clj.jvirt call t "java.lang.Object" "toString()" []
  )

def fn_283 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_283_m0 call env args
  | 2 => fn_283_m1 call env args
  | _ => .error (.arity "clojure.core/subs" args.length)

def fn_278_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure x0)
      fn_268 call [] [a0])
    do
      let a0 ← (pure x1)
      let a1 ← (pure (Value.long 0))
      let a2 ← (do
        let t ← (pure x1)
        let a0 ← (pure (Value.str "/"))
        Clj.jvirt call t "java.lang.String" "lastIndexOf(java.lang.String)" [a0])
      fn_283 call [] [a0, a1, a2]

def fn_278 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_278_m0 call env args
  | _ => .error (.arity "clojure.core/root-directory" args.length)

def fn_254_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_254 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_254_m0 call env args
    else .error (.arity "clojure.core/load" args.length)

def fn_232_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let _ ← (do
      let a0 ← (do
        let a0 ← (pure x0)
        fn_268 call [] [a0])
      fn_254 call [] [a0])
    let _ ← (do
      let a0 ← (do
        let x3 ← (pure x1)
        (do
          let t ← (pure x3)
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x0)
                fn_183 call [] [a0])
              fn_203 call [] [a0]
          else
            pure x3
        ))
      let a1 ← (pure (Value.str "namespace '%s' not found after loading '%s'"))
      let a2 ← (pure x0)
      let a3 ← (do
        let a0 ← (pure x0)
        fn_268 call [] [a0])
      fn_207 call [] [a0, a1, a2, a3])
    (do
      let t ← (pure x2)
      if truthy t then
        do
          let a0 ← (pure (Value.closure 233 [x0]))
          Clj.txRunV a0
      else
        pure Value.nil
    )

def fn_232 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_232_m0 call env args
  | _ => .error (.arity "clojure.core/load-one" args.length)

def fn_231_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  Clj.tryV
    (
      do
        let _ ← (do
          let a0 ← (pure c0)
          let a1 ← (pure c1)
          let a2 ← (pure c2)
          fn_232 call [] [a0, a1, a2])
        do
          let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*loaded-libs*"))
          Clj.derefM call a0
    )
    []
    (some (
      do
        fn_238 call [] []
    ))

def fn_231 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_231_m0 call env args
  | _ => .error (.arity "clojure.core$load_all$fn$fn" args.length)

def fn_269_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentTreeSet/create")

def fn_269 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_269_m0 call env args
    else .error (.arity "clojure.core/sorted-set" args.length)

def fn_229_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  do
    let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*loaded-libs*"))
    let a1 ← (pure (Value.closure 230 []))
    let a2 ← (do
      do
        let _ ← (do
          let a0 ← (do
            let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*loaded-libs*")]))
            let a1 ← (do
              let a0 ← (do
                fn_269 call [] [])
              Clj.refV a0)
            fn_226 call [] [a0, a1])
          fn_241 call [] [a0])
        do
          fn_231 call [c0, c1, c2] [])
    Clj.commuteV call a0 a1 [a2]

def fn_229 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_229_m0 call env args
  | _ => .error (.arity "clojure.core$load_all$fn" args.length)

def fn_228_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 229 [x0, x1, x2]))
    Clj.txRunV a0

def fn_228 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_228_m0 call env args
  | _ => .error (.arity "clojure.core/load-all" args.length)

def fn_242_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  do
    let x2 ← (do
      let x3 ← (do
        let a0 ← (pure x0)
        fn_183 call [] [a0])
      (do
        let t ← (pure x3)
        if truthy t then
          pure x3
        else
          do
            let x ← (do
              let a0 ← (do
                let a0 ← (pure (Value.str "No namespace: "))
                let a1 ← (pure x0)
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              pure (Clj.exceptionV "java.lang.Exception" a0))
            Clj.throwV x
      ))
    let x4 ← (do
      let a0 ← (pure (Value.closure 226 []))
      let a1 ← (pure x1)
      let a1r ← Clj.realizeColl call a1
      Clj.applyV call a0 [] a1r)
    let x5 ← (do
      let a0 ← (pure x2)
      fn_145 call [] [a0])
    let x6 ← (do
      let x7 ← (do
        let t ← (pure x4)
        liftRun (Clj.getV t (.kw "rename")))
      (do
        let t ← (pure x7)
        if truthy t then
          pure x7
        else
          pure (Value.mapv [])
      ))
    let x8 ← (do
      let a0 ← (do
        let t ← (pure x4)
        liftRun (Clj.getV t (.kw "exclude")))
      let a0r ← Clj.realize call a0
      liftRun (Clj.setV a0r))
    let x9 ← ((do
      let t ← (do
      let a0 ← (pure (Value.kw "all"))
      let a1 ← (do
        let t ← (pure x4)
        liftRun (Clj.getV t (.kw "refer")))
      Clj.equivM call a0 a1)
      if truthy t then
        do
          let a0 ← (pure x5)
          let a0r ← Clj.realize call a0
          liftRun (Clj.keysV a0r)
      else
        do
          let x10 ← (do
            let t ← (pure x4)
            liftRun (Clj.getV t (.kw "refer")))
          (do
            let t ← (pure x10)
            if truthy t then
              pure x10
            else
              do
                let x11 ← (do
                  let t ← (pure x4)
                  liftRun (Clj.getV t (.kw "only")))
                (do
                  let t ← (pure x11)
                  if truthy t then
                    pure x11
                  else
                    do
                      let a0 ← (pure x5)
                      let a0r ← Clj.realize call a0
                      liftRun (Clj.keysV a0r)
                )
          )
    ))
    do
      let _ ← ((do
        let t ← (do
        let x12 ← (pure x9)
        (do
          let t ← (pure x12)
          if truthy t then
            do
              let a0 ← (do
                let x ← (pure x9)
                let b ← Clj.instanceOfM call "clojure.lang.Sequential" x
                pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.Sequential"))))
              fn_203 call [] [a0]
          else
            pure x12
        ))
        if truthy t then
          do
            let x ← (do
              let a0 ← (pure (Value.str ":only/:refer value must be a sequential collection of symbols"))
              pure (Clj.exceptionV "java.lang.Exception" a0))
            Clj.throwV x
        else
          pure Value.nil
      ))
      do
        let x13 ← (do
          let a0 ← (pure x9)
          Clj.seqM call a0)
        let x14 ← (pure Value.nil)
        let x15 ← (pure (Value.long 0))
        let x16 ← (pure (Value.long 0))
        let rec loop_242_6 (fuel : Nat) (x13 : Value) (x14 : Value) (x15 : Value) (x16 : Value) : M Value :=
          match fuel with
          | 0 => .error .fuel
          | nfuel + 1 =>
              (do
                let t ← (do
                let a0 ← (pure x16)
                let a1 ← (pure x15)
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.lt a0r a1r))
                if truthy t then
                  do
                    let x17 ← (do
                      let t ← (pure x14)
                      let a0 ← (pure x16)
                      Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                    do
                      let _ ← ((do
                        let t ← (do
                        let f ← (pure x8)
                        let a0 ← (pure x17)
                        call f [a0])
                        if truthy t then
                          pure Value.nil
                        else
                          do
                            let x18 ← (do
                              let f ← (pure x5)
                              let a0 ← (pure x17)
                              call f [a0])
                            do
                              let _ ← ((do
                                let t ← (pure x18)
                                if truthy t then
                                  pure Value.nil
                                else
                                  do
                                    let x ← (liftRun (Clj.externalV "unmodeled new java.lang.IllegalAccessError"))
                                    Clj.throwV x
                              ))
                              do
                                let t ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*ns*"))
                                let a0 ← (do
                                  let x19 ← (do
                                    let f ← (pure x6)
                                    let a0 ← (pure x17)
                                    call f [a0])
                                  (do
                                    let t ← (pure x19)
                                    if truthy t then
                                      pure x19
                                    else
                                      pure x17
                                  ))
                                let a1 ← (pure x18)
                                Clj.jvirt call t "clojure.lang.Namespace" "refer(clojure.lang.Symbol,clojure.lang.Var)" [a0, a1]
                      ))
                      do
                        let a0 ← (pure x13)
                        let a1 ← (pure x14)
                        let a2 ← (pure x15)
                        let a3 ← (do
                          let a0 ← (pure x16)
                          let a0r ← Clj.realize call a0
                          liftRun (Clj.uncheckedIncV a0r))
                        loop_242_6 nfuel a0 a1 a2 a3
                else
                  do
                    let x20 ← (do
                      let a0 ← (pure x13)
                      Clj.seqM call a0)
                    (do
                      let t ← (pure x20)
                      if truthy t then
                        do
                          let x21 ← (pure x20)
                          (do
                            let t ← (do
                            let a0 ← (pure x21)
                            fn_130 call [] [a0])
                            if truthy t then
                              do
                                let x22 ← (do
                                  let a0 ← (pure x21)
                                  fn_128 call [] [a0])
                                do
                                  let a0 ← (do
                                    let a0 ← (pure x21)
                                    fn_187 call [] [a0])
                                  let a1 ← (pure x22)
                                  let a2 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure x22)
                                      Clj.countM call a0)
                                    let a0r ← Clj.realize call a0
                                    liftRun (Clj.intCastV a0r))
                                  let a3 ← (do
                                    let a0 ← (pure (Value.long 0))
                                    let a0r ← Clj.realize call a0
                                    liftRun (Clj.intCastV a0r))
                                  loop_242_6 nfuel a0 a1 a2 a3
                            else
                              do
                                let x23 ← (do
                                  let a0 ← (pure x21)
                                  Clj.firstM call a0)
                                do
                                  let _ ← ((do
                                    let t ← (do
                                    let f ← (pure x8)
                                    let a0 ← (pure x23)
                                    call f [a0])
                                    if truthy t then
                                      pure Value.nil
                                    else
                                      do
                                        let x24 ← (do
                                          let f ← (pure x5)
                                          let a0 ← (pure x23)
                                          call f [a0])
                                        do
                                          let _ ← ((do
                                            let t ← (pure x24)
                                            if truthy t then
                                              pure Value.nil
                                            else
                                              do
                                                let x ← (liftRun (Clj.externalV "unmodeled new java.lang.IllegalAccessError"))
                                                Clj.throwV x
                                          ))
                                          do
                                            let t ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*ns*"))
                                            let a0 ← (do
                                              let x25 ← (do
                                                let f ← (pure x6)
                                                let a0 ← (pure x23)
                                                call f [a0])
                                              (do
                                                let t ← (pure x25)
                                                if truthy t then
                                                  pure x25
                                                else
                                                  pure x23
                                              ))
                                            let a1 ← (pure x24)
                                            Clj.jvirt call t "clojure.lang.Namespace" "refer(clojure.lang.Symbol,clojure.lang.Var)" [a0, a1]
                                  ))
                                  do
                                    let a0 ← (do
                                      let a0 ← (pure x21)
                                      Clj.nextM call a0)
                                    let a1 ← (pure Value.nil)
                                    let a2 ← (pure (Value.long 0))
                                    let a3 ← (pure (Value.long 0))
                                    loop_242_6 nfuel a0 a1 a2 a3
                          )
                      else
                        pure Value.nil
                    )
              )
        loop_242_6 1000000 x13 x14 x15 x16

def fn_242 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 1 then fn_242_m0 call env args
    else .error (.arity "clojure.core/refer" args.length)

def fn_248_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let a0 ← (pure c1)
    let a1 ← (pure x2)
    let a2 ← (pure x3)
    Clj.reduceM call a0 a1 a2

def fn_248_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    let a0 ← (pure x4)
    call f [a0]

def fn_248_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  do
    let f ← (pure c0)
    call f []

def fn_248 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_248_m0 call env args
  | 1 => fn_248_m1 call env args
  | 0 => fn_248_m2 call env args
  | _ => .error (.arity "clojure.core$cat$fn" args.length)

def fn_280_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.Reduced")

def fn_280 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_280_m0 call env args
  | _ => .error (.arity "clojure.core/reduced" args.length)

def fn_277_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_280 call [] [a0]
      else
        pure x3
    )

def fn_277 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_277_m0 call env args
  | _ => .error (.arity "clojure.core$preserving_reduced$fn" args.length)

def fn_276_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure (Value.closure 277 [x0])

def fn_276 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_276_m0 call env args
  | _ => .error (.arity "clojure.core/preserving-reduced" args.length)

def fn_247_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure x0)
      fn_276 call [] [a0])
    pure (Value.closure 248 [x0, x1])

def fn_247 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_247_m0 call env args
  | _ => .error (.arity "clojure.core/cat" args.length)

def fn_279_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_279 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_279_m0 call env args
  | _ => .error (.arity "clojure.core/pr-on" args.length)

def fn_275_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_275_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*out*"))
    fn_279 call [] [a0, a1]

def fn_275_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_275 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_275_m1 call env args
  | 0 => fn_275_m2 call env args
  | _ => if args.length ≥ 1 then fn_275_m0 call env args
    else .error (.arity "clojure.core/pr" args.length)

def fn_284_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  let x15 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x13)
      Clj.fieldM t "f")
    do
      let f ← (pure x0)
      let a0 ← (pure x14)
      let a1 ← (pure x15)
      call f [a0, a1]

def fn_284 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_284_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional.apply" args.length)

def fn_285_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  let x3 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x1)
      Clj.fieldM t "f")
    do
      let f ← (pure x0)
      let a0 ← (pure x2)
      let a1 ← (pure x3)
      call f [a0, a1]

def fn_285 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_285_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional.test" args.length)

def fn_286_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x4)
      Clj.fieldM t "f")
    do
      let f ← (pure x0)
      let a0 ← (pure x5)
      call f [a0]

def fn_286 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_286_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional.accept" args.length)

def fn_287_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  let x12 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x11)
      Clj.fieldM t "f")
    do
      let f ← (pure x0)
      let a0 ← (pure x12)
      call f [a0]

def fn_287 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_287_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional.apply" args.length)

def fn_288_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let x10 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x9)
      Clj.fieldM t "f")
    do
      let a0 ← (do
        let f ← (pure x0)
        let a0 ← (pure x10)
        call f [a0])
      let a0r ← Clj.realize call a0
      liftRun (Clj.booleanCastV a0r)

def fn_288 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_288_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional.test" args.length)

def fn_289_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x6)
      Clj.fieldM t "f")
    do
      let f ← (pure x0)
      call f []

def fn_289 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_289_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional.get" args.length)

def fn_290_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  let x8 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x7)
      Clj.fieldM t "f")
    do
      let f ← (pure x0)
      let a0 ← (pure x8)
      call f [a0]

def fn_290 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_290_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional.applyAsDouble" args.length)

def fn_291_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  let x17 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x16)
      Clj.fieldM t "f")
    do
      let f ← (pure x0)
      let a0 ← (pure x17)
      call f [a0]

def fn_291 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_291_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional.applyAsLong" args.length)

def fn_292_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x2)
      Clj.fieldM t "f")
    let x1 ← (do
      let t ← (pure x2)
      Clj.fieldM t "a")
    do
      let f ← (pure x0)
      let a0 ← (pure x3)
      let a1 ← (pure x1)
      call f [a0, a1]

def fn_292 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_292_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional1.apply" args.length)

def fn_293_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x3)
      Clj.fieldM t "f")
    let x1 ← (do
      let t ← (pure x3)
      Clj.fieldM t "a")
    let x2 ← (do
      let t ← (pure x3)
      Clj.fieldM t "b")
    do
      let f ← (pure x0)
      let a0 ← (pure x4)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      call f [a0, a1, a2]

def fn_293 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_293_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.Functional2.apply" args.length)

def fn_294_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x4)
      Clj.fieldM t "f")
    let x1 ← (do
      let t ← (pure x4)
      Clj.fieldM t "a")
    let x2 ← (do
      let t ← (pure x4)
      Clj.fieldM t "b")
    let x3 ← (do
      let t ← (pure x4)
      Clj.fieldM t "more")
    do
      let a0 ← (pure x0)
      let a1 ← (pure x5)
      let a2 ← (pure x1)
      let a3 ← (pure x2)
      let a4 ← (pure x3)
      let a4r ← Clj.realizeColl call a4
      Clj.applyV call a0 [a1, a2, a3] a4r

def fn_294 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_294_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core.FunctionalN.apply" args.length)

def fn_295_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
        fn_131 call [] [a0])
      let a2 ← (pure x4)
      let a3 ← (pure x1)
      fn_151 call [] [a0, a1, a2, a3]

def fn_295 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_295_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.reduce" args.length)

def fn_296_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_296 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_296_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.iterator" args.length)

def fn_297_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.util.Date" "getTime()" []

def fn_297 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_297_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_298_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.time.Instant" "toEpochMilli()" []

def fn_298 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_298_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_299_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_299 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_299_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_301_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_301 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_301_m0 call env args
  | _ => .error (.arity "clojure.core$fn$fn" args.length)

def fn_300_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 301 [x4]))
    let a1 ← (pure x5)
    let a2 ← (pure x3)
    Clj.reduceM call a0 a1 a2

def fn_300 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_300_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_302_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  let x10 := args.getD 2 Value.nil
  do
    let t ← (pure x8)
    let a0 ← (pure x9)
    let a1 ← (pure x10)
    Clj.jvirt call t "clojure.lang.IKVReduce" "kvreduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_302 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_302_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_303_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_303_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let f ← (pure x4)
    call f []

def fn_303 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_303_m0 call env args
  | 2 => fn_303_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_304_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  let x6 := args.getD 1 Value.nil
  let x7 := args.getD 2 Value.nil
  do
    let a0 ← (pure x5)
    let a1 ← (pure x6)
    let a2 ← (pure x7)
    fn_127 call [] [a0, a1, a2]

def fn_304_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  do
    let a0 ← (pure x8)
    let a1 ← (pure x9)
    fn_127 call [] [a0, a1]

def fn_304 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_304_m0 call env args
  | 2 => fn_304_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_305_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let x12 := args.getD 2 Value.nil
  do
    let a0 ← (pure x10)
    let a1 ← (pure x11)
    let a2 ← (pure x12)
    fn_126 call [] [a0, a1, a2]

def fn_305_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  let x14 := args.getD 1 Value.nil
  do
    let a0 ← (pure x13)
    let a1 ← (pure x14)
    fn_126 call [] [a0, a1]

def fn_305 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_305_m0 call env args
  | 2 => fn_305_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_306_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x15 := args.getD 0 Value.nil
  let x16 := args.getD 1 Value.nil
  let x17 := args.getD 2 Value.nil
  do
    let a0 ← (pure x15)
    let a1 ← (pure x16)
    let a2 ← (pure x17)
    fn_126 call [] [a0, a1, a2]

def fn_306_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x18 := args.getD 0 Value.nil
  let x19 := args.getD 1 Value.nil
  do
    let a0 ← (pure x18)
    let a1 ← (pure x19)
    fn_126 call [] [a0, a1]

def fn_306 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_306_m0 call env args
  | 2 => fn_306_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_307_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x20 := args.getD 0 Value.nil
  let x21 := args.getD 1 Value.nil
  let x22 := args.getD 2 Value.nil
  do
    let t ← (pure x20)
    let a0 ← (pure x21)
    let a1 ← (pure x22)
    Clj.jvirt call t "clojure.lang.IReduceInit" "reduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_307_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x23 := args.getD 0 Value.nil
  let x24 := args.getD 1 Value.nil
  do
    let t ← (pure x23)
    let a0 ← (pure x24)
    Clj.jvirt call t "clojure.lang.IReduce" "reduce(clojure.lang.IFn)" [a0]

def fn_307 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_307_m0 call env args
  | 2 => fn_307_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_308_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x25 := args.getD 0 Value.nil
  let x26 := args.getD 1 Value.nil
  let x27 := args.getD 2 Value.nil
  do
    let a0 ← (pure x25)
    let a1 ← (pure x26)
    let a2 ← (pure x27)
    fn_127 call [] [a0, a1, a2]

def fn_308_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x28 := args.getD 0 Value.nil
  let x29 := args.getD 1 Value.nil
  do
    let a0 ← (pure x28)
    let a1 ← (pure x29)
    fn_127 call [] [a0, a1]

def fn_308 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_308_m0 call env args
  | 2 => fn_308_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_309_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x30 := args.getD 0 Value.nil
  let x31 := args.getD 1 Value.nil
  let x32 := args.getD 2 Value.nil
  do
    let a0 ← (pure x30)
    let a1 ← (pure x31)
    let a2 ← (pure x32)
    fn_127 call [] [a0, a1, a2]

def fn_309_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x33 := args.getD 0 Value.nil
  let x34 := args.getD 1 Value.nil
  do
    let a0 ← (pure x33)
    let a1 ← (pure x34)
    fn_127 call [] [a0, a1]

def fn_309 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_309_m0 call env args
  | 2 => fn_309_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_310_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x35 := args.getD 0 Value.nil
  let x36 := args.getD 1 Value.nil
  let x37 := args.getD 2 Value.nil
  do
    let a0 ← (pure x35)
    let a1 ← (pure x36)
    let a2 ← (pure x37)
    fn_126 call [] [a0, a1, a2]

def fn_310_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x38 := args.getD 0 Value.nil
  let x39 := args.getD 1 Value.nil
  do
    let a0 ← (pure x38)
    let a1 ← (pure x39)
    fn_126 call [] [a0, a1]

def fn_310 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_310_m0 call env args
  | 2 => fn_310_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_311_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x40 := args.getD 0 Value.nil
  let x41 := args.getD 1 Value.nil
  let x42 := args.getD 2 Value.nil
  do
    let a0 ← (pure x40)
    let a1 ← (pure x41)
    let a2 ← (pure x42)
    fn_127 call [] [a0, a1, a2]

def fn_311_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x43 := args.getD 0 Value.nil
  let x44 := args.getD 1 Value.nil
  do
    let a0 ← (pure x43)
    let a1 ← (pure x44)
    fn_127 call [] [a0, a1]

def fn_311 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_311_m0 call env args
  | 2 => fn_311_m1 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_312_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_312 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_312_m0 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_313_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  let rec fn_313_m0_loop (fuel : Nat) (x3 : Value) (x4 : Value) (x5 : Value) : M Value :=
    match fuel with
    | 0 => .error .fuel
    | nfuel + 1 =>
        do
          let x6 ← (do
            let a0 ← (pure x3)
            Clj.seqM call a0)
          (do
            let t ← (pure x6)
            if truthy t then
              do
                let x7 ← (pure x6)
                (do
                  let t ← (do
                  let a0 ← (pure x7)
                  fn_130 call [] [a0])
                  if truthy t then
                    do
                      let x8 ← (do
                        let t ← (do
                          let a0 ← (pure x7)
                          fn_128 call [] [a0])
                        let a0 ← (pure x4)
                        let a1 ← (pure x5)
                        Clj.jvirt call t "clojure.lang.IChunk" "reduce(clojure.lang.IFn,java.lang.Object)" [a0, a1])
                      (do
                        let t ← (do
                        let a0 ← (pure x8)
                        let a0r ← Clj.realize call a0
                        liftRun (Clj.isReducedV a0r))
                        if truthy t then
                          do
                            let a0 ← (pure x8)
                            Clj.derefM call a0
                        else
                          do
                            let a0 ← (do
                              let a0 ← (pure x7)
                              fn_129 call [] [a0])
                            let a1 ← (pure x4)
                            let a2 ← (pure x8)
                            fn_313_m0_loop nfuel a0 a1 a2
                      )
                  else
                    do
                      let a0 ← (pure x7)
                      let a1 ← (pure x4)
                      let a2 ← (pure x5)
                      fn_125 call [] [a0, a1, a2]
                )
            else
              pure x5
          )
  fn_313_m0_loop 1000000 x3 x4 x5

def fn_313 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_313_m0 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_314_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  let x10 := args.getD 1 Value.nil
  let x11 := args.getD 2 Value.nil
  do
    let x12 ← (do
      let t ← (pure x9)
      Clj.fieldM t "s")
    let x13 ← (do
      let t ← (pure x12)
      Clj.jvirt call t "java.lang.CharSequence" "length()" [])
    do
      let x14 ← (do
        let a0 ← (do
          let t ← (pure x9)
          Clj.fieldM t "i")
        let a0r ← Clj.realize call a0
        liftRun (Clj.longCastV a0r))
      let x15 ← (pure x11)
      let rec loop_314_7 (fuel : Nat) (x14 : Value) (x15 : Value) : M Value :=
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
                  let x16 ← (do
                    let f ← (pure x10)
                    let a0 ← (pure x15)
                    let a1 ← (do
                      let t ← (pure x12)
                      let a0 ← (pure x14)
                      Clj.jvirt call t "java.lang.CharSequence" "charAt(int)" [a0])
                    call f [a0, a1])
                  (do
                    let t ← (do
                    let a0 ← (pure x16)
                    let a0r ← Clj.realize call a0
                    liftRun (Clj.isReducedV a0r))
                    if truthy t then
                      do
                        let a0 ← (pure x16)
                        Clj.derefM call a0
                    else
                      do
                        let a0 ← (do
                          let a0 ← (pure x14)
                          let a0r ← Clj.realize call a0
                          liftRun (Clj.inc a0r))
                        let a1 ← (pure x16)
                        loop_314_7 nfuel a0 a1
                  )
              else
                pure x15
            )
      loop_314_7 1000000 x14 x15

def fn_314 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_314_m0 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_315_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x17 := args.getD 0 Value.nil
  let x18 := args.getD 1 Value.nil
  let x19 := args.getD 2 Value.nil
  do
    let x20 ← (do
      let _ ← (pure x17)
      liftRun (Clj.externalV "unmodeled static call: clojure.lang.Util/classOf"))
    let x21 ← (pure x17)
    let x22 ← (pure x18)
    let x23 ← (pure x19)
    let rec loop_315_8 (fuel : Nat) (x20 : Value) (x21 : Value) (x22 : Value) (x23 : Value) : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          do
            let x24 ← (do
              let a0 ← (pure x21)
              Clj.seqM call a0)
            (do
              let t ← (pure x24)
              if truthy t then
                do
                  let x25 ← (pure x24)
                  (do
                    let t ← (do
                    let a0 ← (do
                      let _ ← (pure x25)
                      liftRun (Clj.externalV "unmodeled static call: clojure.lang.Util/classOf"))
                    let a1 ← (pure x20)
                    (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
                    if truthy t then
                      do
                        let x26 ← (do
                          let f ← (pure x22)
                          let a0 ← (pure x23)
                          let a1 ← (do
                            let a0 ← (pure x25)
                            Clj.firstM call a0)
                          call f [a0, a1])
                        (do
                          let t ← (do
                          let a0 ← (pure x26)
                          let a0r ← Clj.realize call a0
                          liftRun (Clj.isReducedV a0r))
                          if truthy t then
                            do
                              let a0 ← (pure x26)
                              Clj.derefM call a0
                          else
                            do
                              let a0 ← (pure x20)
                              let a1 ← (do
                                let a0 ← (pure x25)
                                Clj.nextM call a0)
                              let a2 ← (pure x22)
                              let a3 ← (pure x26)
                              loop_315_8 nfuel a0 a1 a2 a3
                        )
                    else
                      do
                        let a0 ← (pure x25)
                        let a1 ← (pure x22)
                        let a2 ← (pure x23)
                        fn_125 call [] [a0, a1, a2]
                  )
              else
                pure x23
            )
    loop_315_8 1000000 x20 x21 x22 x23

def fn_315 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_315_m0 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_316_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure Value.nil

def fn_316 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_316_m0 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_317_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure x1

def fn_317 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_317_m0 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_318_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_318 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_318_m0 call env args
  | _ => .error (.arity "clojure.core.protocols$fn" args.length)

def fn_319_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled call: clojure.core/Throwable->map")

def fn_319 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_319_m0 call env args
  | _ => .error (.arity "clojure.datafy$fn" args.length)

def fn_320_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure x1)
        Clj.derefM call a0)
      pure (Value.vec [a0]))
    let a1 ← (do
      let _ ← (pure x1)
      liftRun (Clj.externalV "unmodeled static call: clojure.lang.RT/meta"))
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.withMetaV a0r a1r)

def fn_320 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_320_m0 call env args
  | _ => .error (.arity "clojure.datafy$fn" args.length)

def fn_321_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.kw "name"))
      let a1 ← (do
        let t ← (pure x2)
        Clj.jvirt call t "clojure.lang.Namespace" "getName()" [])
      let a2 ← (pure (Value.kw "publics"))
      let a3 ← (do
        let a0 ← (do
          let a0 ← (pure x2)
          fn_145 call [] [a0])
        fn_153 call [] [a0])
      let a4 ← (pure (Value.kw "imports"))
      let a5 ← (do
        let a0 ← (do
          let a0 ← (pure x2)
          fn_142 call [] [a0])
        fn_153 call [] [a0])
      let a6 ← (pure (Value.kw "interns"))
      let a7 ← (do
        let a0 ← (do
          let a0 ← (pure x2)
          fn_143 call [] [a0])
        fn_153 call [] [a0])
      pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5), (a6, a7)]))
    let a1 ← (do
      let _ ← (pure x2)
      liftRun (Clj.externalV "unmodeled static call: clojure.lang.RT/meta"))
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.withMetaV a0r a1r)

def fn_321 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_321_m0 call env args
  | _ => .error (.arity "clojure.datafy$fn" args.length)

def fn_322_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let x4 ← (do
      let f ← (do
        let a0 ← (pure (Value.sym "clojure.reflect/reflect"))
        fn_148 call [] [a0])
      let a0 ← (pure x3)
      call f [a0])
    let x5 ← ((do
      let t ← (do
      let x ← (pure x4)
      let b ← Clj.instanceOfM call "clojure.lang.ISeq" x
      pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.ISeq"))))
      if truthy t then
        (do
          let t ← (do
          let a0 ← (pure x4)
          Clj.nextM call a0)
          if truthy t then
            do
              let _ ← (do
                let a0 ← (pure x4)
                fn_150 call [] [a0])
              liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentArrayMap/createAsIfByAssoc")
          else
            (do
              let t ← (do
              let a0 ← (pure x4)
              Clj.seqM call a0)
              if truthy t then
                do
                  let a0 ← (pure x4)
                  Clj.firstM call a0
              else
                pure (Value.mapv [])
            )
        )
      else
        pure x4
    ))
    let x6 ← (pure x5)
    let x7 ← (do
      let a0 ← (pure x5)
      let a1 ← (pure (Value.kw "members"))
      Clj.getM call a0 a1)
    do
      let a0 ← (pure x6)
      let a1 ← (pure (Value.kw "name"))
      let a2 ← (do
        let a0 ← (do
          let t ← (pure x3)
          Clj.jvirt call t "java.lang.Class" "getName()" [])
        fn_149 call [] [a0])
      let a3 ← (pure (Value.kw "members"))
      let a4 ← (do
        let a0 ← (do
          let a0 ← (pure (Value.kw "name"))
          let a1 ← (pure x7)
          fn_137 call [] [a0, a1])
        fn_153 call [] [a0])
      liftRun ([(a1, a2), (a3, a4)].foldlM (fun m (k, v) => Clj.assocV m k v) a0)

def fn_322 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_322_m0 call env args
  | _ => .error (.arity "clojure.datafy$fn" args.length)

def fn_323_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 365 []))
    let a1 ← (pure x0)
    let a1r ← Clj.realizeColl call a1
    Clj.mapvV call a0 a1r

def fn_323 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_323_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core$fn" args.length)

def fn_324_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  liftRun (Clj.externalV "unmodeled new clojure.lang.MapEntry")

def fn_324 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_324_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core$fn" args.length)

def fn_325_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.kw "from"))
    let a1 ← (do
      let a0 ← (do
        let t ← (pure x2)
        Clj.jvirt call t "io.lacuna.bifurcan.IEdge" "from()" [])
      call (Value.closure 365 []) [a0])
    let a2 ← (pure (Value.kw "to"))
    let a3 ← (do
      let a0 ← (do
        let t ← (pure x2)
        Clj.jvirt call t "io.lacuna.bifurcan.IEdge" "to()" [])
      call (Value.closure 365 []) [a0])
    let a4 ← (pure (Value.kw "value"))
    let a5 ← (do
      let a0 ← (do
        let t ← (pure x2)
        Clj.jvirt call t "io.lacuna.bifurcan.IEdge" "value()" [])
      call (Value.closure 365 []) [a0])
    pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5)])

def fn_325 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_325_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core$fn" args.length)

def fn_326_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let x4 ← (do
      let t ← (pure x3)
      Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "iterator()" [])
    do
      let x5 ← (do
        let a0 ← (pure (Value.mapv []))
        let a0r ← Clj.realize call a0
        liftRun (Clj.transientV a0r))
      let rec loop_326_9 (fuel : Nat) (x5 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            (do
              let t ← (do
              let t ← (pure x4)
              (Clj.iterHasNextV call) t)
              if truthy t then
                do
                  let x6 ← (do
                    let t ← (pure x4)
                    (Clj.iterNextV call) t)
                  do
                    let a0 ← (do
                      let a0 ← (pure x5)
                      let a1 ← (do
                        let a0 ← (do
                          let t ← (pure x6)
                          Clj.jvirt call t "io.lacuna.bifurcan.IEntry" "key()" [])
                        call (Value.closure 365 []) [a0])
                      let a2 ← (do
                        let a0 ← (do
                          let t ← (pure x6)
                          Clj.jvirt call t "io.lacuna.bifurcan.IEntry" "value()" [])
                        call (Value.closure 365 []) [a0])
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      let a2r ← Clj.realize call a2
                      liftRun (Clj.assocV a0r a1r a2r))
                    loop_326_9 nfuel a0
              else
                do
                  let a0 ← (pure x5)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.persistentV a0r)
            )
      loop_326_9 1000000 x5

def fn_326 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_326_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core$fn" args.length)

def fn_327_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  do
    let x8 ← (do
      let t ← (pure x7)
      Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "iterator()" [])
    do
      let x9 ← (do
        let a0 ← (pure (Value.setv []))
        let a0r ← Clj.realize call a0
        liftRun (Clj.transientV a0r))
      let rec loop_327_10 (fuel : Nat) (x9 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            (do
              let t ← (do
              let t ← (pure x8)
              (Clj.iterHasNextV call) t)
              if truthy t then
                do
                  let a0 ← (do
                    let a0 ← (pure x9)
                    let a1 ← (do
                      let a0 ← (do
                        let t ← (pure x8)
                        (Clj.iterNextV call) t)
                      call (Value.closure 365 []) [a0])
                    let a0r ← Clj.realize call a0
                    let a1r ← Clj.realize call a1
                    liftRun (Clj.conjV a0r a1r))
                  loop_327_10 nfuel a0
              else
                do
                  let a0 ← (pure x9)
                  let a0r ← Clj.realize call a0
                  liftRun (Clj.persistentV a0r)
            )
      loop_327_10 1000000 x9

def fn_327 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_327_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core$fn" args.length)

def fn_329_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  let c10 := env.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x11)
      call (Value.closure 365 []) [a0])
    let a1 ← (do
      let a0 ← (do
        let t ← (pure c10)
        let a0 ← (pure x11)
        Clj.jvirt call t "io.lacuna.bifurcan.IGraph" "out(java.lang.Object)" [a0])
      call (Value.closure 365 []) [a0])
    pure (Value.vec [a0, a1])

def fn_329 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_329_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core$fn$fn" args.length)

def fn_328_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.mapv []))
    let a1 ← (liftRun (Clj.externalV "unmodeled call: clojure.core.reducers/map"))
    fn_139 call [] [a0, a1]

def fn_328 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_328_m0 call env args
  | _ => .error (.arity "bifurcan_clj.core$fn" args.length)

def fn_330_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure x0

def fn_330 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_330_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_331_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x1)
      fn_141 call [] [a0])
    let a1 ← (do
      let a0 ← (pure x1)
      fn_152 call [] [a0])
    call (Value.closure 1000219 []) [a0, a1]

def fn_331 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_331_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_332_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let x3 ← (pure x2)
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
    do
      let a0 ← (pure x4)
      let a1 ← (pure x5)
      call (Value.closure 1000219 []) [a0, a1]

def fn_332 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_332_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_333_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  call (Value.closure 113 []) []

def fn_333 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_333_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_334_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    call (Value.closure 1001460 []) []

def fn_334 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_334_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_335_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let a0 ← (call (Value.closure 113 []) [])
    let a1 ← (pure x2)
    fn_114 call [] [a0, a1]

def fn_335 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_335_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_336_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let a0 ← (do
      call (Value.closure 1001460 []) [])
    let a1 ← (pure x3)
    fn_114 call [] [a0, a1]

def fn_336 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_336_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_337_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (call (Value.closure 113 []) [])
    let a1 ← (pure x4)
    fn_114 call [] [a0, a1]

def fn_337 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_337_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_338_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let a0 ← (do
      call (Value.closure 1001460 []) [])
    let a1 ← (pure x5)
    fn_114 call [] [a0, a1]

def fn_338 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_338_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_339_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let a0 ← (pure x6)
    call (Value.closure 1000678 []) [a0]

def fn_339 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_339_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_340_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  do
    let a0 ← (do
      call (Value.closure 1001460 []) [])
    let a1 ← (pure x7)
    fn_114 call [] [a0, a1]

def fn_340 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_340_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_341_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  do
    let a0 ← (pure x8)
    call (Value.closure 1000677 []) [a0]

def fn_341 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_341_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_342_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  do
    let a0 ← (do
      call (Value.closure 1001460 []) [])
    let a1 ← (pure x9)
    fn_114 call [] [a0, a1]

def fn_342 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_342_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_343_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  do
    let a0 ← (pure x10)
    call (Value.closure 1000675 []) [a0]

def fn_343 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_343_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_344_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let t ← (pure x11)
      Clj.jvirt call t "io.lacuna.bifurcan.IMap" "entries()" [])
    call (Value.closure 362 []) [a0]

def fn_344 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_344_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_345_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  do
    let a0 ← (pure x12)
    call (Value.closure 1000675 []) [a0]

def fn_345 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_345_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_346_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x13 := args.getD 0 Value.nil
  do
    let a0 ← (pure x13)
    call (Value.closure 1000942 []) [a0]

def fn_346 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_346_m0 call env args
  | _ => .error (.arity "bifurcan_clj.map$fn" args.length)

def fn_347_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  call (Value.closure 112 []) []

def fn_347 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_347_m0 call env args
  | _ => .error (.arity "bifurcan_clj.list$fn" args.length)

def fn_348_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let t ← (do
      let a0 ← (pure (Value.closure 111 []))
      let a1 ← (do
        let t ← (call (Value.closure 112 []) [])
        Clj.jvirt call t "io.lacuna.bifurcan.List" "linear()" [])
      let a2 ← (pure x1)
      Clj.reduceM call a0 a1 a2)
    Clj.jvirt call t "io.lacuna.bifurcan.List" "forked()" []

def fn_348 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_348_m0 call env args
  | _ => .error (.arity "bifurcan_clj.list$fn" args.length)

def fn_349_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let t ← (do
      let a0 ← (pure (Value.closure 111 []))
      let a1 ← (do
        let t ← (call (Value.closure 112 []) [])
        Clj.jvirt call t "io.lacuna.bifurcan.List" "linear()" [])
      let a2 ← (pure x2)
      Clj.reduceM call a0 a1 a2)
    Clj.jvirt call t "io.lacuna.bifurcan.List" "forked()" []

def fn_349 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_349_m0 call env args
  | _ => .error (.arity "bifurcan_clj.list$fn" args.length)

def fn_350_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let a0 ← (pure x3)
    call (Value.closure 1000563 []) [a0]

def fn_350 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_350_m0 call env args
  | _ => .error (.arity "bifurcan_clj.list$fn" args.length)

def fn_351_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (pure x4)
    call (Value.closure 1000564 []) [a0]

def fn_351 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_351_m0 call env args
  | _ => .error (.arity "bifurcan_clj.list$fn" args.length)

def fn_352_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let a0 ← (pure x5)
    call (Value.closure 1000562 []) [a0]

def fn_352 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_352_m0 call env args
  | _ => .error (.arity "bifurcan_clj.list$fn" args.length)

def fn_353_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  call (Value.closure 122 []) []

def fn_353 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_353_m0 call env args
  | _ => .error (.arity "bifurcan_clj.set$fn" args.length)

def fn_354_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let t ← (do
      let a0 ← (pure (Value.closure 120 []))
      let a1 ← (do
        let t ← (call (Value.closure 122 []) [])
        Clj.jvirt call t "io.lacuna.bifurcan.Set" "linear()" [])
      let a2 ← (pure x1)
      Clj.reduceM call a0 a1 a2)
    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "forked()" []

def fn_354 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_354_m0 call env args
  | _ => .error (.arity "bifurcan_clj.set$fn" args.length)

def fn_355_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  do
    let t ← (do
      let a0 ← (pure (Value.closure 120 []))
      let a1 ← (do
        let t ← (call (Value.closure 122 []) [])
        Clj.jvirt call t "io.lacuna.bifurcan.Set" "linear()" [])
      let a2 ← (pure x2)
      Clj.reduceM call a0 a1 a2)
    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "forked()" []

def fn_355 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_355_m0 call env args
  | _ => .error (.arity "bifurcan_clj.set$fn" args.length)

def fn_356_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let a0 ← (pure x3)
    call (Value.closure 1000849 []) [a0]

def fn_356 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_356_m0 call env args
  | _ => .error (.arity "bifurcan_clj.set$fn" args.length)

def fn_357_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (pure x4)
    call (Value.closure 1000848 []) [a0]

def fn_357 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_357_m0 call env args
  | _ => .error (.arity "bifurcan_clj.set$fn" args.length)

def fn_358_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let a0 ← (pure x5)
    call (Value.closure 1000849 []) [a0]

def fn_358 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_358_m0 call env args
  | _ => .error (.arity "bifurcan_clj.set$fn" args.length)

/-- `bifurcan-clj.list/from`: protocol `bifurcan-clj.list/From`'s method, dispatched on its first argument. -/
def fn_359 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "bifurcan-clj.list/From" "bifurcan_clj.list.From" "from" [("nil", Value.closure 347 []), ("clojure.lang.IReduceInit", Value.closure 348 []), ("clojure.lang.Seqable", Value.closure 349 []), ("java.lang.Iterable", Value.closure 350 []), ("java.util.Iterator", Value.closure 351 []), ("io.lacuna.bifurcan.IList", Value.closure 352 [])] args

/-- `bifurcan-clj.map/ ->entry`: protocol `bifurcan-clj.map/ToEntry`'s method, dispatched on its first argument. -/
def fn_360 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "bifurcan-clj.map/ToEntry" "bifurcan_clj.map.ToEntry" "__GT_entry" [("io.lacuna.bifurcan.IEntry", Value.closure 330 []), ("clojure.lang.MapEntry", Value.closure 331 []), ("clojure.lang.PersistentVector", Value.closure 332 [])] args

/-- `bifurcan-clj.map/from`: protocol `bifurcan-clj.map/From`'s method, dispatched on its first argument. -/
def fn_361 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "bifurcan-clj.map/From" "bifurcan_clj.map.From" "from" [("nil", Value.closure 333 []), ("clojure.lang.IReduceInit", Value.closure 335 []), ("clojure.lang.Seqable", Value.closure 337 []), ("io.lacuna.bifurcan.IList", Value.closure 339 []), ("java.util.Iterator", Value.closure 341 []), ("io.lacuna.bifurcan.IMap", Value.closure 343 []), ("io.lacuna.bifurcan.Map", Value.closure 345 [])] args

/-- `bifurcan-clj.map/sorted-map-from`: protocol `bifurcan-clj.map/From`'s method, dispatched on its first argument. -/
def fn_362 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "bifurcan-clj.map/From" "bifurcan_clj.map.From" "sorted_map_from" [("nil", Value.closure 334 []), ("clojure.lang.IReduceInit", Value.closure 336 []), ("clojure.lang.Seqable", Value.closure 338 []), ("io.lacuna.bifurcan.IList", Value.closure 340 []), ("java.util.Iterator", Value.closure 342 []), ("io.lacuna.bifurcan.IMap", Value.closure 344 []), ("io.lacuna.bifurcan.Map", Value.closure 346 [])] args

/-- `bifurcan-clj.set/from`: protocol `bifurcan-clj.set/From`'s method, dispatched on its first argument. -/
def fn_363 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "bifurcan-clj.set/From" "bifurcan_clj.set.From" "from" [("nil", Value.closure 353 []), ("clojure.lang.IReduceInit", Value.closure 354 []), ("clojure.lang.Seqable", Value.closure 355 []), ("java.lang.Iterable", Value.closure 356 []), ("java.util.Iterator", Value.closure 357 []), ("io.lacuna.bifurcan.IList", Value.closure 358 [])] args

/-- `clojure.core.protocols/coll-reduce`: protocol `clojure.core.protocols/CollReduce`'s method, dispatched on its first argument. -/
def fn_364 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core.protocols/CollReduce" "clojure.core.protocols.CollReduce" "coll_reduce" [("nil", Value.closure 303 []), ("java.lang.Object", Value.closure 304 []), ("clojure.lang.APersistentMap$KeySeq", Value.closure 305 []), ("java.lang.Iterable", Value.closure 306 []), ("clojure.lang.IReduceInit", Value.closure 307 []), ("clojure.lang.ASeq", Value.closure 308 []), ("clojure.lang.LazySeq", Value.closure 309 []), ("clojure.lang.APersistentMap$ValSeq", Value.closure 310 []), ("clojure.lang.PersistentVector", Value.closure 311 [])] args

/-- `clojure.core.protocols/datafy`: protocol `clojure.core.protocols/Datafiable`'s method, dispatched on its first argument. -/
def fn_365 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core.protocols/Datafiable" "clojure.core.protocols.Datafiable" "datafy" [("nil", Value.closure 316 []), ("java.lang.Object", Value.closure 317 []), ("java.lang.Throwable", Value.closure 319 []), ("clojure.lang.IRef", Value.closure 320 []), ("clojure.lang.Namespace", Value.closure 321 []), ("java.lang.Class", Value.closure 322 []), ("io.lacuna.bifurcan.IList", Value.closure 323 []), ("io.lacuna.bifurcan.IEntry", Value.closure 324 []), ("io.lacuna.bifurcan.IEdge", Value.closure 325 []), ("io.lacuna.bifurcan.IMap", Value.closure 326 []), ("io.lacuna.bifurcan.ISet", Value.closure 327 []), ("io.lacuna.bifurcan.IGraph", Value.closure 328 [])] args

/-- `clojure.core.protocols/internal-reduce`: protocol `clojure.core.protocols/InternalReduce`'s method, dispatched on its first argument. -/
def fn_366 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core.protocols/InternalReduce" "clojure.core.protocols.InternalReduce" "internal_reduce" [("nil", Value.closure 312 []), ("clojure.lang.IChunkedSeq", Value.closure 313 []), ("clojure.lang.StringSeq", Value.closure 314 []), ("java.lang.Object", Value.closure 315 [])] args

/-- `clojure.core.protocols/kv-reduce`: protocol `clojure.core.protocols/IKVReduce`'s method, dispatched on its first argument. -/
def fn_367 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core.protocols/IKVReduce" "clojure.core.protocols.IKVReduce" "kv_reduce" [("nil", Value.closure 299 []), ("java.lang.Object", Value.closure 300 []), ("clojure.lang.IKVReduce", Value.closure 302 [])] args

/-- `clojure.core.protocols/nav`: protocol `clojure.core.protocols/Navigable`'s method, dispatched on its first argument. -/
def fn_368 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core.protocols/Navigable" "clojure.core.protocols.Navigable" "nav" [("java.lang.Object", Value.closure 318 [])] args

/-- `clojure.core/inst-ms*`: protocol `clojure.core/Inst`'s method, dispatched on its first argument. -/
def fn_369 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core/Inst" "clojure.core.Inst" "inst_ms_STAR_" [("java.util.Date", Value.closure 297 []), ("java.time.Instant", Value.closure 298 [])] args

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 116 => some (fn_116 call env args)
  | 155 => some (fn_155 call env args)
  | 117 => some (fn_117 call env args)
  | 100 => some (fn_100 call env args)
  | 101 => some (fn_101 call env args)
  | 118 => some (fn_118 call env args)
  | 102 => some (fn_102 call env args)
  | 154 => some (fn_154 call env args)
  | 119 => some (fn_119 call env args)
  | 134 => some (fn_134 call env args)
  | 135 => some (fn_135 call env args)
  | 136 => some (fn_136 call env args)
  | 133 => some (fn_133 call env args)
  | 103 => some (fn_103 call env args)
  | 104 => some (fn_104 call env args)
  | 110 => some (fn_110 call env args)
  | 111 => some (fn_111 call env args)
  | 105 => some (fn_105 call env args)
  | 162 => some (fn_162 call env args)
  | 163 => some (fn_163 call env args)
  | 147 => some (fn_147 call env args)
  | 106 => some (fn_106 call env args)
  | 121 => some (fn_121 call env args)
  | 123 => some (fn_123 call env args)
  | 124 => some (fn_124 call env args)
  | 107 => some (fn_107 call env args)
  | 108 => some (fn_108 call env args)
  | 109 => some (fn_109 call env args)
  | 112 => some (fn_112 call env args)
  | 113 => some (fn_113 call env args)
  | 115 => some (fn_115 call env args)
  | 114 => some (fn_114 call env args)
  | 120 => some (fn_120 call env args)
  | 122 => some (fn_122 call env args)
  | 157 => some (fn_157 call env args)
  | 125 => some (fn_125 call env args)
  | 156 => some (fn_156 call env args)
  | 126 => some (fn_126 call env args)
  | 127 => some (fn_127 call env args)
  | 128 => some (fn_128 call env args)
  | 129 => some (fn_129 call env args)
  | 130 => some (fn_130 call env args)
  | 132 => some (fn_132 call env args)
  | 131 => some (fn_131 call env args)
  | 138 => some (fn_138 call env args)
  | 137 => some (fn_137 call env args)
  | 140 => some (fn_140 call env args)
  | 151 => some (fn_151 call env args)
  | 139 => some (fn_139 call env args)
  | 141 => some (fn_141 call env args)
  | 152 => some (fn_152 call env args)
  | 158 => some (fn_158 call env args)
  | 183 => some (fn_183 call env args)
  | 176 => some (fn_176 call env args)
  | 165 => some (fn_165 call env args)
  | 186 => some (fn_186 call env args)
  | 187 => some (fn_187 call env args)
  | 179 => some (fn_179 call env args)
  | 178 => some (fn_178 call env args)
  | 180 => some (fn_180 call env args)
  | 181 => some (fn_181 call env args)
  | 182 => some (fn_182 call env args)
  | 177 => some (fn_177 call env args)
  | 167 => some (fn_167 call env args)
  | 168 => some (fn_168 call env args)
  | 169 => some (fn_169 call env args)
  | 170 => some (fn_170 call env args)
  | 166 => some (fn_166 call env args)
  | 142 => some (fn_142 call env args)
  | 144 => some (fn_144 call env args)
  | 143 => some (fn_143 call env args)
  | 146 => some (fn_146 call env args)
  | 145 => some (fn_145 call env args)
  | 175 => some (fn_175 call env args)
  | 149 => some (fn_149 call env args)
  | 164 => some (fn_164 call env args)
  | 171 => some (fn_171 call env args)
  | 184 => some (fn_184 call env args)
  | 172 => some (fn_172 call env args)
  | 173 => some (fn_173 call env args)
  | 148 => some (fn_148 call env args)
  | 150 => some (fn_150 call env args)
  | 174 => some (fn_174 call env args)
  | 153 => some (fn_153 call env args)
  | 159 => some (fn_159 call env args)
  | 160 => some (fn_160 call env args)
  | 161 => some (fn_161 call env args)
  | 185 => some (fn_185 call env args)
  | 203 => some (fn_203 call env args)
  | 190 => some (fn_190 call env args)
  | 189 => some (fn_189 call env args)
  | 259 => some (fn_259 call env args)
  | 258 => some (fn_258 call env args)
  | 260 => some (fn_260 call env args)
  | 261 => some (fn_261 call env args)
  | 262 => some (fn_262 call env args)
  | 249 => some (fn_249 call env args)
  | 250 => some (fn_250 call env args)
  | 251 => some (fn_251 call env args)
  | 263 => some (fn_263 call env args)
  | 265 => some (fn_265 call env args)
  | 264 => some (fn_264 call env args)
  | 257 => some (fn_257 call env args)
  | 192 => some (fn_192 call env args)
  | 193 => some (fn_193 call env args)
  | 194 => some (fn_194 call env args)
  | 191 => some (fn_191 call env args)
  | 246 => some (fn_246 call env args)
  | 197 => some (fn_197 call env args)
  | 245 => some (fn_245 call env args)
  | 196 => some (fn_196 call env args)
  | 206 => some (fn_206 call env args)
  | 212 => some (fn_212 call env args)
  | 213 => some (fn_213 call env args)
  | 215 => some (fn_215 call env args)
  | 214 => some (fn_214 call env args)
  | 211 => some (fn_211 call env args)
  | 195 => some (fn_195 call env args)
  | 198 => some (fn_198 call env args)
  | 244 => some (fn_244 call env args)
  | 199 => some (fn_199 call env args)
  | 204 => some (fn_204 call env args)
  | 222 => some (fn_222 call env args)
  | 224 => some (fn_224 call env args)
  | 223 => some (fn_223 call env args)
  | 221 => some (fn_221 call env args)
  | 205 => some (fn_205 call env args)
  | 236 => some (fn_236 call env args)
  | 208 => some (fn_208 call env args)
  | 217 => some (fn_217 call env args)
  | 218 => some (fn_218 call env args)
  | 220 => some (fn_220 call env args)
  | 219 => some (fn_219 call env args)
  | 216 => some (fn_216 call env args)
  | 227 => some (fn_227 call env args)
  | 207 => some (fn_207 call env args)
  | 188 => some (fn_188 call env args)
  | 210 => some (fn_210 call env args)
  | 201 => some (fn_201 call env args)
  | 243 => some (fn_243 call env args)
  | 202 => some (fn_202 call env args)
  | 209 => some (fn_209 call env args)
  | 226 => some (fn_226 call env args)
  | 253 => some (fn_253 call env args)
  | 267 => some (fn_267 call env args)
  | 282 => some (fn_282 call env args)
  | 274 => some (fn_274 call env args)
  | 252 => some (fn_252 call env args)
  | 234 => some (fn_234 call env args)
  | 270 => some (fn_270 call env args)
  | 235 => some (fn_235 call env args)
  | 237 => some (fn_237 call env args)
  | 238 => some (fn_238 call env args)
  | 241 => some (fn_241 call env args)
  | 239 => some (fn_239 call env args)
  | 266 => some (fn_266 call env args)
  | 240 => some (fn_240 call env args)
  | 200 => some (fn_200 call env args)
  | 225 => some (fn_225 call env args)
  | 230 => some (fn_230 call env args)
  | 233 => some (fn_233 call env args)
  | 255 => some (fn_255 call env args)
  | 256 => some (fn_256 call env args)
  | 272 => some (fn_272 call env args)
  | 281 => some (fn_281 call env args)
  | 271 => some (fn_271 call env args)
  | 273 => some (fn_273 call env args)
  | 268 => some (fn_268 call env args)
  | 283 => some (fn_283 call env args)
  | 278 => some (fn_278 call env args)
  | 254 => some (fn_254 call env args)
  | 232 => some (fn_232 call env args)
  | 231 => some (fn_231 call env args)
  | 269 => some (fn_269 call env args)
  | 229 => some (fn_229 call env args)
  | 228 => some (fn_228 call env args)
  | 242 => some (fn_242 call env args)
  | 248 => some (fn_248 call env args)
  | 280 => some (fn_280 call env args)
  | 277 => some (fn_277 call env args)
  | 276 => some (fn_276 call env args)
  | 247 => some (fn_247 call env args)
  | 279 => some (fn_279 call env args)
  | 275 => some (fn_275 call env args)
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
  | 299 => some (fn_299 call env args)
  | 301 => some (fn_301 call env args)
  | 300 => some (fn_300 call env args)
  | 302 => some (fn_302 call env args)
  | 303 => some (fn_303 call env args)
  | 304 => some (fn_304 call env args)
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
  | 319 => some (fn_319 call env args)
  | 320 => some (fn_320 call env args)
  | 321 => some (fn_321 call env args)
  | 322 => some (fn_322 call env args)
  | 323 => some (fn_323 call env args)
  | 324 => some (fn_324 call env args)
  | 325 => some (fn_325 call env args)
  | 326 => some (fn_326 call env args)
  | 327 => some (fn_327 call env args)
  | 329 => some (fn_329 call env args)
  | 328 => some (fn_328 call env args)
  | 330 => some (fn_330 call env args)
  | 331 => some (fn_331 call env args)
  | 332 => some (fn_332 call env args)
  | 333 => some (fn_333 call env args)
  | 334 => some (fn_334 call env args)
  | 335 => some (fn_335 call env args)
  | 336 => some (fn_336 call env args)
  | 337 => some (fn_337 call env args)
  | 338 => some (fn_338 call env args)
  | 339 => some (fn_339 call env args)
  | 340 => some (fn_340 call env args)
  | 341 => some (fn_341 call env args)
  | 342 => some (fn_342 call env args)
  | 343 => some (fn_343 call env args)
  | 344 => some (fn_344 call env args)
  | 345 => some (fn_345 call env args)
  | 346 => some (fn_346 call env args)
  | 347 => some (fn_347 call env args)
  | 348 => some (fn_348 call env args)
  | 349 => some (fn_349 call env args)
  | 350 => some (fn_350 call env args)
  | 351 => some (fn_351 call env args)
  | 352 => some (fn_352 call env args)
  | 353 => some (fn_353 call env args)
  | 354 => some (fn_354 call env args)
  | 355 => some (fn_355 call env args)
  | 356 => some (fn_356 call env args)
  | 357 => some (fn_357 call env args)
  | 358 => some (fn_358 call env args)
  | 359 => some (fn_359 call env args)
  | 360 => some (fn_360 call env args)
  | 361 => some (fn_361 call env args)
  | 362 => some (fn_362 call env args)
  | 363 => some (fn_363 call env args)
  | 364 => some (fn_364 call env args)
  | 365 => some (fn_365 call env args)
  | 366 => some (fn_366 call env args)
  | 367 => some (fn_367 call env args)
  | 368 => some (fn_368 call env args)
  | 369 => some (fn_369 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | "bifurcan_clj.core.Functional", "accept", 1 => some 286
  | "bifurcan_clj.core.Functional", "apply", 1 => some 287
  | "bifurcan_clj.core.Functional", "apply", 2 => some 284
  | "bifurcan_clj.core.Functional", "applyAsDouble", 1 => some 290
  | "bifurcan_clj.core.Functional", "applyAsLong", 1 => some 291
  | "bifurcan_clj.core.Functional", "get", 0 => some 289
  | "bifurcan_clj.core.Functional", "test", 1 => some 288
  | "bifurcan_clj.core.Functional", "test", 2 => some 285
  | "bifurcan_clj.core.Functional1", "apply", 1 => some 292
  | "bifurcan_clj.core.Functional2", "apply", 1 => some 293
  | "bifurcan_clj.core.FunctionalN", "apply", 1 => some 294
  | "clojure.core.Eduction", "iterator", 0 => some 296
  | "clojure.core.Eduction", "reduce", 2 => some 295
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
        -- a deftype's supertypes and methods for the runtime (95, 96), the runtime's (below
        -- 97), Java's calls on Clojure's objects (97), the Java translation's (98, 99 and from
        -- 1000000), this one's
        if id == 95 then pure (typeSupersV args)
        else if id == 96 then pure (typeMethodV env args)
        else if id < 97 then
          match Clj.applyCore (call n) id (env ++ args) with
          | some r => r
          | none => .error (.external s!"no runtime function with id {id}")
        else if id == 97 then foreign (call n) args
        else if id == 98 || id == 99 || id ≥ 1000000 then
          match JGenBifurcan.applyGenerated (call n) id env args with
          | some r => r
          | none => .error (.external s!"no Java function with id {id}")
        else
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

def defNames : List (String × Nat) := [("bclj/list-ops", 105), ("bclj/list-seq", 106), ("bclj/map-datafy", 104), ("bclj/map-from-size", 101), ("bclj/map-put-get", 100), ("bclj/map-remove", 102), ("bclj/map-update", 103), ("bclj/set-ops", 107), ("bifurcan-clj.core/->FunctionalN", 154), ("bifurcan-clj.core/functional", 155), ("bifurcan-clj.core/nth", 108), ("bifurcan-clj.core/size", 109), ("bifurcan-clj.list/add-first", 110), ("bifurcan-clj.list/add-last", 111), ("bifurcan-clj.list/empty", 112), ("bifurcan-clj.list/from", 359), ("bifurcan-clj.map/->entry", 360), ("bifurcan-clj.map/empty", 113), ("bifurcan-clj.map/from", 361), ("bifurcan-clj.map/from-reduce", 114), ("bifurcan-clj.map/get", 116), ("bifurcan-clj.map/put", 117), ("bifurcan-clj.map/remove", 118), ("bifurcan-clj.map/sorted-map-from", 362), ("bifurcan-clj.map/update", 119), ("bifurcan-clj.set/add", 120), ("bifurcan-clj.set/contains?", 121), ("bifurcan-clj.set/empty", 122), ("bifurcan-clj.set/from", 363), ("bifurcan-clj.set/intersection", 123), ("bifurcan-clj.set/union", 124), ("clojure.core.protocols/coll-reduce", 364), ("clojure.core.protocols/datafy", 365), ("clojure.core.protocols/interface-or-naive-reduce", 125), ("clojure.core.protocols/internal-reduce", 366), ("clojure.core.protocols/iter-reduce", 126), ("clojure.core.protocols/iterator-reduce!", 156), ("clojure.core.protocols/kv-reduce", 367), ("clojure.core.protocols/naive-seq-reduce", 157), ("clojure.core.protocols/nav", 368), ("clojure.core.protocols/seq-reduce", 127), ("clojure.core/alias", 209), ("clojure.core/cat", 247), ("clojure.core/check-cyclic-dependency", 271), ("clojure.core/chunk", 249), ("clojure.core/chunk-append", 250), ("clojure.core/chunk-buffer", 251), ("clojure.core/chunk-cons", 186), ("clojure.core/chunk-first", 128), ("clojure.core/chunk-next", 129), ("clojure.core/chunk-rest", 187), ("clojure.core/chunked-seq?", 130), ("clojure.core/comp", 252), ("clojure.core/complement", 189), ("clojure.core/completing", 131), ("clojure.core/concat", 177), ("clojure.core/create-ns", 210), ("clojure.core/drop", 211), ("clojure.core/drop-while", 216), ("clojure.core/filter", 221), ("clojure.core/filter-key", 158), ("clojure.core/find-ns", 183), ("clojure.core/flush", 273), ("clojure.core/fnil", 133), ("clojure.core/format", 225), ("clojure.core/group-by", 137), ("clojure.core/hash-map", 226), ("clojure.core/identity", 159), ("clojure.core/inc'", 160), ("clojure.core/inst-ms*", 369), ("clojure.core/instance?", 161), ("clojure.core/int?", 162), ("clojure.core/interleave", 191), ("clojure.core/interpose", 195), ("clojure.core/into", 139), ("clojure.core/into-array", 227), ("clojure.core/iterate", 163), ("clojure.core/key", 141), ("clojure.core/keyword?", 198), ("clojure.core/libspec?", 199), ("clojure.core/list*", 274), ("clojure.core/load", 254), ("clojure.core/load-all", 228), ("clojure.core/load-lib", 200), ("clojure.core/load-libs", 188), ("clojure.core/load-one", 232), ("clojure.core/map", 257), ("clojure.core/mapcat", 234), ("clojure.core/name", 235), ("clojure.core/namespace", 164), ("clojure.core/not", 203), ("clojure.core/not=", 236), ("clojure.core/ns-imports", 142), ("clojure.core/ns-interns", 143), ("clojure.core/ns-map", 165), ("clojure.core/ns-name", 237), ("clojure.core/ns-publics", 145), ("clojure.core/ns-resolve", 184), ("clojure.core/partial", 166), ("clojure.core/pop-thread-bindings", 238), ("clojure.core/pr", 275), ("clojure.core/pr-on", 279), ("clojure.core/prependss", 204), ("clojure.core/preserving-reduced", 276), ("clojure.core/print", 266), ("clojure.core/print-str", 239), ("clojure.core/printf", 240), ("clojure.core/push-thread-bindings", 241), ("clojure.core/qualified-symbol?", 171), ("clojure.core/range", 147), ("clojure.core/reduce0", 267), ("clojure.core/reduced", 280), ("clojure.core/refer", 242), ("clojure.core/remove", 205), ("clojure.core/remove-ns", 243), ("clojure.core/repeat", 206), ("clojure.core/require", 185), ("clojure.core/requiring-resolve", 148), ("clojure.core/resolve", 172), ("clojure.core/root-directory", 278), ("clojure.core/root-resource", 268), ("clojure.core/serialized-require", 173), ("clojure.core/some", 281), ("clojure.core/sorted-map", 174), ("clojure.core/sorted-set", 269), ("clojure.core/spread", 282), ("clojure.core/string?", 270), ("clojure.core/subs", 283), ("clojure.core/symbol", 149), ("clojure.core/symbol?", 175), ("clojure.core/the-ns", 176), ("clojure.core/throw-if", 207), ("clojure.core/to-array", 150), ("clojure.core/transduce", 151), ("clojure.core/val", 152), ("clojure.core/vector?", 244), ("clojure.core/volatile!", 245), ("clojure.core/vreset!", 246), ("clojure.datafy/sortmap", 153)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenBclj
