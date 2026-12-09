import Clj

set_option linter.unusedVariables false

namespace GenTypes

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | "types.Sq" => some ["clojure.lang.IType", "types.Shape", "java.lang.Object"]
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
  let x75 := args.getD 0 Value.nil
  let x76 := args.getD 1 Value.nil
  do
    let a0 ← (pure x75)
    let a1 ← (pure x76)
    pure (Value.jobj "types.Rect" [("w", a0), ("h", a1), ("__meta", Value.nil), ("__extmap", Value.nil)])

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_100_m0 call env args
  | _ => .error (.arity "types/->Rect" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x77 := args.getD 0 Value.nil
  do
    let a0 ← ((do
      let t ← (do
      let x ← (pure x77)
      Clj.instanceOfM call "clojure.lang.MapEquivalence" x)
      if truthy t then
        pure x77
      else
        liftRun (Clj.externalV "unmodeled call: clojure.core/into")
    ))
    liftRun (Clj.recordCreate "types.Rect" ["w", "h"] a0)

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_101_m0 call env args
  | _ => .error (.arity "types/map->Rect" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (pure x4)
    Clj.newTypeObj "types.Sq" [("side", a0)]

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_102_m0 call env args
  | _ => .error (.arity "types/->Sq" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 129 []))
    let a1 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 2))
        let a1 ← (pure (Value.long 3))
        fn_100 call [] [a0, a1])
      let a1 ← (do
        let a0 ← (pure (Value.long 4))
        Clj.newTypeObj "types.Sq" [("side", a0)])
      let a2 ← (pure (Value.long 5))
      let a3 ← (pure Value.nil)
      pure (Value.vec [a0, a1, a2, a3]))
    let a1r ← Clj.realizeColl call a1
    Clj.mapvV call a0 a1r

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_103_m0 call env args
  | _ => .error (.arity "types/areas" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 1))
        let a1 ← (pure (Value.long 2))
        fn_100 call [] [a0, a1])
      let a1 ← (pure (Value.long 3))
      call (Value.closure 131 []) [a0, a1])
    let a1 ← (do
      let a0 ← (do
        let a0 ← (do
          let a0 ← (pure (Value.long 2))
          Clj.newTypeObj "types.Sq" [("side", a0)])
        let a1 ← (pure (Value.long 5))
        call (Value.closure 131 []) [a0, a1])
      call (Value.closure 129 []) [a0])
    let a2 ← (do
      let a0 ← (pure (Value.long 7))
      let a1 ← (pure (Value.long 2))
      call (Value.closure 131 []) [a0, a1])
    let a3 ← (do
      let a0 ← (pure Value.nil)
      let a1 ← (pure (Value.long 2))
      call (Value.closure 131 []) [a0, a1])
    pure (Value.vec [a0, a1, a2, a3])

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_104_m0 call env args
  | _ => .error (.arity "types/scaled" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (pure (Value.long 7))
      let a1 ← (pure (Value.long 8))
      fn_100 call [] [a0, a1])
    do
      let a0 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "w")))
      let a1 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "h")))
      let a2 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "z")))
      let a3 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure (Value.kw "w"))
        Clj.getM call a0 a1)
      let a4 ← (do
        let a0 ← (pure x0)
        let a1 ← (do
          let a0 ← (pure (Value.long 7))
          let a1 ← (pure (Value.long 8))
          fn_100 call [] [a0, a1])
        Clj.equivM call a0 a1)
      let a5 ← (do
        let a0 ← (pure x0)
        let a1 ← (do
          let a0 ← (do
            let k0 ← (pure (Value.kw "w"))
            let v0 ← (pure (Value.long 7))
            let k1 ← (pure (Value.kw "h"))
            let v1 ← (pure (Value.long 8))
            pure (Value.mapv [(k0, v0), (k1, v1)]))
          fn_101 call [] [a0])
        Clj.equivM call a0 a1)
      pure (Value.vec [a0, a1, a2, a3, a4, a5])

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_105_m0 call env args
  | _ => .error (.arity "types/record-map" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        let k0 ← (pure (Value.kw "w"))
        let v0 ← (pure (Value.long 1))
        let k1 ← (pure (Value.kw "h"))
        let v1 ← (pure (Value.long 2))
        let k2 ← (pure (Value.kw "color"))
        let v2 ← (pure (Value.kw "red"))
        pure (Value.mapv [(k0, v0), (k1, v1), (k2, v2)]))
      fn_101 call [] [a0])
    do
      let a0 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "color")))
      let a1 ← (do
        let t ← (pure x0)
        liftRun (Clj.getV t (.kw "w")))
      let a2 ← (pure x0)
      pure (Value.vec [a0, a1, a2])

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_106_m0 call env args
  | _ => .error (.arity "types/record-extra" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let x3 := args.getD 1 Value.nil
  pure x2

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_108_m0 call env args
  | _ => .error (.arity "types$anon$reify.scale" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let c0 := env.getD 0 Value.nil
  pure c0

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_109_m0 call env args
  | _ => .error (.arity "types$anon$reify.area" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (pure (Value.long 10))
    let x1 ← (do
      let m0 ← (pure (Value.closure 108 []))
      let m1 ← (pure (Value.closure 109 [x0]))
      pure (Value.jobj "types$anon$reify" [("__reify", Value.mapv [(Value.str "types.Shape/scale", m0), (Value.str "types.Shape/area", m1)])]))
    do
      let a0 ← (do
        let a0 ← (pure x1)
        call (Value.closure 129 []) [a0])
      let a1 ← (do
        let a0 ← (pure x1)
        let a1 ← (do
          let a0 ← (pure x1)
          let a1 ← (pure (Value.long 3))
          call (Value.closure 131 []) [a0, a1])
        Clj.equivM call a0 a1)
      pure (Value.vec [a0, a1])

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.arity "types/anon" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.str "str"))
    call (Value.closure 129 []) [a0]

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_110_m0 call env args
  | _ => .error (.arity "types/no-impl" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let t ← (do
        let a0 ← (pure (Value.long 9))
        Clj.newTypeObj "types.Sq" [("side", a0)])
      Clj.fieldM t "side")
    let a1 ← (do
      let t ← (do
        let a0 ← (pure (Value.long 3))
        let a1 ← (pure (Value.long 4))
        fn_100 call [] [a0, a1])
      Clj.fieldM t "w")
    pure (Value.vec [a0, a1])

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_111_m0 call env args
  | _ => .error (.arity "types/field-access" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x69 := args.getD 0 Value.nil
  do
    let a0 ← (pure x69)
    pure (Value.jobj "types.Leaf" [("v", a0), ("__meta", Value.nil), ("__extmap", Value.nil)])

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_112_m0 call env args
  | _ => .error (.arity "types/->Leaf" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x70 := args.getD 0 Value.nil
  do
    let a0 ← ((do
      let t ← (do
      let x ← (pure x70)
      Clj.instanceOfM call "clojure.lang.MapEquivalence" x)
      if truthy t then
        pure x70
      else
        liftRun (Clj.externalV "unmodeled call: clojure.core/into")
    ))
    liftRun (Clj.recordCreate "types.Leaf" ["v"] a0)

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_113_m0 call env args
  | _ => .error (.arity "types/map->Leaf" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x73 := args.getD 0 Value.nil
  let x74 := args.getD 1 Value.nil
  do
    let a0 ← (pure x73)
    let a1 ← (pure x74)
    pure (Value.jobj "types.Node" [("l", a0), ("r", a1), ("__meta", Value.nil), ("__extmap", Value.nil)])

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_114_m0 call env args
  | _ => .error (.arity "types/->Node" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x75 := args.getD 0 Value.nil
  do
    let a0 ← ((do
      let t ← (do
      let x ← (pure x75)
      Clj.instanceOfM call "clojure.lang.MapEquivalence" x)
      if truthy t then
        pure x75
      else
        liftRun (Clj.externalV "unmodeled call: clojure.core/into")
    ))
    liftRun (Clj.recordCreate "types.Node" ["l", "r"] a0)

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_115_m0 call env args
  | _ => .error (.arity "types/map->Node" args.length)

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (do
      let a0 ← (do
        let a0 ← (pure (Value.long 1))
        fn_112 call [] [a0])
      let a1 ← (do
        let a0 ← (do
          let a0 ← (pure (Value.long 2))
          fn_112 call [] [a0])
        let a1 ← (do
          let a0 ← (pure (Value.long 3))
          fn_112 call [] [a0])
        fn_114 call [] [a0, a1])
      fn_114 call [] [a0, a1])
    call (Value.closure 130 []) [a0]

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_116_m0 call env args
  | _ => .error (.arity "types/tree-size" args.length)

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x5)
      Clj.fieldM t "v")
    let x1 ← (do
      let t ← (pure x5)
      Clj.fieldM t "__meta")
    let x2 ← (do
      let t ← (pure x5)
      Clj.fieldM t "__extmap")
    let x3 ← (pure (Value.long (-1)))
    let x4 ← (pure (Value.long (-1)))
    pure (Value.long 1)

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_117_m0 call env args
  | _ => .error (.arity "types.Leaf.node_count" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x6)
      Clj.fieldM t "l")
    let x1 ← (do
      let t ← (pure x6)
      Clj.fieldM t "r")
    let x2 ← (do
      let t ← (pure x6)
      Clj.fieldM t "__meta")
    let x3 ← (do
      let t ← (pure x6)
      Clj.fieldM t "__extmap")
    let x4 ← (pure (Value.long (-1)))
    let x5 ← (pure (Value.long (-1)))
    do
      let a0 ← (do
        let a0 ← (pure x0)
        call (Value.closure 130 []) [a0])
      let a1 ← (do
        let a0 ← (pure x1)
        call (Value.closure 130 []) [a0])
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.add a0r a1r)

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_118_m0 call env args
  | _ => .error (.arity "types.Node.node_count" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x8)
      Clj.fieldM t "w")
    let x1 ← (do
      let t ← (pure x8)
      Clj.fieldM t "h")
    let x2 ← (do
      let t ← (pure x8)
      Clj.fieldM t "__meta")
    let x3 ← (do
      let t ← (pure x8)
      Clj.fieldM t "__extmap")
    let x4 ← (pure (Value.long (-1)))
    let x5 ← (pure (Value.long (-1)))
    do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.multiply a0r a1r)

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_119_m0 call env args
  | _ => .error (.arity "types.Rect.area" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x6)
      Clj.fieldM t "w")
    let x1 ← (do
      let t ← (pure x6)
      Clj.fieldM t "h")
    let x2 ← (do
      let t ← (pure x6)
      Clj.fieldM t "__meta")
    let x3 ← (do
      let t ← (pure x6)
      Clj.fieldM t "__extmap")
    let x4 ← (pure (Value.long (-1)))
    let x5 ← (pure (Value.long (-1)))
    do
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x7)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.multiply a0r a1r))
      let a1 ← (do
        let a0 ← (pure x1)
        let a1 ← (pure x7)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.multiply a0r a1r))
      fn_100 call [] [a0, a1]

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_120_m0 call env args
  | _ => .error (.arity "types.Rect.scale" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x3)
      Clj.fieldM t "side")
    do
      let a0 ← (pure x0)
      let a1 ← (pure x0)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.multiply a0r a1r)

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_121_m0 call env args
  | _ => .error (.arity "types.Sq.area" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x1)
      Clj.fieldM t "side")
    do
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x2)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.multiply a0r a1r))
      Clj.newTypeObj "types.Sq" [("side", a0)]

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_122_m0 call env args
  | _ => .error (.arity "types.Sq.scale" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x3)
      Clj.fieldM t "side")
    do
      let a0 ← (pure x0)
      let a1 ← (pure x0)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.multiply a0r a1r)

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_123_m0 call env args
  | _ => .error (.arity "types.Sq.area" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x1)
      Clj.fieldM t "side")
    do
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x2)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.multiply a0r a1r))
      Clj.newTypeObj "types.Sq" [("side", a0)]

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_124_m0 call env args
  | _ => .error (.arity "types.Sq.scale" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure x0

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_125_m0 call env args
  | _ => .error (.arity "types$fn" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  let x2 := args.getD 1 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure x2)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.multiply a0r a1r)

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_126_m0 call env args
  | _ => .error (.arity "types$fn" args.length)

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  pure (Value.long 0)

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_127_m0 call env args
  | _ => .error (.arity "types$fn" args.length)

def fn_128_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  pure Value.nil

def fn_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_128_m0 call env args
  | _ => .error (.arity "types$fn" args.length)

/-- `types/area`: protocol `types/Shape`'s method, dispatched on its first argument. -/
def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "types/Shape" "types.Shape" "area" [("types.Rect", Value.closure 119 []), ("types.Sq", Value.closure 121 []), ("java.lang.Long", Value.closure 125 []), ("nil", Value.closure 127 [])] args

/-- `types/node-count`: protocol `types/Sized`'s method, dispatched on its first argument. -/
def fn_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "types/Sized" "types.Sized" "node_count" [("types.Leaf", Value.closure 117 []), ("types.Node", Value.closure 118 [])] args

/-- `types/scale`: protocol `types/Shape`'s method, dispatched on its first argument. -/
def fn_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainT call "types/Shape" "types.Shape" "scale" [("types.Rect", Value.closure 120 []), ("types.Sq", Value.closure 122 []), ("java.lang.Long", Value.closure 126 []), ("nil", Value.closure 128 [])] args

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
  | 109 => some (fn_109 call env args)
  | 107 => some (fn_107 call env args)
  | 110 => some (fn_110 call env args)
  | 111 => some (fn_111 call env args)
  | 112 => some (fn_112 call env args)
  | 113 => some (fn_113 call env args)
  | 114 => some (fn_114 call env args)
  | 115 => some (fn_115 call env args)
  | 116 => some (fn_116 call env args)
  | 117 => some (fn_117 call env args)
  | 118 => some (fn_118 call env args)
  | 119 => some (fn_119 call env args)
  | 120 => some (fn_120 call env args)
  | 121 => some (fn_121 call env args)
  | 122 => some (fn_122 call env args)
  | 123 => some (fn_123 call env args)
  | 124 => some (fn_124 call env args)
  | 125 => some (fn_125 call env args)
  | 126 => some (fn_126 call env args)
  | 127 => some (fn_127 call env args)
  | 128 => some (fn_128 call env args)
  | 129 => some (fn_129 call env args)
  | 130 => some (fn_130 call env args)
  | 131 => some (fn_131 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | "types.Sq", "area", 0 => some 123
  | "types.Sq", "scale", 1 => some 124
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

def defNames : List (String × Nat) := [("types/->Leaf", 112), ("types/->Node", 114), ("types/->Rect", 100), ("types/->Sq", 102), ("types/anon", 107), ("types/area", 129), ("types/areas", 103), ("types/field-access", 111), ("types/map->Leaf", 113), ("types/map->Node", 115), ("types/map->Rect", 101), ("types/no-impl", 110), ("types/node-count", 130), ("types/record-extra", 106), ("types/record-map", 105), ("types/scale", 131), ("types/scaled", 104), ("types/tree-size", 116)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenTypes
