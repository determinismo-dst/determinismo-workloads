import Clj
import JGenBifurcan

set_option linter.unusedVariables false

namespace GenHTask

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | "clojure.core.Eduction" => some ["clojure.lang.IType", "java.lang.Iterable", "clojure.lang.IReduceInit", "clojure.lang.Sequential", "java.lang.Object"]
  | "dom_top.core.ExPromise" => some ["clojure.lang.IType", "dom_top.core.IThrowingDeref", "clojure.lang.IPending", "clojure.lang.IBlockingDeref", "clojure.lang.IFn", "java.util.concurrent.Callable", "java.lang.Runnable", "clojure.lang.IDeref", "java.util.function.Supplier", "java.util.function.BooleanSupplier", "java.util.function.IntSupplier", "java.util.function.LongSupplier", "java.util.function.DoubleSupplier", "java.lang.Object"]
  | "dom_top.core.Return" => some ["clojure.lang.IType", "java.lang.Object"]
  | "jepsen.history.task.Catch" => some ["clojure.lang.IType", "clojure.lang.IPending", "clojure.lang.IBlockingDeref", "jepsen.history.task.ITask", "java.lang.Runnable", "potemkin.types.PotemkinType", "jepsen.history.task.InternalTask", "clojure.lang.IDeref", "java.util.function.Supplier", "java.util.function.BooleanSupplier", "java.util.function.IntSupplier", "java.util.function.LongSupplier", "java.util.function.DoubleSupplier", "java.lang.Object"]
  | "jepsen.history.task.Executor" => some ["clojure.lang.IType", "java.lang.Object"]
  | "jepsen.history.task.StateQueue" => some ["clojure.lang.IType", "java.util.concurrent.BlockingQueue", "java.util.Queue", "java.util.Collection", "java.lang.Iterable", "java.lang.Object"]
  | "jepsen.history.task.Task" => some ["clojure.lang.IType", "clojure.lang.IPending", "clojure.lang.IBlockingDeref", "jepsen.history.task.ITask", "java.lang.Runnable", "potemkin.types.PotemkinType", "jepsen.history.task.InternalTask", "clojure.lang.IDeref", "java.util.function.Supplier", "java.util.function.BooleanSupplier", "java.util.function.IntSupplier", "java.util.function.LongSupplier", "java.util.function.DoubleSupplier", "java.lang.Object"]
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

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 1)

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_101_m0 call env args
  | _ => .error (.arity "htask$submit_one$fn" args.length)

def fn_163_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (do
      let t ← (do
        let t ← (pure x0)
        Clj.fieldM t "dep-graph")
      Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "vertices()" [])
    let a0 ← (pure x1)
    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0]

def fn_163 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_163_m0 call env args
  | _ => .error (.arity "jepsen.history.task/has-task?" args.length)

def fn_143_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (pure x0)
    if truthy t then
      pure (Value.bool false)
    else
      pure (Value.bool true)
  )

def fn_143 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_143_m0 call env args
  | _ => .error (.arity "clojure.core/not" args.length)

def fn_165_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let t ← (pure x0)
      Clj.fieldM t "dep-graph")
    let x3 ← (do
      let t ← (pure x0)
      Clj.fieldM t "running-tasks")
    do
      let x4 ← (do
        let a0 ← (do
          let t ← (pure x3)
          let a0 ← (pure x1)
          Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0])
        fn_143 call [] [a0])
      (do
        let t ← (pure x4)
        if truthy t then
          do
            let t ← (do
              let t ← (pure x2)
              Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "vertices()" [])
            let a0 ← (pure x1)
            Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0]
        else
          pure x4
      )

def fn_165 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_165_m0 call env args
  | _ => .error (.arity "jepsen.history.task/pending?" args.length)

def fn_167_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.long 0))
    let a1 ← (pure Value.nil)
    let a2 ← (do
      let t ← (do
        call (Value.closure 1001410 []) [])
      Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "forked()" [])
    let a3 ← (do
      let t ← (do
        call (Value.closure 1001456 []) [])
      Clj.jvirt call t "io.lacuna.bifurcan.Set" "forked()" [])
    let a4 ← (do
      let t ← (do
        call (Value.closure 1001456 []) [])
      Clj.jvirt call t "io.lacuna.bifurcan.Set" "forked()" [])
    let a5 ← (do
      let t ← (do
        call (Value.closure 1001444 []) [])
      Clj.jvirt call t "io.lacuna.bifurcan.List" "forked()" [])
    pure (Value.jobj "jepsen.history.task.State" [("next-task-id", a0), ("executor", a1), ("dep-graph", a2), ("ready-tasks", a3), ("running-tasks", a4), ("effects", a5), ("__meta", Value.nil), ("__extmap", Value.nil)])

def fn_167 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_167_m0 call env args
  | _ => .error (.arity "jepsen.history.task/state" args.length)

def fn_168_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure (Value.long 0))
      let a1 ← (do
        let t ← (do
          let t ← (pure x0)
          Clj.fieldM t "dep-graph")
        Clj.jvirt call t "io.lacuna.bifurcan.IGraph" "size()" [])
      Clj.equivM call a0 a1)
    (do
      let t ← (pure x1)
      if truthy t then
        do
          let x2 ← (do
            let a0 ← (pure (Value.long 0))
            let a1 ← (do
              let t ← (do
                let t ← (pure x0)
                Clj.fieldM t "ready-tasks")
              Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
            Clj.equivM call a0 a1)
          (do
            let t ← (pure x2)
            if truthy t then
              do
                let a0 ← (pure (Value.long 0))
                let a1 ← (do
                  let t ← (do
                    let t ← (pure x0)
                    Clj.fieldM t "running-tasks")
                  Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
                Clj.equivM call a0 a1
            else
              pure x2
          )
      else
        pure x1
    )

def fn_168 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_168_m0 call env args
  | _ => .error (.arity "jepsen.history.task/state-done?" args.length)

def fn_177_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.PersistentHashMap/create")

def fn_177_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.mapv [])

def fn_177 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_177_m1 call env args
  | _ => if args.length ≥ 0 then fn_177_m0 call env args
    else .error (.arity "clojure.core/hash-map" args.length)

def fn_187_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (pure x0)
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/pushThreadBindings")

def fn_187 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_187_m0 call env args
  | _ => .error (.arity "clojure.core/push-thread-bindings" args.length)

def fn_184_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    liftRun (Clj.externalV "unmodeled static call: clojure.lang.Var/popThreadBindings")

def fn_184 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_184_m0 call env args
  | _ => .error (.arity "clojure.core/pop-thread-bindings" args.length)

def fn_194_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let _ ← (liftRun (Clj.externalV "unmodeled call: clojure.pprint/pprint"))
        do
          let a0 ← (pure c7)
          let a0r ← Clj.realize call a0
          liftRun (Clj.strV [a0r])
    )
    []
    (some (
      do
        fn_184 call [] []
    ))

def fn_194 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_194_m0 call env args
  | _ => .error (.arity "jepsen.history.task$submit_STAR_$fn" args.length)

def fn_195_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  let x17 := args.getD 1 Value.nil
  let c10 := env.getD 0 Value.nil
  let c11 := env.getD 1 Value.nil
  let x18 := Value.closure 195 env
  do
    do
      let _ ← (do
        let a0 ← (pure c10)
        let a1 ← (do
          let a0 ← (pure x16)
          let a0r ← Clj.realize call a0
          liftRun (Clj.intCastV a0r))
        let a2 ← (do
          let t ← (pure x17)
          Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
        Clj.asetM a0 a1 a2)
      let _ ← (do
        let a0 ← (pure c11)
        let a1 ← (do
          let a0 ← (pure x16)
          let a0r ← Clj.realize call a0
          liftRun (Clj.intCastV a0r))
        let a2 ← (do
          let t ← (pure x17)
          Clj.jvirt call t "jepsen.history.task.InternalTask" "output()" [])
        Clj.asetM a0 a1 a2)
      do
        let a0 ← (pure x16)
        let a0r ← Clj.realize call a0
        liftRun (Clj.inc a0r)

def fn_195 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_195_m0 call env args
  | _ => .error (.arity "jepsen.history.task$submit_STAR_$reduce_dep" args.length)

def fn_145_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let x1 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
    do
      do
        let _ ← (do
          let a0 ← (do
            let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
            let a1 ← (pure x1)
            fn_177 call [] [a0, a1])
          fn_187 call [] [a0])
        Clj.tryV
          (
            do
              let _ ← (do
                let a0 ← (pure (Value.closure 185 []))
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
              fn_184 call [] []
          ))

def fn_145 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_145_m0 call env args
    else .error (.arity "clojure.core/pr-str" args.length)

def fn_199_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := Value.closure 199 env
  do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.IPersistentMap" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IPersistentMap")))

def fn_199 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_199_m0 call env args
  | _ => .error (.arity "clojure.core/map?" args.length)

def fn_202_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
        fn_184 call [] []
    ))

def fn_202 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_202_m0 call env args
  | _ => .error (.arity "jepsen.history.task$add_dep_edge$fn" args.length)

def fn_203_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c7 := env.getD 0 Value.nil
  let c8 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let _ ← (liftRun (Clj.externalV "unmodeled call: clojure.pprint/pprint"))
        do
          let a0 ← (pure c8)
          let a0r ← Clj.realize call a0
          liftRun (Clj.strV [a0r])
    )
    []
    (some (
      do
        fn_184 call [] []
    ))

def fn_203 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_203_m0 call env args
  | _ => .error (.arity "jepsen.history.task$add_dep_edge$fn" args.length)

def fn_201_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let _ ← (do
      let x3 ← (do
        let x ← (pure x1)
        let b ← Clj.instanceOfM call "jepsen.history.task.ITask" x
        pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "jepsen.history.task.ITask"))))
      (do
        let t ← (pure x3)
        if truthy t then
          pure x3
        else
          do
            let x ← (do
              let x4 ← (do
                let a0 ← (pure (Value.str "Dependencies must be tasks, but got "))
                let a1 ← (do
                  let a0 ← (pure (Value.closure 157 []))
                  fn_145 call [] [a0])
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              (do
                let t ← (do
                let a0 ← (pure x4)
                fn_199 call [] [a0])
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
                                fn_177 call [] [a0, a1])
                              fn_187 call [] [a0])
                            do
                              fn_202 call [x4, x5] [])
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      liftRun (Clj.strV [a0r, a1r]))
                    let a1 ← (pure x4)
                    let a0r ← Clj.realize call a0
                    let a1r ← Clj.realize call a1
                    liftRun (Clj.exInfoV [a0r, a1r])
                else
                  do
                    let a0 ← (pure x4)
                    pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0)
              ))
            Clj.throwV x
      ))
    (do
      let t ← (do
      let t ← (do
        let t ← (pure x0)
        Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "vertices()" [])
      let a0 ← (pure x1)
      Clj.jvirt call t "io.lacuna.bifurcan.Set" "contains(java.lang.Object)" [a0])
      if truthy t then
        do
          let t ← (pure x0)
          let a0 ← (pure x1)
          let a1 ← (pure x2)
          Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "link(java.lang.Object,java.lang.Object)" [a0, a1]
      else
        do
          let _ ← (do
            let x6 ← (do
              let t ← (pure x1)
              Clj.jvirt call t "jepsen.history.task.ITask" "ran_QMARK_()" [])
            (do
              let t ← (pure x6)
              if truthy t then
                pure x6
              else
                do
                  let x ← (do
                    let x7 ← (do
                      let a0 ← (pure (Value.str "Task "))
                      let a1 ← (do
                        let a0 ← (pure x2)
                        fn_145 call [] [a0])
                      let a2 ← (pure (Value.str " dependency "))
                      let a3 ← (do
                        let a0 ← (pure x1)
                        fn_145 call [] [a0])
                      let a4 ← (pure (Value.str " is unknown and has not finished. This could break liveness!"))
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      let a2r ← Clj.realize call a2
                      let a3r ← Clj.realize call a3
                      let a4r ← Clj.realize call a4
                      liftRun (Clj.strV [a0r, a1r, a2r, a3r, a4r]))
                    (do
                      let t ← (do
                      let a0 ← (pure x7)
                      fn_199 call [] [a0])
                      if truthy t then
                        do
                          let a0 ← (do
                            let a0 ← (pure (Value.str "Assert failed:\n"))
                            let a1 ← (do
                              let x8 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
                              do
                                do
                                  let _ ← (do
                                    let a0 ← (do
                                      let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
                                      let a1 ← (pure x8)
                                      fn_177 call [] [a0, a1])
                                    fn_187 call [] [a0])
                                  do
                                    fn_203 call [x7, x8] [])
                            let a0r ← Clj.realize call a0
                            let a1r ← Clj.realize call a1
                            liftRun (Clj.strV [a0r, a1r]))
                          let a1 ← (pure x7)
                          let a0r ← Clj.realize call a0
                          let a1r ← Clj.realize call a1
                          liftRun (Clj.exInfoV [a0r, a1r])
                      else
                        do
                          let a0 ← (pure x7)
                          pure (Clj.exceptionV "java.lang.IllegalStateException" a0)
                    ))
                  Clj.throwV x
            ))
          pure x0
    )

def fn_201 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_201_m0 call env args
  | _ => .error (.arity "jepsen.history.task/add-dep-edge" args.length)

def fn_196_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x25 := args.getD 0 Value.nil
  let x26 := args.getD 1 Value.nil
  let c19 := env.getD 0 Value.nil
  let x27 := Value.closure 196 env
  do
    do
      let a0 ← (pure x25)
      let a1 ← (pure x26)
      let a2 ← (pure c19)
      fn_201 call [] [a0, a1, a2]

def fn_196 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_196_m0 call env args
  | _ => .error (.arity "jepsen.history.task$submit_STAR_$reduce_dep" args.length)

def fn_204_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  do
    let x3 ← (do
      let a0 ← (pure (Value.long 0))
      let a1 ← (do
        let t ← (do
          let t ← (pure x1)
          let a0 ← (pure x2)
          Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "in(java.lang.Object)" [a0])
        Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
      Clj.equivM call a0 a1)
    let x4 ← (do
      let t ← (pure x0)
      Clj.fieldM t "ready-tasks")
    let x5 ← ((do
      let t ← (pure x3)
      if truthy t then
        do
          let t ← (pure x4)
          let a0 ← (pure x2)
          Clj.jvirt call t "io.lacuna.bifurcan.ISet" "add(java.lang.Object)" [a0]
      else
        pure x4
    ))
    let x6 ← (do
      let t ← (pure x0)
      Clj.fieldM t "effects")
    let x7 ← (do
      let t ← (pure x6)
      let a0 ← (do
        let a0 ← (pure (Value.kw "new-task"))
        let a1 ← (pure x2)
        pure (Value.vec [a0, a1]))
      Clj.jvirt call t "io.lacuna.bifurcan.IList" "addLast(java.lang.Object)" [a0])
    let x8 ← ((do
      let t ← (pure x3)
      if truthy t then
        do
          let t ← (pure x7)
          let a0 ← (do
            let a0 ← (pure (Value.kw "ready-task"))
            let a1 ← (pure x2)
            pure (Value.vec [a0, a1]))
          Clj.jvirt call t "io.lacuna.bifurcan.IList" "addLast(java.lang.Object)" [a0]
      else
        pure x7
    ))
    do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.kw "next-task-id"))
      let a2 ← (do
        let a0 ← (do
          let t ← (pure x0)
          Clj.fieldM t "next-task-id")
        let a0r ← Clj.realize call a0
        liftRun (Clj.inc a0r))
      let a3 ← (pure (Value.kw "dep-graph"))
      let a4 ← (pure x1)
      let a5 ← (pure (Value.kw "ready-tasks"))
      let a6 ← (pure x5)
      let a7 ← (pure (Value.kw "effects"))
      let a8 ← (pure x8)
      liftRun ([(a1, a2), (a3, a4), (a5, a6), (a7, a8)].foldlM (fun m (k, v) => Clj.assocV m k v) a0)

def fn_204 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_204_m0 call env args
  | _ => .error (.arity "jepsen.history.task/add-task-helper" args.length)

def fn_193_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := args.getD 4 Value.nil
  do
    let _ ← (do
      let x5 ← (do
        let a0 ← (do
          let a0 ← (pure x1)
          let a1 ← (pure Value.nil)
          (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
        fn_143 call [] [a0])
      (do
        let t ← (pure x5)
        if truthy t then
          pure x5
        else
          do
            let x ← (do
              let x6 ← (pure (Value.str "Assert failed"))
              (do
                let t ← (do
                let a0 ← (pure x6)
                fn_199 call [] [a0])
                if truthy t then
                  do
                    let a0 ← (do
                      let a0 ← (pure (Value.str "Assert failed:\n"))
                      let a1 ← (do
                        let x7 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
                        do
                          do
                            let _ ← (do
                              let a0 ← (do
                                let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
                                let a1 ← (pure x7)
                                fn_177 call [] [a0, a1])
                              fn_187 call [] [a0])
                            do
                              fn_194 call [x6, x7] [])
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      liftRun (Clj.strV [a0r, a1r]))
                    let a1 ← (pure x6)
                    let a0r ← Clj.realize call a0
                    let a1r ← Clj.realize call a1
                    liftRun (Clj.exInfoV [a0r, a1r])
                else
                  do
                    let a0 ← (pure x6)
                    pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0)
              ))
            Clj.throwV x
      ))
    do
      let x8 ← (do
        let t ← (pure x0)
        Clj.fieldM t "next-task-id")
      let x9 ← (do
        let a0 ← (pure x3)
        Clj.countM call a0)
      let x10 ← (do
        let a0 ← (pure x9)
        Clj.arrayOfM call "long" (Value.long 0) a0)
      let x11 ← (do
        let a0 ← (pure x9)
        Clj.arrayOfM call "java.lang.Object" Value.nil a0)
      let x12 ← (do
        let x13 ← (pure (Value.long 0))
        let x14 ← (do
          let x15 ← (do
            let a0 ← (pure (Value.closure 195 [x10, x11]))
            let a1 ← (pure x13)
            let a2 ← (pure x3)
            Clj.reduceM call a0 a1 a2)
          pure x15)
        (do
          let t ← (do
          let x ← (pure x14)
          let b ← Clj.instanceOfM call "dom_top.core.Return" x
          pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "dom_top.core.Return"))))
          if truthy t then
            do
              let t ← (pure x14)
              Clj.fieldM t "value"
          else
            pure x14
        ))
      let x19 ← (do
        let a0 ← (pure x8)
        let a1 ← (pure x1)
        let a2 ← (pure x2)
        let a3 ← (pure x10)
        let a4 ← (pure x4)
        let a5 ← (pure x11)
        let a6 ← (do
          Clj.promiseV)
        let a7 ← (do
          let t ← (pure x0)
          Clj.fieldM t "executor")
        Clj.newTypeObj "jepsen.history.task.Task" [("id", a0), ("name", a1), ("data", a2), ("dep-ids", a3), ("f", a4), ("inputs", a5), ("output", a6), ("executor", a7)])
      let x20 ← (do
        let t ← (pure x0)
        Clj.fieldM t "dep-graph")
      let x21 ← (do
        let x22 ← (do
          let t ← (do
            let t ← (pure x20)
            Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "linear()" [])
          let a0 ← (pure x19)
          Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "add(java.lang.Object)" [a0])
        let x23 ← (do
          let x24 ← (do
            let a0 ← (pure (Value.closure 196 [x19]))
            let a1 ← (pure x22)
            let a2 ← (pure x3)
            Clj.reduceM call a0 a1 a2)
          pure x24)
        (do
          let t ← (do
          let x ← (pure x23)
          let b ← Clj.instanceOfM call "dom_top.core.Return" x
          pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "dom_top.core.Return"))))
          if truthy t then
            do
              let t ← (pure x23)
              Clj.fieldM t "value"
          else
            do
              let x28 ← (pure x23)
              do
                let t ← (pure x28)
                Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "forked()" []
        ))
      let x29 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x21)
        let a2 ← (pure x19)
        fn_204 call [] [a0, a1, a2])
      pure x29

def fn_193_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x30 := args.getD 0 Value.nil
  let x31 := args.getD 1 Value.nil
  let x32 := args.getD 2 Value.nil
  let x33 := args.getD 3 Value.nil
  do
    let a0 ← (pure x30)
    let a1 ← (pure x31)
    let a2 ← (pure Value.nil)
    let a3 ← (pure x32)
    let a4 ← (pure x33)
    call (Value.closure 193 []) [a0, a1, a2, a3, a4]

def fn_193_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x34 := args.getD 0 Value.nil
  let x35 := args.getD 1 Value.nil
  let x36 := args.getD 2 Value.nil
  do
    let a0 ← (pure x34)
    let a1 ← (pure x35)
    let a2 ← (pure Value.nil)
    let a3 ← (pure Value.nil)
    let a4 ← (pure x36)
    call (Value.closure 193 []) [a0, a1, a2, a3, a4]

def fn_193 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 5 => fn_193_m0 call env args
  | 4 => fn_193_m1 call env args
  | 3 => fn_193_m2 call env args
  | _ => .error (.arity "jepsen.history.task/submit*" args.length)

def fn_172_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := args.getD 4 Value.nil
  do
    let x5 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      let a3 ← (pure x3)
      let a4 ← (pure x4)
      fn_193 call [] [a0, a1, a2, a3, a4])
    do
      let a0 ← (pure x5)
      let a1 ← (do
        let a0 ← (do
          let t ← (do
            let t ← (pure x5)
            Clj.fieldM t "effects")
          Clj.jvirt call t "io.lacuna.bifurcan.IList" "last()" [])
        let a1 ← (pure (Value.long 1))
        Clj.nthM call a0 a1)
      pure (Value.vec [a0, a1])

def fn_172_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let x9 := args.getD 3 Value.nil
  do
    let a0 ← (pure x6)
    let a1 ← (pure x7)
    let a2 ← (pure Value.nil)
    let a3 ← (pure x8)
    let a4 ← (pure x9)
    call (Value.closure 172 []) [a0, a1, a2, a3, a4]

def fn_172_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let x11 := args.getD 1 Value.nil
  let x12 := args.getD 2 Value.nil
  do
    let a0 ← (pure x10)
    let a1 ← (pure x11)
    let a2 ← (pure Value.nil)
    let a3 ← (pure Value.nil)
    let a4 ← (pure x12)
    call (Value.closure 172 []) [a0, a1, a2, a3, a4]

def fn_172 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 5 => fn_172_m0 call env args
  | 4 => fn_172_m1 call env args
  | 3 => fn_172_m2 call env args
  | _ => .error (.arity "jepsen.history.task/submit" args.length)

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 101 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (do
        let t ← (pure x3)
        Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
      let a1 ← (do
        let t ← (pure x3)
        Clj.jvirt call t "jepsen.history.task.ITask" "name()" [])
      let a2 ← (do
        let a0 ← (pure x2)
        let a1 ← (pure x3)
        fn_163 call [] [a0, a1])
      let a3 ← (do
        let a0 ← (pure x2)
        let a1 ← (pure x3)
        fn_165 call [] [a0, a1])
      let a4 ← (do
        let t ← (do
          let t ← (pure x2)
          Clj.fieldM t "ready-tasks")
        Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
      let a5 ← (do
        let t ← (do
          let t ← (pure x2)
          Clj.fieldM t "effects")
        Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
      let a6 ← (do
        let a0 ← (pure x2)
        fn_168 call [] [a0])
      pure (Value.vec [a0, a1, a2, a3, a4, a5, a6])

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_100_m0 call env args
  | _ => .error (.arity "htask/submit-one" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 41)

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_103_m0 call env args
  | _ => .error (.arity "htask$run_one$fn" args.length)

def fn_152_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let _ ← (do
      let t ← (pure x0)
      Clj.jvirt call t "java.lang.Runnable" "run()" [])
    pure x0

def fn_152 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_152_m0 call env args
  | _ => .error (.arity "htask/run!" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 103 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (do
        let t ← (pure x3)
        Clj.jvirt call t "jepsen.history.task.ITask" "ran_QMARK_()" [])
      let a1 ← (do
        let _ ← (do
          let a0 ← (pure x3)
          fn_152 call [] [a0])
        do
          let t ← (pure x3)
          Clj.jvirt call t "jepsen.history.task.ITask" "ran_QMARK_()" [])
      let a2 ← (do
        let a0 ← (pure x3)
        Clj.derefM call a0)
      pure (Value.vec [a0, a1, a2])

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_102_m0 call env args
  | _ => .error (.arity "htask/run-one" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 1)

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_105_m0 call env args
  | _ => .error (.arity "htask$with_deps$fn" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let x6 ← (pure x5)
    let x7 ← (do
      let a0 ← (pure x6)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (pure x7)
      let a1 ← (pure (Value.long 10))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.add a0r a1r)

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_106_m0 call env args
  | _ => .error (.arity "htask$with_deps$fn" args.length)

def fn_173_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_173 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_173_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-cons" args.length)

def fn_174_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedFirst()" []

def fn_174 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_174_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-first" args.length)

def fn_175_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "clojure.lang.IChunkedSeq" "chunkedMore()" []

def fn_175 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_175_m0 call env args
  | _ => .error (.arity "clojure.core/chunk-rest" args.length)

def fn_176_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.IChunkedSeq" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IChunkedSeq")))

def fn_176 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_176_m0 call env args
  | _ => .error (.arity "clojure.core/chunked-seq?" args.length)

def fn_135_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_176 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x7)
                fn_174 call [] [a0])
              let a1 ← (do
                let f ← (pure c6)
                let a0 ← (do
                  let a0 ← (pure x7)
                  fn_175 call [] [a0])
                let a1 ← (pure c5)
                call f [a0, a1])
              fn_173 call [] [a0, a1]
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

def fn_135 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_135_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat$fn" args.length)

def fn_134_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let x6 := Value.closure 134 env
  do
    let a0 ← (pure (Value.closure 135 [x4, x5, x6]))
    Clj.lazySeq a0

def fn_134 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_134_m0 call env args
  | _ => .error (.arity "clojure.core$concat$cat" args.length)

def fn_136_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_176 call [] [a0])
          if truthy t then
            do
              let a0 ← (do
                let a0 ← (pure x10)
                fn_174 call [] [a0])
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure x10)
                  fn_175 call [] [a0])
                let a1 ← (pure c9)
                call (Value.closure 133 []) [a0, a1])
              fn_173 call [] [a0, a1]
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
                call (Value.closure 133 []) [a0, a1])
              Clj.consM a0 a1
        )
      else
        pure c9
    )

def fn_136 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_136_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_137_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c11 := env.getD 0 Value.nil
  pure c11

def fn_137 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_137_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_138_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_138 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_138_m0 call env args
  | _ => .error (.arity "clojure.core$concat$fn" args.length)

def fn_133_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := if args.length > 2 then Value.lst (args.drop 2) else Value.nil
  do
    let x3 ← (pure (Value.closure 134 []))
    do
      let f ← (pure x3)
      let a0 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x1)
        call (Value.closure 133 []) [a0, a1])
      let a1 ← (pure x2)
      call f [a0, a1]

def fn_133_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  do
    let a0 ← (pure (Value.closure 136 [x8, x9]))
    Clj.lazySeq a0

def fn_133_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 137 [x11]))
    Clj.lazySeq a0

def fn_133_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let a0 ← (pure (Value.closure 138 []))
    Clj.lazySeq a0

def fn_133 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_133_m1 call env args
  | 1 => fn_133_m2 call env args
  | 0 => fn_133_m3 call env args
  | _ => if args.length ≥ 2 then fn_133_m0 call env args
    else .error (.arity "clojure.core/concat" args.length)

def fn_180_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
      fn_133 call [] [a0, a1])
    let a4r ← Clj.realizeColl call a4
    Clj.applyV call a0 [a1, a2, a3] a4r

def fn_180 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_180_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_181_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_181_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_181_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_181_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_181_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_181 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_181_m1 call env args
  | 2 => fn_181_m2 call env args
  | 1 => fn_181_m3 call env args
  | 0 => fn_181_m4 call env args
  | _ => if args.length ≥ 3 then fn_181_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_182_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_182_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_182_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_182_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_182_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c20 := env.getD 0 Value.nil
  let c21 := env.getD 1 Value.nil
  let c22 := env.getD 2 Value.nil
  do
    let f ← (pure c20)
    let a0 ← (pure c21)
    let a1 ← (pure c22)
    call f [a0, a1]

def fn_182 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_182_m1 call env args
  | 2 => fn_182_m2 call env args
  | 1 => fn_182_m3 call env args
  | 0 => fn_182_m4 call env args
  | _ => if args.length ≥ 3 then fn_182_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_183_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_183_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_183_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_183_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x44 := args.getD 0 Value.nil
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let f ← (pure c33)
    let a0 ← (pure c34)
    let a1 ← (pure x44)
    call f [a0, a1]

def fn_183_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c33 := env.getD 0 Value.nil
  let c34 := env.getD 1 Value.nil
  do
    let f ← (pure c33)
    let a0 ← (pure c34)
    call f [a0]

def fn_183 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_183_m1 call env args
  | 2 => fn_183_m2 call env args
  | 1 => fn_183_m3 call env args
  | 0 => fn_183_m4 call env args
  | _ => if args.length ≥ 3 then fn_183_m0 call env args
    else .error (.arity "clojure.core$partial$fn" args.length)

def fn_179_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := if args.length > 4 then Value.lst (args.drop 4) else Value.nil
  pure (Value.closure 180 [x0, x1, x2, x3, x4])

def fn_179_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let x9 := args.getD 3 Value.nil
  pure (Value.closure 181 [x6, x7, x8, x9])

def fn_179_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x20 := args.getD 0 Value.nil
  let x21 := args.getD 1 Value.nil
  let x22 := args.getD 2 Value.nil
  pure (Value.closure 182 [x20, x21, x22])

def fn_179_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x33 := args.getD 0 Value.nil
  let x34 := args.getD 1 Value.nil
  pure (Value.closure 183 [x33, x34])

def fn_179_m4 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x45 := args.getD 0 Value.nil
  pure x45

def fn_179 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_179_m1 call env args
  | 3 => fn_179_m2 call env args
  | 2 => fn_179_m3 call env args
  | 1 => fn_179_m4 call env args
  | _ => if args.length ≥ 4 then fn_179_m0 call env args
    else .error (.arity "clojure.core/partial" args.length)

def fn_157_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 162 []))
      let a1 ← (pure x0)
      fn_179 call [] [a0, a1])
    let a1 ← (do
      let t ← (pure x1)
      Clj.jvirt call t "jepsen.history.task.ITask" "dep_ids()" [])
    let a1r ← Clj.realizeColl call a1
    Clj.mapvV call a0 a1r

def fn_157 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_157_m0 call env args
  | _ => .error (.arity "jepsen.history.task/deps" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 105 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x4 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "b"))
      let a2 ← (do
        let a0 ← (pure x3)
        pure (Value.vec [a0]))
      let a3 ← (pure (Value.closure 106 []))
      fn_172 call [] [a0, a1, a2, a3])
    let x8 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x9 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (do
        let t ← (do
          let t ← (pure x8)
          Clj.fieldM t "ready-tasks")
        Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
      let a1 ← (do
        let t ← (pure x9)
        Clj.jvirt call t "jepsen.history.task.ITask" "dep_ids()" [])
      let a2 ← (do
        let a0 ← (pure (Value.closure 164 []))
        let a1 ← (do
          let a0 ← (pure x8)
          let a1 ← (pure x9)
          fn_157 call [] [a0, a1])
        let a1r ← Clj.realizeColl call a1
        Clj.mapvV call a0 a1r)
      pure (Value.vec [a0, a1, a2])

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_104_m0 call env args
  | _ => .error (.arity "htask/with-deps" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 1)

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_108_m0 call env args
  | _ => .error (.arity "htask$chain$fn" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let x6 ← (pure x5)
    let x7 ← (do
      let a0 ← (pure x6)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (pure x7)
      let a1 ← (pure (Value.long 10))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.add a0r a1r)

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_109_m0 call env args
  | _ => .error (.arity "htask$chain$fn" args.length)

def fn_151_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    Clj.newObj "clojure.lang.Volatile" [("val", a0)]

def fn_151 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_151_m0 call env args
  | _ => .error (.arity "clojure.core/volatile!" args.length)

def fn_159_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c5 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  let c10 := env.getD 2 Value.nil
  let c11 := env.getD 3 Value.nil
  let c13 := env.getD 4 Value.nil
  do
    let x14 ← (pure c10)
    let x15 ← (pure c11)
    let rec loop_159_0 (fuel : Nat) (x14 : Value) (x15 : Value) : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          (do
            let t ← (do
            let a0 ← (do
              let t ← (pure c13)
              (Clj.iterHasNextV call) t)
            fn_143 call [] [a0])
            if truthy t then
              do
                let a0 ← (pure x14)
                let a1 ← (pure x15)
                pure (Value.vec [a0, a1])
            else
              do
                let x16 ← (do
                  let t ← (pure c13)
                  (Clj.iterNextV call) t)
                (do
                  let t ← (do
                  let x17 ← (do
                    let a0 ← (pure (Value.long 0))
                    let a1 ← (do
                      let t ← (do
                        let t ← (pure c7)
                        let a0 ← (pure x16)
                        Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "in(java.lang.Object)" [a0])
                      Clj.jvirt call t "io.lacuna.bifurcan.Set" "size()" [])
                    Clj.equivM call a0 a1)
                  (do
                    let t ← (pure x17)
                    if truthy t then
                      do
                        let x18 ← (do
                          let a0 ← (do
                            let t ← (pure c5)
                            let a0 ← (pure x16)
                            Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0])
                          fn_143 call [] [a0])
                        (do
                          let t ← (pure x18)
                          if truthy t then
                            do
                              let a0 ← (do
                                let t ← (pure x14)
                                let a0 ← (pure x16)
                                Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0])
                              fn_143 call [] [a0]
                          else
                            pure x18
                        )
                    else
                      pure x17
                  ))
                  if truthy t then
                    do
                      let a0 ← (do
                        let t ← (pure x14)
                        let a0 ← (pure x16)
                        Clj.jvirt call t "io.lacuna.bifurcan.ISet" "add(java.lang.Object)" [a0])
                      let a1 ← (do
                        let t ← (pure x15)
                        let a0 ← (do
                          let a0 ← (pure (Value.kw "ready-task"))
                          let a1 ← (pure x16)
                          pure (Value.vec [a0, a1]))
                        Clj.jvirt call t "io.lacuna.bifurcan.IList" "addLast(java.lang.Object)" [a0])
                      loop_159_0 nfuel a0 a1
                  else
                    do
                      let a0 ← (pure x14)
                      let a1 ← (pure x15)
                      loop_159_0 nfuel a0 a1
                )
          )
    loop_159_0 1000000 x14 x15

def fn_159 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_159_m0 call env args
  | _ => .error (.arity "jepsen.history.task$finish$fn" args.length)

def fn_158_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let t ← (pure x0)
      Clj.fieldM t "ready-tasks")
    let x3 ← ((do
      let t ← (do
      let a0 ← (do
        let t ← (pure x2)
        let a0 ← (pure x1)
        Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0])
      fn_143 call [] [a0])
      if truthy t then
        pure Value.nil
      else
        do
          let x ← (do
            let a0 ← (do
              let a0 ← (pure (Value.str "Assert failed: "))
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.sym "not"))
                  let a1 ← (do
                    let a0 ← (pure (Value.sym ".contains"))
                    let a1 ← (pure (Value.sym "ready"))
                    let a2 ← (pure (Value.sym "task"))
                    pure (Value.lst [a0, a1, a2]))
                  pure (Value.lst [a0, a1]))
                fn_145 call [] [a0])
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              liftRun (Clj.strV [a0r, a1r]))
            pure (Clj.exceptionV "java.lang.AssertionError" a0))
          Clj.throwV x
    ))
    let x4 ← (do
      let t ← (pure x0)
      Clj.fieldM t "running-tasks")
    let x5 ← (do
      let t ← (pure x4)
      let a0 ← (pure x1)
      Clj.jvirt call t "io.lacuna.bifurcan.ISet" "remove(java.lang.Object)" [a0])
    let x6 ← (do
      let t ← (pure x0)
      Clj.fieldM t "dep-graph")
    let x7 ← (do
      let t ← (pure x6)
      let a0 ← (pure x1)
      Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "remove(java.lang.Object)" [a0])
    let x8 ← (do
      let t ← (pure x0)
      Clj.fieldM t "effects")
    let x9 ← ((do
      let t ← (do
      let t ← (do
        let t ← (pure x6)
        Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "vertices()" [])
      let a0 ← (pure x1)
      Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0])
      if truthy t then
        do
          let x10 ← (do
            let t ← (pure x2)
            Clj.jvirt call t "io.lacuna.bifurcan.ISet" "linear()" [])
          let x11 ← (do
            let t ← (pure x8)
            Clj.jvirt call t "io.lacuna.bifurcan.IList" "linear()" [])
          let x12 ← (do
            let x13 ← (do
              let t ← (do
                let t ← (pure x6)
                let a0 ← (pure x1)
                Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "out(java.lang.Object)" [a0])
              (Clj.iterV call) t)
            do
              fn_159 call [x5, x7, x10, x11, x13] [])
          (do
            let t ← (do
            let x ← (pure x12)
            let b ← Clj.instanceOfM call "dom_top.core.Return" x
            pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "dom_top.core.Return"))))
            if truthy t then
              do
                let t ← (pure x12)
                Clj.fieldM t "value"
            else
              do
                let x19 ← (pure x12)
                let x20 ← (do
                  let a0 ← (pure x19)
                  let a1 ← (pure (Value.long 0))
                  let a2 ← (pure Value.nil)
                  Clj.nthOrM call a0 a1 a2)
                let x21 ← (do
                  let a0 ← (pure x19)
                  let a1 ← (pure (Value.long 1))
                  let a2 ← (pure Value.nil)
                  Clj.nthOrM call a0 a1 a2)
                do
                  let a0 ← (do
                    let t ← (pure x20)
                    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "forked()" [])
                  let a1 ← (do
                    let t ← (pure x21)
                    Clj.jvirt call t "io.lacuna.bifurcan.IList" "forked()" [])
                  pure (Value.vec [a0, a1])
          )
      else
        do
          let a0 ← (pure x2)
          let a1 ← (pure x8)
          pure (Value.vec [a0, a1])
    ))
    let x22 ← (do
      let a0 ← (pure x9)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x23 ← (do
      let a0 ← (pure x9)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.kw "ready-tasks"))
      let a2 ← (pure x22)
      let a3 ← (pure (Value.kw "running-tasks"))
      let a4 ← (pure x5)
      let a5 ← (pure (Value.kw "dep-graph"))
      let a6 ← (pure x7)
      let a7 ← (pure (Value.kw "effects"))
      let a8 ← (pure x23)
      liftRun ([(a1, a2), (a3, a4), (a5, a6), (a7, a8)].foldlM (fun m (k, v) => Clj.assocV m k v) a0)

def fn_158 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_158_m0 call env args
  | _ => .error (.arity "jepsen.history.task/finish" args.length)

def fn_146_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    let x1 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
    do
      do
        let _ ← (do
          let a0 ← (do
            let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
            let a1 ← (pure x1)
            fn_177 call [] [a0, a1])
          fn_187 call [] [a0])
        Clj.tryV
          (
            do
              let _ ← (do
                let a0 ← (pure (Value.closure 186 []))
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
              fn_184 call [] []
          ))

def fn_146 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_146_m0 call env args
    else .error (.arity "clojure.core/print-str" args.length)

def fn_170_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c2 := env.getD 0 Value.nil
  do
    let x5 ← (pure (Value.long 1))
    let x6 ← (do
      let t ← (pure c2)
      let a0 ← (pure (Value.long 0))
      Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "nth(long)" [a0])
    let rec loop_170_1 (fuel : Nat) (x5 : Value) (x6 : Value) : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          (do
            let t ← (do
            let a0 ← (pure x5)
            let a1 ← (pure (Value.long 5))
            Clj.equivM call a0 a1)
            if truthy t then
              pure x6
            else
              do
                let x7 ← (do
                  let t ← (pure c2)
                  let a0 ← (pure x5)
                  Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "nth(long)" [a0])
                do
                  let a0 ← (do
                    let a0 ← (pure x5)
                    let a0r ← Clj.realize call a0
                    liftRun ((fun x => Clj.uncheckedIntAddV x (Value.long 1)) a0r))
                  let a1 ← ((do
                    let t ← (do
                    let a0 ← (do
                      let t ← (pure x6)
                      Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
                    let a1 ← (do
                      let t ← (pure x7)
                      Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
                    let a0r ← Clj.realize call a0
                    let a1r ← Clj.realize call a1
                    liftRun (Clj.lt a0r a1r))
                    if truthy t then
                      pure x6
                    else
                      pure x7
                  ))
                  loop_170_1 nfuel a0 a1
          )
    loop_170_1 1000000 x5 x6

def fn_170 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_170_m0 call env args
  | _ => .error (.arity "jepsen.history.task$state_queue_claim_task_STAR__BANG_$fn" args.length)

def fn_171_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c9 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let _ ← (liftRun (Clj.externalV "unmodeled call: clojure.pprint/pprint"))
        do
          let a0 ← (pure c9)
          let a0r ← Clj.realize call a0
          liftRun (Clj.strV [a0r])
    )
    []
    (some (
      do
        fn_184 call [] []
    ))

def fn_171 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_171_m0 call env args
  | _ => .error (.arity "jepsen.history.task$state_queue_claim_task_STAR__BANG_$fn" args.length)

def fn_189_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let t ← (pure x0)
    let a0 ← (pure x1)
    Clj.volatileReset t a0

def fn_189 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_189_m0 call env args
  | _ => .error (.arity "clojure.core/vreset!" args.length)

def fn_169_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let t ← (pure x0)
      Clj.fieldM t "ready-tasks")
    do
      let x3 ← (do
        let t ← (pure x2)
        Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
      (do
        let t ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (pure x3)
        Clj.equivM call a0 a1)
        if truthy t then
          do
            let _ ← (do
              let a0 ← (pure x1)
              let a1 ← (pure Value.nil)
              fn_189 call [] [a0, a1])
            pure x0
        else
          do
            let x4 ← ((do
              let t ← (do
              let a0 ← (pure x3)
              let a1 ← (pure (Value.long 5))
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              liftRun (Clj.lt a0r a1r))
              if truthy t then
                do
                  let t ← (pure x2)
                  let a0 ← (pure (Value.long 0))
                  Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "nth(long)" [a0]
              else
                do
                  fn_170 call [x2] []
            ))
            do
              let _ ← ((do
                let t ← (do
                let t ← (do
                  let t ← (pure x0)
                  Clj.fieldM t "running-tasks")
                let a0 ← (pure x4)
                Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0])
                if truthy t then
                  do
                    let x8 ← (do
                      let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.tools.logging/*logger-factory*"))
                      let a1 ← (pure (Value.jobj "clojure.lang.Namespace" [("name", Value.sym "jepsen.history.task")]))
                      call (Value.closure 263 []) [a0, a1])
                    (do
                      let t ← (do
                      let a0 ← (pure x8)
                      let a1 ← (pure (Value.kw "warn"))
                      call (Value.closure 262 []) [a0, a1])
                      if truthy t then
                        liftRun (Clj.externalV "unmodeled call: clojure.tools.logging/log*")
                      else
                        pure Value.nil
                    )
                else
                  pure Value.nil
              ))
              let _ ← ((do
                let t ← (do
                let a0 ← (do
                  let t ← (do
                    let t ← (pure x0)
                    Clj.fieldM t "running-tasks")
                  Clj.jvirt call t "io.lacuna.bifurcan.ISet" "isLinear()" [])
                fn_143 call [] [a0])
                if truthy t then
                  pure Value.nil
                else
                  do
                    let x ← (do
                      let a0 ← (do
                        let a0 ← (pure (Value.str "Assert failed: "))
                        let a1 ← (do
                          let a0 ← (do
                            let a0 ← (pure (Value.sym "not"))
                            let a1 ← (do
                              let a0 ← (pure (Value.sym ".isLinear"))
                              let a1 ← (do
                                let a0 ← (pure (Value.sym ".running-tasks"))
                                let a1 ← (pure (Value.sym "state"))
                                pure (Value.lst [a0, a1]))
                              pure (Value.lst [a0, a1]))
                            pure (Value.lst [a0, a1]))
                          fn_145 call [] [a0])
                        let a0r ← Clj.realize call a0
                        let a1r ← Clj.realize call a1
                        liftRun (Clj.strV [a0r, a1r]))
                      pure (Clj.exceptionV "java.lang.AssertionError" a0))
                    Clj.throwV x
              ))
              let _ ← ((do
                let t ← (do
                let a0 ← (do
                  let t ← (do
                    let t ← (pure x0)
                    Clj.fieldM t "ready-tasks")
                  Clj.jvirt call t "io.lacuna.bifurcan.ISet" "isLinear()" [])
                fn_143 call [] [a0])
                if truthy t then
                  pure Value.nil
                else
                  do
                    let x ← (do
                      let a0 ← (do
                        let a0 ← (pure (Value.str "Assert failed: "))
                        let a1 ← (do
                          let a0 ← (do
                            let a0 ← (pure (Value.sym "not"))
                            let a1 ← (do
                              let a0 ← (pure (Value.sym ".isLinear"))
                              let a1 ← (do
                                let a0 ← (pure (Value.sym ".ready-tasks"))
                                let a1 ← (pure (Value.sym "state"))
                                pure (Value.lst [a0, a1]))
                              pure (Value.lst [a0, a1]))
                            pure (Value.lst [a0, a1]))
                          fn_145 call [] [a0])
                        let a0r ← Clj.realize call a0
                        let a1r ← Clj.realize call a1
                        liftRun (Clj.strV [a0r, a1r]))
                      pure (Clj.exceptionV "java.lang.AssertionError" a0))
                    Clj.throwV x
              ))
              let _ ← (do
                let a0 ← (pure x1)
                let a1 ← (pure x4)
                fn_189 call [] [a0, a1])
              do
                let a0 ← (pure x0)
                let a1 ← (pure (Value.kw "ready-tasks"))
                let a2 ← (do
                  let t ← (pure x2)
                  let a0 ← (pure x4)
                  Clj.jvirt call t "io.lacuna.bifurcan.ISet" "remove(java.lang.Object)" [a0])
                let a3 ← (pure (Value.kw "running-tasks"))
                let a4 ← (do
                  let t ← (do
                    let t ← (pure x0)
                    Clj.fieldM t "running-tasks")
                  let a0 ← (pure x4)
                  Clj.jvirt call t "io.lacuna.bifurcan.ISet" "add(java.lang.Object)" [a0])
                liftRun ([(a1, a2), (a3, a4)].foldlM (fun m (k, v) => Clj.assocV m k v) a0)
      )

def fn_169 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_169_m0 call env args
  | _ => .error (.arity "jepsen.history.task/state-queue-claim-task*!" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 108 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x4 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "b"))
      let a2 ← (do
        let a0 ← (pure x3)
        pure (Value.vec [a0]))
      let a3 ← (pure (Value.closure 109 []))
      fn_172 call [] [a0, a1, a2, a3])
    let x8 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x9 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x10 ← (do
      let a0 ← (pure Value.nil)
      fn_151 call [] [a0])
    let x11 ← (do
      let a0 ← (pure x8)
      let a1 ← (pure x10)
      fn_169 call [] [a0, a1])
    let x12 ← (do
      let a0 ← (do
        let a0 ← (pure x10)
        Clj.derefM call a0)
      fn_152 call [] [a0])
    let x13 ← (do
      let a0 ← (pure x11)
      let a1 ← (pure x3)
      fn_158 call [] [a0, a1])
    let x14 ← (do
      let a0 ← (pure (Value.closure 164 []))
      let a1 ← (do
        let a0 ← (do
          let t ← (pure x13)
          Clj.fieldM t "ready-tasks")
        Clj.seqM call a0)
      let a1r ← Clj.realizeColl call a1
      Clj.mapvV call a0 a1r)
    let x15 ← (do
      let a0 ← (pure x13)
      let a1 ← (pure x10)
      fn_169 call [] [a0, a1])
    let x16 ← (do
      let a0 ← (do
        let a0 ← (pure x10)
        Clj.derefM call a0)
      fn_152 call [] [a0])
    let x17 ← (do
      let a0 ← (pure x15)
      let a1 ← (pure x9)
      fn_158 call [] [a0, a1])
    do
      let a0 ← (pure x14)
      let a1 ← (do
        let a0 ← (pure x9)
        Clj.derefM call a0)
      let a2 ← (do
        let a0 ← (pure x17)
        fn_168 call [] [a0])
      pure (Value.vec [a0, a1, a2])

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_107_m0 call env args
  | _ => .error (.arity "htask/chain" args.length)

def fn_111_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let x ← (do
      let a0 ← (pure (Value.str "boom"))
      let a1 ← (do
        let k0 ← (pure (Value.kw "x"))
        let v0 ← (pure (Value.long 1))
        pure (Value.mapv [(k0, v0)]))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.exInfoV [a0r, a1r]))
    Clj.throwV x

def fn_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_111_m0 call env args
  | _ => .error (.arity "htask$throws$fn" args.length)

def fn_112_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let x6 ← (pure x5)
    let x7 ← (do
      let a0 ← (pure x6)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (pure x7)
      let a0r ← Clj.realize call a0
      liftRun (Clj.inc a0r)

def fn_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_112_m0 call env args
  | _ => .error (.arity "htask$throws$fn" args.length)

def fn_113_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.kw "caught"))
    let a1 ← (do
      let a0 ← (pure x11)
      let a0r ← Clj.realize call a0
      liftRun (Clj.exMessageV a0r))
    pure (Value.vec [a0, a1])

def fn_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_113_m0 call env args
  | _ => .error (.arity "htask$throws$fn" args.length)

def fn_114_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c3 := env.getD 0 Value.nil
  Clj.tryV
    (
      do
        let a0 ← (pure c3)
        Clj.derefM call a0
    )
    [
      ("clojure.lang.ExceptionInfo", fun x14 => (
        do
          let a0 ← (pure x14)
          let a0r ← Clj.realize call a0
          liftRun (Clj.exDataV a0r)
      ))
    ]
    none

def fn_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_114_m0 call env args
  | _ => .error (.arity "htask$throws$fn" args.length)

def fn_115_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c9 := env.getD 0 Value.nil
  Clj.tryV
    (
      do
        let a0 ← (pure c9)
        Clj.derefM call a0
    )
    [
      ("clojure.lang.ExceptionInfo", fun x15 => (
        do
          let a0 ← (pure x15)
          let a0r ← Clj.realize call a0
          liftRun (Clj.exDataV a0r)
      ))
    ]
    none

def fn_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_115_m0 call env args
  | _ => .error (.arity "htask$throws$fn" args.length)

def fn_191_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let _ ← (liftRun (Clj.externalV "unmodeled call: clojure.pprint/pprint"))
        do
          let a0 ← (pure c7)
          let a0r ← Clj.realize call a0
          liftRun (Clj.strV [a0r])
    )
    []
    (some (
      do
        fn_184 call [] []
    ))

def fn_191 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_191_m0 call env args
  | _ => .error (.arity "jepsen.history.task$catch_STAR_$fn" args.length)

def fn_192_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c9 := env.getD 0 Value.nil
  let c10 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let _ ← (liftRun (Clj.externalV "unmodeled call: clojure.pprint/pprint"))
        do
          let a0 ← (pure c10)
          let a0r ← Clj.realize call a0
          liftRun (Clj.strV [a0r])
    )
    []
    (some (
      do
        fn_184 call [] []
    ))

def fn_192 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_192_m0 call env args
  | _ => .error (.arity "jepsen.history.task$catch_STAR_$fn" args.length)

def fn_190_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := args.getD 4 Value.nil
  do
    let _ ← (do
      let x5 ← (do
        let a0 ← (do
          let a0 ← (pure x1)
          let a1 ← (pure Value.nil)
          (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
        fn_143 call [] [a0])
      (do
        let t ← (pure x5)
        if truthy t then
          pure x5
        else
          do
            let x ← (do
              let x6 ← (pure (Value.str "Assert failed"))
              (do
                let t ← (do
                let a0 ← (pure x6)
                fn_199 call [] [a0])
                if truthy t then
                  do
                    let a0 ← (do
                      let a0 ← (pure (Value.str "Assert failed:\n"))
                      let a1 ← (do
                        let x7 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
                        do
                          do
                            let _ ← (do
                              let a0 ← (do
                                let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
                                let a1 ← (pure x7)
                                fn_177 call [] [a0, a1])
                              fn_187 call [] [a0])
                            do
                              fn_191 call [x6, x7] [])
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      liftRun (Clj.strV [a0r, a1r]))
                    let a1 ← (pure x6)
                    let a0r ← Clj.realize call a0
                    let a1r ← Clj.realize call a1
                    liftRun (Clj.exInfoV [a0r, a1r])
                else
                  do
                    let a0 ← (pure x6)
                    pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0)
              ))
            Clj.throwV x
      ))
    let _ ← (do
      let x8 ← (do
        let x ← (pure x3)
        let b ← Clj.instanceOfM call "jepsen.history.task.ITask" x
        pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "jepsen.history.task.ITask"))))
      (do
        let t ← (pure x8)
        if truthy t then
          pure x8
        else
          do
            let x ← (do
              let x9 ← (do
                let a0 ← (pure (Value.str "Dependency must be a task, but got "))
                let a1 ← (do
                  let a0 ← (pure x3)
                  fn_145 call [] [a0])
                let a0r ← Clj.realize call a0
                let a1r ← Clj.realize call a1
                liftRun (Clj.strV [a0r, a1r]))
              (do
                let t ← (do
                let a0 ← (pure x9)
                fn_199 call [] [a0])
                if truthy t then
                  do
                    let a0 ← (do
                      let a0 ← (pure (Value.str "Assert failed:\n"))
                      let a1 ← (do
                        let x10 ← (liftRun (Clj.externalV "unmodeled new java.io.StringWriter"))
                        do
                          do
                            let _ ← (do
                              let a0 ← (do
                                let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*out*")]))
                                let a1 ← (pure x10)
                                fn_177 call [] [a0, a1])
                              fn_187 call [] [a0])
                            do
                              fn_192 call [x9, x10] [])
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      liftRun (Clj.strV [a0r, a1r]))
                    let a1 ← (pure x9)
                    let a0r ← Clj.realize call a0
                    let a1r ← Clj.realize call a1
                    liftRun (Clj.exInfoV [a0r, a1r])
                else
                  do
                    let a0 ← (pure x9)
                    pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0)
              ))
            Clj.throwV x
      ))
    do
      let x11 ← (do
        let a0 ← (do
          let t ← (pure x0)
          Clj.fieldM t "next-task-id")
        let a1 ← (pure x1)
        let a2 ← (pure x2)
        let a3 ← (do
          let t ← (pure x3)
          Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
        let a4 ← (pure x4)
        let a5 ← (do
          let t ← (pure x3)
          Clj.jvirt call t "jepsen.history.task.InternalTask" "output()" [])
        let a6 ← (do
          Clj.promiseV)
        let a7 ← (do
          let t ← (pure x0)
          Clj.fieldM t "executor")
        Clj.newTypeObj "jepsen.history.task.Catch" [("id", a0), ("name", a1), ("data", a2), ("dep-id", a3), ("f", a4), ("input", a5), ("output", a6), ("executor", a7)])
      let x12 ← (do
        let t ← (do
          let t ← (pure x0)
          Clj.fieldM t "dep-graph")
        let a0 ← (pure x11)
        Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "add(java.lang.Object)" [a0])
      let x13 ← (do
        let a0 ← (pure x12)
        let a1 ← (pure x3)
        let a2 ← (pure x11)
        fn_201 call [] [a0, a1, a2])
      let x14 ← (do
        let a0 ← (pure x0)
        let a1 ← (pure x13)
        let a2 ← (pure x11)
        fn_204 call [] [a0, a1, a2])
      pure x14

def fn_190_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x15 := args.getD 0 Value.nil
  let x16 := args.getD 1 Value.nil
  let x17 := args.getD 2 Value.nil
  let x18 := args.getD 3 Value.nil
  do
    let a0 ← (pure x15)
    let a1 ← (pure x16)
    let a2 ← (pure Value.nil)
    let a3 ← (pure x17)
    let a4 ← (pure x18)
    call (Value.closure 190 []) [a0, a1, a2, a3, a4]

def fn_190 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 5 => fn_190_m0 call env args
  | 4 => fn_190_m1 call env args
  | _ => .error (.arity "jepsen.history.task/catch*" args.length)

def fn_156_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  let x3 := args.getD 3 Value.nil
  let x4 := args.getD 4 Value.nil
  do
    let x5 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure x1)
      let a2 ← (pure x2)
      let a3 ← (pure x3)
      let a4 ← (pure x4)
      fn_190 call [] [a0, a1, a2, a3, a4])
    do
      let a0 ← (pure x5)
      let a1 ← (do
        let a0 ← (do
          let t ← (do
            let t ← (pure x5)
            Clj.fieldM t "effects")
          Clj.jvirt call t "io.lacuna.bifurcan.IList" "last()" [])
        let a1 ← (pure (Value.long 1))
        Clj.nthM call a0 a1)
      pure (Value.vec [a0, a1])

def fn_156_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  let x9 := args.getD 3 Value.nil
  do
    let a0 ← (pure x6)
    let a1 ← (pure x7)
    let a2 ← (pure Value.nil)
    let a3 ← (pure x8)
    let a4 ← (pure x9)
    call (Value.closure 156 []) [a0, a1, a2, a3, a4]

def fn_156 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 5 => fn_156_m0 call env args
  | 4 => fn_156_m1 call env args
  | _ => .error (.arity "jepsen.history.task/catch" args.length)

def fn_110_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 111 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x4 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "b"))
      let a2 ← (do
        let a0 ← (pure x3)
        pure (Value.vec [a0]))
      let a3 ← (pure (Value.closure 112 []))
      fn_172 call [] [a0, a1, a2, a3])
    let x8 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x9 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x10 ← (do
      let a0 ← (pure x8)
      let a1 ← (pure (Value.kw "c"))
      let a2 ← (pure x9)
      let a3 ← (pure (Value.closure 113 []))
      fn_156 call [] [a0, a1, a2, a3])
    let x12 ← (do
      let a0 ← (pure x10)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x13 ← (do
      let a0 ← (pure x10)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let _ ← (do
        let a0 ← (pure x3)
        fn_152 call [] [a0])
      let _ ← (do
        let a0 ← (pure x9)
        fn_152 call [] [a0])
      let _ ← (do
        let a0 ← (pure x13)
        fn_152 call [] [a0])
      do
        let a0 ← (do
          fn_114 call [x3] [])
        let a1 ← (do
          fn_115 call [x9] [])
        let a2 ← (do
          let a0 ← (pure x13)
          Clj.derefM call a0)
        pure (Value.vec [a0, a1, a2])

def fn_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_110_m0 call env args
  | _ => .error (.arity "htask/throws" args.length)

def fn_117_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 5)

def fn_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_117_m0 call env args
  | _ => .error (.arity "htask$catch_passes$fn" args.length)

def fn_118_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  pure (Value.kw "nope")

def fn_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_118_m0 call env args
  | _ => .error (.arity "htask$catch_passes$fn" args.length)

def fn_116_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 117 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x4 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "c"))
      let a2 ← (pure x3)
      let a3 ← (pure (Value.closure 118 []))
      fn_156 call [] [a0, a1, a2, a3])
    let x6 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x7 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let _ ← (do
        let a0 ← (pure x3)
        fn_152 call [] [a0])
      let _ ← (do
        let a0 ← (pure x7)
        fn_152 call [] [a0])
      do
        let a0 ← (pure x7)
        Clj.derefM call a0

def fn_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_116_m0 call env args
  | _ => .error (.arity "htask/catch-passes" args.length)

def fn_120_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 1)

def fn_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_120_m0 call env args
  | _ => .error (.arity "htask$cancel$fn" args.length)

def fn_121_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  pure (Value.long 2)

def fn_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_121_m0 call env args
  | _ => .error (.arity "htask$cancel$fn" args.length)

def fn_122_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  pure (Value.long 3)

def fn_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_122_m0 call env args
  | _ => .error (.arity "htask$cancel$fn" args.length)

def fn_154_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  let c2 := env.getD 0 Value.nil
  do
    let t ← (pure c2)
    let a0 ← (pure x5)
    Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "out(java.lang.Object)" [a0]

def fn_154 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_154_m0 call env args
  | _ => .error (.arity "jepsen.history.task$cancel$reify.apply" args.length)

def fn_155_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c6 := env.getD 0 Value.nil
  let c7 := env.getD 1 Value.nil
  let c8 := env.getD 2 Value.nil
  let c10 := env.getD 3 Value.nil
  do
    let x11 ← (pure c6)
    let x12 ← (pure c7)
    let x13 ← (pure c8)
    let rec loop_155_2 (fuel : Nat) (x11 : Value) (x12 : Value) (x13 : Value) : M Value :=
      match fuel with
      | 0 => .error .fuel
      | nfuel + 1 =>
          (do
            let t ← (do
            let a0 ← (do
              let t ← (pure c10)
              (Clj.iterHasNextV call) t)
            fn_143 call [] [a0])
            if truthy t then
              do
                let a0 ← (pure x11)
                let a1 ← (pure x12)
                let a2 ← (pure x13)
                pure (Value.vec [a0, a1, a2])
            else
              do
                let x14 ← (do
                  let t ← (pure c10)
                  (Clj.iterNextV call) t)
                do
                  let a0 ← (do
                    let t ← (pure x11)
                    let a0 ← (pure x14)
                    Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "remove(java.lang.Object)" [a0])
                  let a1 ← (do
                    let t ← (pure x12)
                    let a0 ← (pure x14)
                    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "remove(java.lang.Object)" [a0])
                  let a2 ← (do
                    let t ← (pure x13)
                    let a0 ← (pure x14)
                    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "remove(java.lang.Object)" [a0])
                  loop_155_2 nfuel a0 a1 a2
          )
    loop_155_2 1000000 x11 x12 x13

def fn_155 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_155_m0 call env args
  | _ => .error (.arity "jepsen.history.task$cancel$fn" args.length)

def fn_153_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let t ← (pure x0)
      Clj.fieldM t "dep-graph")
    let x3 ← (do
      let m0 ← (pure (Value.closure 154 [x2]))
      pure (Value.jobj "jepsen.history.task$cancel$reify" [("__reify", Value.mapv [(Value.str "java.util.function.Function/apply", m0)])]))
    (do
      let t ← (do
      let t ← (do
        let t ← (pure x2)
        Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "vertices()" [])
      let a0 ← (pure x1)
      Clj.jvirt call t "io.lacuna.bifurcan.ISet" "contains(java.lang.Object)" [a0])
      if truthy t then
        do
          let x6 ← (do
            let t ← (pure x2)
            Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "linear()" [])
          let x7 ← (do
            let t ← (do
              let t ← (pure x0)
              Clj.fieldM t "ready-tasks")
            Clj.jvirt call t "io.lacuna.bifurcan.ISet" "linear()" [])
          let x8 ← (do
            let t ← (do
              let t ← (pure x0)
              Clj.fieldM t "running-tasks")
            Clj.jvirt call t "io.lacuna.bifurcan.ISet" "linear()" [])
          let x9 ← (do
            let x10 ← (do
              let t ← (do
                let a0 ← (pure x1)
                let a1 ← (pure x3)
                call (Value.closure 1000194 []) [a0, a1])
              (Clj.iterV call) t)
            do
              fn_155 call [x6, x7, x8, x10] [])
          (do
            let t ← (do
            let x ← (pure x9)
            let b ← Clj.instanceOfM call "dom_top.core.Return" x
            pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "dom_top.core.Return"))))
            if truthy t then
              do
                let t ← (pure x9)
                Clj.fieldM t "value"
            else
              do
                let x15 ← (pure x9)
                let x16 ← (do
                  let a0 ← (pure x15)
                  let a1 ← (pure (Value.long 0))
                  let a2 ← (pure Value.nil)
                  Clj.nthOrM call a0 a1 a2)
                let x17 ← (do
                  let a0 ← (pure x15)
                  let a1 ← (pure (Value.long 1))
                  let a2 ← (pure Value.nil)
                  Clj.nthOrM call a0 a1 a2)
                let x18 ← (do
                  let a0 ← (pure x15)
                  let a1 ← (pure (Value.long 2))
                  let a2 ← (pure Value.nil)
                  Clj.nthOrM call a0 a1 a2)
                do
                  let a0 ← (pure x0)
                  let a1 ← (pure (Value.kw "dep-graph"))
                  let a2 ← (do
                    let t ← (pure x16)
                    Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "forked()" [])
                  let a3 ← (pure (Value.kw "ready-tasks"))
                  let a4 ← (do
                    let t ← (pure x17)
                    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "forked()" [])
                  let a5 ← (pure (Value.kw "running-tasks"))
                  let a6 ← (do
                    let t ← (pure x18)
                    Clj.jvirt call t "io.lacuna.bifurcan.ISet" "forked()" [])
                  liftRun ([(a1, a2), (a3, a4), (a5, a6)].foldlM (fun m (k, v) => Clj.assocV m k v) a0)
          )
      else
        pure x0
    )

def fn_153 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_153_m0 call env args
  | _ => .error (.arity "jepsen.history.task/cancel" args.length)

def fn_119_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 120 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x4 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "b"))
      let a2 ← (do
        let a0 ← (pure x3)
        pure (Value.vec [a0]))
      let a3 ← (pure (Value.closure 121 []))
      fn_172 call [] [a0, a1, a2, a3])
    let x6 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x7 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x8 ← (do
      let a0 ← (pure x6)
      let a1 ← (pure (Value.kw "c"))
      let a2 ← (pure (Value.closure 122 []))
      fn_172 call [] [a0, a1, a2])
    let x10 ← (do
      let a0 ← (pure x8)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x11 ← (do
      let a0 ← (pure x8)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x12 ← (do
      let a0 ← (pure x10)
      let a1 ← (pure x3)
      fn_153 call [] [a0, a1])
    do
      let a0 ← (do
        let a0 ← (pure x12)
        let a1 ← (pure x3)
        fn_163 call [] [a0, a1])
      let a1 ← (do
        let a0 ← (pure x12)
        let a1 ← (pure x7)
        fn_163 call [] [a0, a1])
      let a2 ← (do
        let a0 ← (pure x12)
        let a1 ← (pure x11)
        fn_163 call [] [a0, a1])
      let a3 ← (do
        let t ← (do
          let t ← (pure x12)
          Clj.fieldM t "ready-tasks")
        Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
      pure (Value.vec [a0, a1, a2, a3])

def fn_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_119_m0 call env args
  | _ => .error (.arity "htask/cancel" args.length)

def fn_124_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 1)

def fn_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_124_m0 call env args
  | _ => .error (.arity "htask$equality$fn" args.length)

def fn_139_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    Clj.hashM call a0

def fn_139 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_139_m0 call env args
  | _ => .error (.arity "clojure.core/hash" args.length)

def fn_123_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 124 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    do
      let a0 ← (do
        let a0 ← (pure x3)
        let a1 ← (do
          let t ← (pure (Value.closure 166 []))
          let a0 ← (pure (Value.long 0))
          Clj.jvirt call t "clojure.lang.IFn$LO" "invokePrim(long)" [a0])
        Clj.equivM call a0 a1)
      let a1 ← (do
        let a0 ← (pure x3)
        let a1 ← (do
          let t ← (pure (Value.closure 166 []))
          let a0 ← (pure (Value.long 1))
          Clj.jvirt call t "clojure.lang.IFn$LO" "invokePrim(long)" [a0])
        Clj.equivM call a0 a1)
      let a2 ← (do
        let a0 ← (do
          let a0 ← (pure x3)
          fn_139 call [] [a0])
        let a1 ← (do
          let a0 ← (do
            let t ← (pure (Value.closure 166 []))
            let a0 ← (pure (Value.long 0))
            Clj.jvirt call t "clojure.lang.IFn$LO" "invokePrim(long)" [a0])
          fn_139 call [] [a0])
        Clj.equivM call a0 a1)
      let a3 ← (do
        let t ← (do
          let t ← (pure (Value.closure 162 []))
          let a0 ← (pure x2)
          let a1 ← (pure (Value.long 0))
          Clj.jvirt call t "clojure.lang.IFn$OLO" "invokePrim(java.lang.Object,long)" [a0, a1])
        Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
      let a4 ← (do
        let t ← (pure (Value.closure 162 []))
        let a0 ← (pure x2)
        let a1 ← (pure (Value.long 7))
        Clj.jvirt call t "clojure.lang.IFn$OLO" "invokePrim(java.lang.Object,long)" [a0, a1])
      pure (Value.vec [a0, a1, a2, a3, a4])

def fn_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_123_m0 call env args
  | _ => .error (.arity "htask/equality" args.length)

def fn_126_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 1)

def fn_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_126_m0 call env args
  | _ => .error (.arity "htask$claim$fn" args.length)

def fn_127_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  pure (Value.long 2)

def fn_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_127_m0 call env args
  | _ => .error (.arity "htask$claim$fn" args.length)

def fn_125_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 126 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x4 ← (do
      let a0 ← (pure x2)
      let a1 ← (pure (Value.kw "b"))
      let a2 ← (pure (Value.closure 127 []))
      fn_172 call [] [a0, a1, a2])
    let x6 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x7 ← (do
      let a0 ← (pure x4)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x8 ← (do
      let a0 ← (pure Value.nil)
      fn_151 call [] [a0])
    let x9 ← (do
      let a0 ← (pure x6)
      let a1 ← (pure x8)
      fn_169 call [] [a0, a1])
    do
      let a0 ← (do
        let t ← (do
          let a0 ← (pure x8)
          Clj.derefM call a0)
        Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
      let a1 ← (do
        let t ← (do
          let t ← (pure x9)
          Clj.fieldM t "ready-tasks")
        Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
      let a2 ← (do
        let t ← (do
          let t ← (pure x9)
          Clj.fieldM t "running-tasks")
        Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
      pure (Value.vec [a0, a1, a2])

def fn_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_125_m0 call env args
  | _ => .error (.arity "htask/claim" args.length)

def fn_129_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  pure (Value.long 1)

def fn_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_129_m0 call env args
  | _ => .error (.arity "htask$bfs$fn" args.length)

def fn_130_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let c4 := env.getD 0 Value.nil
  do
    let t ← (pure c4)
    let a0 ← (pure x7)
    Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "out(java.lang.Object)" [a0]

def fn_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_130_m0 call env args
  | _ => .error (.arity "htask$bfs$reify.apply" args.length)

def fn_128_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let x0 ← (do
      let a0 ← (do
        fn_167 call [] [])
      let a1 ← (pure (Value.kw "a"))
      let a2 ← (pure (Value.closure 129 []))
      fn_172 call [] [a0, a1, a2])
    let x2 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 0))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x3 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a2 ← (pure Value.nil)
      Clj.nthOrM call a0 a1 a2)
    let x4 ← (do
      let t ← (pure x2)
      Clj.fieldM t "dep-graph")
    let x5 ← (do
      let m0 ← (pure (Value.closure 130 [x4]))
      pure (Value.jobj "htask$bfs$reify" [("__reify", Value.mapv [(Value.str "java.util.function.Function/apply", m0)])]))
    do
      let a0 ← (do
        let t ← (do
          let t ← (pure x4)
          Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "vertices()" [])
        let a0 ← (pure x3)
        Clj.jvirt call t "io.lacuna.bifurcan.Set" "contains(java.lang.Object)" [a0])
      let a1 ← (do
        let a0 ← (pure (Value.closure 164 []))
        let a1 ← (do
          let a0 ← (do
            let a0 ← (pure x3)
            let a1 ← (pure x5)
            call (Value.closure 1000194 []) [a0, a1])
          Clj.seqM call a0)
        let a1r ← Clj.realizeColl call a1
        Clj.mapvV call a0 a1r)
      let a2 ← (do
        let t ← (do
          let t ← (pure x4)
          let a0 ← (pure x3)
          Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "remove(java.lang.Object)" [a0])
        Clj.jvirt call t "io.lacuna.bifurcan.IGraph" "size()" [])
      let a3 ← (do
        let t ← (do
          let t ← (do
            let t ← (do
              let t ← (pure x4)
              Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "linear()" [])
            let a0 ← (pure x3)
            Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "remove(java.lang.Object)" [a0])
          Clj.jvirt call t "io.lacuna.bifurcan.DirectedGraph" "forked()" [])
        Clj.jvirt call t "io.lacuna.bifurcan.IGraph" "size()" [])
      pure (Value.vec [a0, a1, a2, a3])

def fn_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_128_m0 call env args
  | _ => .error (.arity "htask/bfs" args.length)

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
    let a1 ← (pure (Value.closure 178 []))
    call (Value.closure 131 []) [a0, a1]

def fn_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_131_m0 call env args
  | 1 => fn_131_m1 call env args
  | _ => .error (.arity "clojure.core/completing" args.length)

def fn_140_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    (fun a b => liftRun (Clj.identicalRun a b)) a0 a1

def fn_140 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_140_m0 call env args
  | _ => .error (.arity "clojure.core/identical?" args.length)

def fn_142_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  let x5 := args.getD 1 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (pure x5)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.conjV a0r a1r)

def fn_142_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  do
    let a0 ← (pure x6)
    let a0r ← Clj.realize call a0
    liftRun (Clj.persistentV a0r)

def fn_142 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_142_m0 call env args
  | 1 => fn_142_m1 call env args
  | _ => .error (.arity "clojure.core$into$rf" args.length)

def fn_149_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          call (Value.closure 259 []) [a0, a1, a2]
    ))
    do
      let f ← (pure x4)
      let a0 ← (pure x5)
      call f [a0]

def fn_149_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
    call (Value.closure 149 []) [a0, a1, a2, a3]

def fn_149 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 4 => fn_149_m0 call env args
  | 3 => fn_149_m1 call env args
  | _ => .error (.arity "clojure.core/transduce" args.length)

def fn_141_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
        let x3 ← (pure (Value.closure 142 []))
        do
          let a0 ← (pure x1)
          let a1 ← (pure x3)
          let a2 ← (do
            let a0 ← (pure x0)
            let a0r ← Clj.realize call a0
            liftRun (Clj.transientV a0r))
          let a3 ← (pure x2)
          fn_149 call [] [a0, a1, a2, a3]
    else
      do
        let a0 ← (pure x1)
        let a1 ← (pure (Value.closure 15 []))
        let a2 ← (pure x0)
        let a3 ← (pure x2)
        fn_149 call [] [a0, a1, a2, a3]
  )

def fn_141_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_141_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  pure x11

def fn_141_m3 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure (Value.vec [])

def fn_141 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_141_m0 call env args
  | 2 => fn_141_m1 call env args
  | 1 => fn_141_m2 call env args
  | 0 => fn_141_m3 call env args
  | _ => .error (.arity "clojure.core/into" args.length)

def fn_144_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_144 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_144_m0 call env args
  | _ => .error (.arity "clojure.core/not-empty" args.length)

def fn_147_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    (Clj.realizedM call) t

def fn_147 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_147_m0 call env args
  | _ => .error (.arity "clojure.core/realized?" args.length)

def fn_148_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let rec fn_148_m0_loop (fuel : Nat) (x0 : Value) (x1 : Value) : M Value :=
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
                        fn_148_m0_loop nfuel a0 a1
                  )
            else
              pure Value.nil
          )
  fn_148_m0_loop 1000000 x0 x1

def fn_148 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_148_m0 call env args
  | _ => .error (.arity "clojure.core/some" args.length)

def fn_188_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := Value.closure 188 env
  do
    let x ← (pure x0)
    let b ← Clj.instanceOfM call "clojure.lang.IPersistentVector" x
    pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IPersistentVector")))

def fn_188 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_188_m0 call env args
  | _ => .error (.arity "clojure.core/vector?" args.length)

def fn_150_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  (do
    let t ← (do
    let a0 ← (pure x0)
    fn_188 call [] [a0])
    if truthy t then
      (do
        let t ← (do
        let x ← (pure x0)
        let b ← Clj.instanceOfM call "clojure.lang.IObj" x
        pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "clojure.lang.IObj"))))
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

def fn_150 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_150_m0 call env args
  | _ => .error (.arity "clojure.core/vec" args.length)

def fn_161_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x2 := args.getD 0 Value.nil
  let c1 := env.getD 0 Value.nil
  do
    let a0 ← (pure x2)
    let a1 ← (pure c1)
    fn_158 call [] [a0, a1]

def fn_161 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_161_m0 call env args
  | _ => .error (.arity "jepsen.history.task$finish_task_BANG_$fn" args.length)

def fn_198_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c0 := env.getD 0 Value.nil
  let c1 := env.getD 1 Value.nil
  let c2 := env.getD 2 Value.nil
  Clj.tryV
    (
      do
        let _ ← (do
          let t ← (pure c2)
          Clj.lockV t)
        do
          let a0 ← (do
            let t ← (pure c0)
            Clj.fieldM t "state")
          let a1 ← (pure c1)
          Clj.swapV call a0 a1 [] 1000
    )
    []
    (some (
      do
        let t ← (pure c2)
        Clj.unlockV t
    ))

def fn_198 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_198_m0 call env args
  | _ => .error (.arity "jepsen.history.task$txn_BANG_$fn" args.length)

def fn_206_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  let c8 := env.getD 0 Value.nil
  let x11 := Value.closure 206 env
  do
    let _ ← (do
      let a0 ← (pure c8)
      let a1 ← (do
        let t ← (pure x10)
        Clj.fieldM t "effects")
      fn_189 call [] [a0, a1])
    do
      let a0 ← (pure x10)
      let a1 ← (pure (Value.kw "effects"))
      let a2 ← (do
        call (Value.closure 1001444 []) [])
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      liftRun (Clj.assocV a0r a1r a2r)

def fn_206 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_206_m0 call env args
  | _ => .error (.arity "jepsen.history.task$apply_effects_BANG_$claim_effects" args.length)

def fn_205_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (pure x1)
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
      let x5 ← (pure x3)
      do
        let cx ← (pure x5)
        (do
          let ct ← (pure (Value.kw "new-task"))
          if Clj.equiv cx ct then
            pure Value.nil
          else
            (do
              let ct ← (pure (Value.kw "ready-task"))
              if Clj.equiv cx ct then
                do
                  let x6 ← (do
                    let t ← (pure x0)
                    Clj.fieldM t "executor-service")
                  do
                    let t ← (pure x6)
                    let a0 ← (call (Value.closure 207 []) [])
                    (Clj.tpeExecuteV call) t a0
              else
                do
                  let x ← (do
                    let a0 ← (do
                      let a0 ← (pure (Value.str "No matching clause: "))
                      let a1 ← (pure x5)
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      liftRun (Clj.strV [a0r, a1r]))
                    pure (Clj.exceptionV "java.lang.IllegalArgumentException" a0))
                  Clj.throwV x
            )
        )

def fn_205_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x7 := args.getD 0 Value.nil
  do
    let x8 ← (do
      let a0 ← (pure Value.nil)
      fn_151 call [] [a0])
    let x9 ← (do
      let a0 ← (do
        let t ← (pure x7)
        Clj.fieldM t "state")
      let a1 ← (pure (Value.closure 206 [x8]))
      Clj.swapV call a0 a1 [] 1000)
    do
      let x12 ← (do
        let a0 ← (do
          let a0 ← (pure x8)
          Clj.derefM call a0)
        Clj.seqM call a0)
      let x13 ← (pure Value.nil)
      let x14 ← (pure (Value.long 0))
      let x15 ← (pure (Value.long 0))
      let rec loop_205_3 (fuel : Nat) (x12 : Value) (x13 : Value) (x14 : Value) (x15 : Value) : M Value :=
        match fuel with
        | 0 => .error .fuel
        | nfuel + 1 =>
            (do
              let t ← (do
              let a0 ← (pure x15)
              let a1 ← (pure x14)
              let a0r ← Clj.realize call a0
              let a1r ← Clj.realize call a1
              liftRun (Clj.lt a0r a1r))
              if truthy t then
                do
                  let x16 ← (do
                    let t ← (pure x13)
                    let a0 ← (pure x15)
                    Clj.jvirt call t "clojure.lang.Indexed" "nth(int)" [a0])
                  do
                    let _ ← (do
                      let a0 ← (pure x7)
                      let a1 ← (pure x16)
                      call (Value.closure 205 []) [a0, a1])
                    do
                      let a0 ← (pure x12)
                      let a1 ← (pure x13)
                      let a2 ← (pure x14)
                      let a3 ← (do
                        let a0 ← (pure x15)
                        let a0r ← Clj.realize call a0
                        liftRun (Clj.uncheckedIncV a0r))
                      loop_205_3 nfuel a0 a1 a2 a3
              else
                do
                  let x17 ← (do
                    let a0 ← (pure x12)
                    Clj.seqM call a0)
                  (do
                    let t ← (pure x17)
                    if truthy t then
                      do
                        let x18 ← (pure x17)
                        (do
                          let t ← (do
                          let a0 ← (pure x18)
                          fn_176 call [] [a0])
                          if truthy t then
                            do
                              let x19 ← (do
                                let a0 ← (pure x18)
                                fn_174 call [] [a0])
                              do
                                let a0 ← (do
                                  let a0 ← (pure x18)
                                  fn_175 call [] [a0])
                                let a1 ← (pure x19)
                                let a2 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure x19)
                                    Clj.countM call a0)
                                  let a0r ← Clj.realize call a0
                                  liftRun (Clj.intCastV a0r))
                                let a3 ← (do
                                  let a0 ← (pure (Value.long 0))
                                  let a0r ← Clj.realize call a0
                                  liftRun (Clj.intCastV a0r))
                                loop_205_3 nfuel a0 a1 a2 a3
                          else
                            do
                              let x20 ← (do
                                let a0 ← (pure x18)
                                Clj.firstM call a0)
                              do
                                let _ ← (do
                                  let a0 ← (pure x7)
                                  let a1 ← (pure x20)
                                  call (Value.closure 205 []) [a0, a1])
                                do
                                  let a0 ← (do
                                    let a0 ← (pure x18)
                                    Clj.nextM call a0)
                                  let a1 ← (pure Value.nil)
                                  let a2 ← (pure (Value.long 0))
                                  let a3 ← (pure (Value.long 0))
                                  loop_205_3 nfuel a0 a1 a2 a3
                        )
                    else
                      pure Value.nil
                  )
            )
      loop_205_3 1000000 x12 x13 x14 x15

def fn_205 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_205_m0 call env args
  | 1 => fn_205_m1 call env args
  | _ => .error (.arity "jepsen.history.task/apply-effects!" args.length)

def fn_197_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let t ← (do
        let t ← (pure x0)
        Clj.fieldM t "queue")
      Clj.fieldM t "lock")
    let x3 ← (do
      fn_198 call [x0, x1, x2] [])
    do
      let _ ← (do
        let a0 ← (pure x0)
        fn_205 call [] [a0])
      pure x3

def fn_197 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_197_m0 call env args
  | _ => .error (.arity "jepsen.history.task/txn!" args.length)

def fn_160_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure (Value.closure 161 [x1]))
    fn_197 call [] [a0, a1]

def fn_160 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_160_m0 call env args
  | _ => .error (.arity "jepsen.history.task/finish-task!" args.length)

def fn_162_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let x2 ← (do
      let t ← (pure x0)
      Clj.fieldM t "dep-graph")
    let x3 ← (do
      let t ← (pure x2)
      let a0 ← (do
        let t ← (pure (Value.closure 166 []))
        let a0 ← (pure x1)
        Clj.jvirt call t "clojure.lang.IFn$LO" "invokePrim(long)" [a0])
      Clj.jvirt call t "io.lacuna.bifurcan.IGraph" "indexOf(java.lang.Object)" [a0])
    (do
      let t ← (do
      let t ← (pure x3)
      Clj.jvirt call t "java.util.OptionalLong" "isPresent()" [])
      if truthy t then
        do
          let t ← (pure x2)
          let a0 ← (do
            let t ← (pure x3)
            Clj.jvirt call t "java.util.OptionalLong" "getAsLong()" [])
          Clj.jvirt call t "io.lacuna.bifurcan.IGraph" "nth(long)" [a0]
      else
        pure Value.nil
    )

def fn_162 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_162_m0 call env args
  | _ => .error (.arity "jepsen.history.task/get-task" args.length)

def fn_164_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let t ← (pure x1)
    Clj.jvirt call t "jepsen.history.task.ITask" "id()" []

def fn_164 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_164_m0 call env args
  | _ => .error (.arity "jepsen.history.task/id" args.length)

def fn_166_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure Value.nil)
    let a2 ← (pure Value.nil)
    let a3 ← (pure Value.nil)
    let a4 ← (pure Value.nil)
    let a5 ← (pure Value.nil)
    let a6 ← (pure Value.nil)
    let a7 ← (pure Value.nil)
    Clj.newTypeObj "jepsen.history.task.Task" [("id", a0), ("name", a1), ("data", a2), ("dep-ids", a3), ("f", a4), ("inputs", a5), ("output", a6), ("executor", a7)]

def fn_166 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_166_m0 call env args
  | _ => .error (.arity "jepsen.history.task/pseudotask" args.length)

def fn_178_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure x0

def fn_178 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_178_m0 call env args
  | _ => .error (.arity "clojure.core/identity" args.length)

def fn_200_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_200 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_200_m0 call env args
  | _ => .error (.arity "clojure.core/pr-on" args.length)

def fn_185_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := if args.length > 1 then Value.lst (args.drop 1) else Value.nil
  liftRun (Clj.externalV "unsupported: line None: unsupported constant char")

def fn_185_m1 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x4 := args.getD 0 Value.nil
  do
    let a0 ← (pure x4)
    let a1 ← (liftRun (Clj.externalV "unmodeled var: clojure.core/*out*"))
    fn_200 call [] [a0, a1]

def fn_185_m2 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  pure Value.nil

def fn_185 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_185_m1 call env args
  | 0 => fn_185_m2 call env args
  | _ => if args.length ≥ 1 then fn_185_m0 call env args
    else .error (.arity "clojure.core/pr" args.length)

def fn_186_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := if args.length > 0 then Value.lst (args.drop 0) else Value.nil
  do
    do
      let _ ← (do
        let a0 ← (do
          let a0 ← (pure (Value.jobj "clojure.lang.Var" [("name", Value.str "clojure.core/*print-readably*")]))
          let a1 ← (pure Value.nil)
          fn_177 call [] [a0, a1])
        fn_187 call [] [a0])
      Clj.tryV
        (
          do
            let a0 ← (pure (Value.closure 185 []))
            let a1 ← (pure x0)
            let a1r ← Clj.realizeColl call a1
            Clj.applyV call a0 [] a1r
        )
        []
        (some (
          do
            fn_184 call [] []
        ))

def fn_186 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | _ => if args.length ≥ 0 then fn_186_m0 call env args
    else .error (.arity "clojure.core/print" args.length)

def fn_208_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  pure Value.nil

def fn_208 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_208_m0 call env args
  | _ => .error (.arity "jepsen.history.task$reify.run" args.length)

def fn_207_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  do
    let m0 ← (pure (Value.closure 208 []))
    pure (Value.jobj "jepsen.history.task$reify" [("__reify", Value.mapv [(Value.str "java.lang.Runnable/run", m0)])])

def fn_207 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_207_m0 call env args
  | _ => .error (.arity "jepsen.history.task/void-runnable" args.length)

def fn_209_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
      fn_149 call [] [a0, a1, a2, a3]

def fn_209 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_209_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.reduce" args.length)

def fn_210_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_210 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_210_m0 call env args
  | _ => .error (.arity "clojure.core.Eduction.iterator" args.length)

def fn_211_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_211 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_211_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.deref" args.length)

def fn_212_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_212 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_212_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.deref" args.length)

def fn_213_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_213 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_213_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.invoke" args.length)

def fn_214_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_214 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_214_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.isRealized" args.length)

def fn_215_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_215 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_215_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.deliverThrow" args.length)

def fn_216_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_216 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_216_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.equals" args.length)

def fn_217_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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
          fn_145 call [] [a0])
        let a4 ← (pure (Value.str "}"))
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        let a2r ← Clj.realize call a2
        let a3r ← Clj.realize call a3
        let a4r ← Clj.realize call a4
        liftRun (Clj.strV [a0r, a1r, a2r, a3r, a4r])

def fn_217 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_217_m0 call env args
  | _ => .error (.arity "dom_top.core.ExPromise.toString" args.length)

def fn_218_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x1)
      Clj.fieldM t "value")
    do
      let a0 ← (pure (Value.str "(Return. "))
      let a1 ← (do
        let a0 ← (pure x0)
        fn_145 call [] [a0])
      let a2 ← (pure (Value.str ")"))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      liftRun (Clj.strV [a0r, a1r, a2r])

def fn_218 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_218_m0 call env args
  | _ => .error (.arity "dom_top.core.Return.toString" args.length)

def fn_219_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x17 := args.getD 0 Value.nil
  let x18 := args.getD 1 Value.nil
  let x19 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x17)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x17)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x17)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x17)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x17)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x17)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x17)
      Clj.fieldM t "executor")
    do
      let x20 ← (do
        let t ← (pure x6)
        let a0 ← (pure x18)
        let a1 ← (pure x19)
        Clj.jvirt call t "clojure.lang.IBlockingDeref" "deref(long,java.lang.Object)" [a0, a1])
      (do
        let t ← (do
        let a0 ← (pure x19)
        let a1 ← (pure x20)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
        if truthy t then
          pure x20
        else
          (do
            let t ← (do
            let x ← (pure x20)
            let b ← Clj.instanceOfM call "java.lang.Throwable" x
            pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Throwable"))))
            if truthy t then
              do
                let x ← (pure x20)
                Clj.throwV x
            else
              (do
                let t ← (pure (Value.bool true))
                if truthy t then
                  pure x20
                else
                  pure Value.nil
              )
          )
      )

def fn_219 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_219_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.deref" args.length)

def fn_220_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x24 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x24)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x24)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x24)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x24)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x24)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x24)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x24)
      Clj.fieldM t "executor")
    do
      let x25 ← (do
        let a0 ← (pure x6)
        Clj.derefM call a0)
      (do
        let t ← (do
        let x ← (pure x25)
        let b ← Clj.instanceOfM call "java.lang.Throwable" x
        pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Throwable"))))
        if truthy t then
          do
            let x ← (pure x25)
            Clj.throwV x
        else
          pure x25
      )

def fn_220 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_220_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.deref" args.length)

def fn_221_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x22 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x22)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x22)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x22)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x22)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x22)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x22)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x22)
      Clj.fieldM t "executor")
    do
      let t ← (pure x6)
      (Clj.realizedM call) t

def fn_221 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_221_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.isRealized" args.length)

def fn_222_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let x13 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x12)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x12)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x12)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x12)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x12)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x12)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x12)
      Clj.fieldM t "executor")
    do
      let x14 ← (do
        let a0 ← (pure x12)
        let a1 ← (pure x13)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      (do
        let t ← (pure x14)
        if truthy t then
          pure x14
        else
          do
            let x15 ← (do
              let x ← (pure x13)
              let b ← Clj.instanceOfM call "jepsen.history.task.ITask" x
              pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "jepsen.history.task.ITask"))))
            (do
              let t ← (pure x15)
              if truthy t then
                do
                  let a0 ← (pure x0)
                  let a1 ← (do
                    let t ← (pure x13)
                    Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
                  Clj.equivM call a0 a1
              else
                pure x15
            )
      )

def fn_222 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_222_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.equals" args.length)

def fn_223_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x23 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x23)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x23)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x23)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x23)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x23)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x23)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x23)
      Clj.fieldM t "executor")
    do
      let a0 ← (pure x0)
      fn_139 call [] [a0]

def fn_223 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_223_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.hashCode" args.length)

def fn_224_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x16)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x16)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x16)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x16)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x16)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x16)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x16)
      Clj.fieldM t "executor")
    do
      let a0 ← (pure (Value.str "(Catch "))
      let a1 ← (pure x0)
      let a2 ← (pure (Value.str " "))
      let a3 ← (do
        let a0 ← (pure x1)
        fn_145 call [] [a0])
      let a4 ← ((do
        let t ← (pure x2)
        if truthy t then
          do
            let a0 ← (pure (Value.str " "))
            let a1 ← (do
              let a0 ← (pure x2)
              fn_145 call [] [a0])
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.strV [a0r, a1r])
        else
          pure Value.nil
      ))
      let a5 ← (pure (Value.str " ["))
      let a6 ← (pure x3)
      let a7 ← (pure (Value.str "])"))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      let a3r ← Clj.realize call a3
      let a4r ← Clj.realize call a4
      let a5r ← Clj.realize call a5
      let a6r ← Clj.realize call a6
      let a7r ← Clj.realize call a7
      liftRun (Clj.strV [a0r, a1r, a2r, a3r, a4r, a5r, a6r, a7r])

def fn_224 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_224_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.toString" args.length)

def fn_226_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c7 := env.getD 0 Value.nil
  let c26 := env.getD 1 Value.nil
  Clj.tryV
    (
      (do
        let t ← (pure c7)
        if truthy t then
          do
            let a0 ← (pure c7)
            let a1 ← (pure c26)
            fn_160 call [] [a0, a1]
        else
          pure Value.nil
      )
    )
    [
      ("java.lang.Throwable", fun x29 => (
        do
          let x30 ← (do
            let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.tools.logging/*logger-factory*"))
            let a1 ← (pure (Value.jobj "clojure.lang.Namespace" [("name", Value.sym "jepsen.history.task")]))
            call (Value.closure 263 []) [a0, a1])
          (do
            let t ← (do
            let a0 ← (pure x30)
            let a1 ← (pure (Value.kw "fatal"))
            call (Value.closure 262 []) [a0, a1])
            if truthy t then
              do
                let x31 ← (pure x29)
                (do
                  let t ← (do
                  let x ← (pure x31)
                  let b ← Clj.instanceOfM call "java.lang.Throwable" x
                  pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Throwable"))))
                  if truthy t then
                    liftRun (Clj.externalV "unmodeled call: clojure.tools.logging/log*")
                  else
                    liftRun (Clj.externalV "unmodeled call: clojure.tools.logging/log*")
                )
            else
              pure Value.nil
          )
      ))
    ]
    none

def fn_226 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_226_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch$fn" args.length)

def fn_225_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x26 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x26)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x26)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x26)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x26)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x26)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x26)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x26)
      Clj.fieldM t "executor")
    Clj.tryV
      (
        do
          let x28 ← (do
            let a0 ← (do
              let t ← (pure x26)
              Clj.fieldM t "input")
            Clj.derefM call a0)
          do
            let _ ← (do
              let t ← (pure x26)
              let v ← (pure Value.nil)
              let _ ← Clj.setF t "input" v
              pure v)
            do
              let a0 ← (pure x6)
              let a1 ← ((do
                let t ← (do
                let x ← (pure x28)
                let b ← Clj.instanceOfM call "java.lang.Throwable" x
                pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Throwable"))))
                if truthy t then
                  do
                    let f ← (pure x4)
                    let a0 ← (pure x28)
                    call f [a0]
                else
                  pure x28
              ))
              Clj.deliverV a0 a1
      )
      [
        ("java.lang.Throwable", fun x27 => (
          do
            let a0 ← (pure x6)
            let a1 ← (pure x27)
            Clj.deliverV a0 a1
        ))
      ]
      (some (
        do
          fn_226 call [x7, x26] []
      ))

def fn_225 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_225_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.run" args.length)

def fn_227_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x21 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x21)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x21)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x21)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x21)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x21)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x21)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x21)
      Clj.fieldM t "executor")
    pure x2

def fn_227 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_227_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.data" args.length)

def fn_228_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x32 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x32)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x32)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x32)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x32)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x32)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x32)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x32)
      Clj.fieldM t "executor")
    do
      let a0 ← (pure x3)
      pure (Value.vec [a0])

def fn_228 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_228_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.dep_ids" args.length)

def fn_229_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x9)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x9)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x9)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x9)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x9)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x9)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x9)
      Clj.fieldM t "executor")
    pure x0

def fn_229 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_229_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.id" args.length)

def fn_230_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x10)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x10)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x10)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x10)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x10)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x10)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x10)
      Clj.fieldM t "executor")
    pure x1

def fn_230 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_230_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.name" args.length)

def fn_231_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x11)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x11)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x11)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x11)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x11)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x11)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x11)
      Clj.fieldM t "executor")
    do
      let a0 ← (pure x6)
      fn_147 call [] [a0]

def fn_231 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_231_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.ran_QMARK_" args.length)

def fn_232_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x8)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x8)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x8)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x8)
      Clj.fieldM t "dep-id")
    let x4 ← (do
      let t ← (pure x8)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x8)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x8)
      Clj.fieldM t "executor")
    pure x6

def fn_232 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_232_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Catch.output" args.length)

def fn_233_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x15 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x15)
      Clj.fieldM t "state")
    let x1 ← (do
      let t ← (pure x15)
      Clj.fieldM t "lock")
    let x2 ← (do
      let t ← (pure x15)
      Clj.fieldM t "not-empty")
    do
      let a0 ← (pure (Value.long 0))
      let a1 ← (do
        let t ← (pure x15)
        Clj.jvirt call t "java.util.Collection" "size()" [])
      Clj.equivM call a0 a1

def fn_233 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_233_m0 call env args
  | _ => .error (.arity "jepsen.history.task.StateQueue.isEmpty" args.length)

def fn_234_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x14 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x14)
      Clj.fieldM t "state")
    let x1 ← (do
      let t ← (pure x14)
      Clj.fieldM t "lock")
    let x2 ← (do
      let t ← (pure x14)
      Clj.fieldM t "not-empty")
    do
      let t ← (do
        let t ← (do
          let a0 ← (pure x0)
          Clj.derefM call a0)
        Clj.fieldM t "ready-tasks")
      Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" []

def fn_234 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_234_m0 call env args
  | _ => .error (.arity "jepsen.history.task.StateQueue.size" args.length)

def fn_236_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c1 := env.getD 0 Value.nil
  let c2 := env.getD 1 Value.nil
  Clj.tryV
    (
      do
        let _ ← (do
          let t ← (pure c1)
          Clj.lockV t)
        do
          let t ← (pure c2)
          Clj.condSignalV t
    )
    []
    (some (
      do
        let t ← (pure c1)
        Clj.unlockV t
    ))

def fn_236 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_236_m0 call env args
  | _ => .error (.arity "jepsen.history.task.StateQueue$fn" args.length)

def fn_235_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x3)
      Clj.fieldM t "state")
    let x1 ← (do
      let t ← (pure x3)
      Clj.fieldM t "lock")
    let x2 ← (do
      let t ← (pure x3)
      Clj.fieldM t "not-empty")
    do
      let _ ← (do
        fn_236 call [x1, x2] [])
      pure (Value.bool true)

def fn_235 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_235_m0 call env args
  | _ => .error (.arity "jepsen.history.task.StateQueue.offer" args.length)

def fn_237_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x6 := args.getD 0 Value.nil
  let x7 := args.getD 1 Value.nil
  let x8 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x6)
      Clj.fieldM t "state")
    let x1 ← (do
      let t ← (pure x6)
      Clj.fieldM t "lock")
    let x2 ← (do
      let t ← (pure x6)
      Clj.fieldM t "not-empty")
    do
      let x9 ← (do
        let a0 ← (pure Value.nil)
        fn_151 call [] [a0])
      Clj.tryV
        (
          do
            let _ ← (do
              let t ← (pure x1)
              Clj.lockV t)
            do
              let x10 ← (do
                let t ← (pure x8)
                let a0 ← (pure x7)
                Clj.timeUnitToNanosV t a0)
              let rec loop_237_4 (fuel : Nat) (x10 : Value) : M Value :=
                match fuel with
                | 0 => .error .fuel
                | nfuel + 1 =>
                    do
                      let x11 ← (do
                        let a0 ← (pure x0)
                        let a1 ← (pure (Value.closure 169 []))
                        let a2 ← (pure x9)
                        Clj.swapV call a0 a1 [a2] 1000)
                      do
                        let x12 ← (do
                          let a0 ← (pure x9)
                          Clj.derefM call a0)
                        (do
                          let t ← (pure x12)
                          if truthy t then
                            do
                              let x13 ← (pure x12)
                              do
                                let _ ← ((do
                                  let t ← (do
                                  let a0 ← (pure (Value.long 0))
                                  let a1 ← (do
                                    let t ← (do
                                      let t ← (pure x11)
                                      Clj.fieldM t "ready-tasks")
                                    Clj.jvirt call t "io.lacuna.bifurcan.ICollection" "size()" [])
                                  let a0r ← Clj.realize call a0
                                  let a1r ← Clj.realize call a1
                                  liftRun (Clj.lt a0r a1r))
                                  if truthy t then
                                    do
                                      let t ← (pure x2)
                                      Clj.condSignalV t
                                  else
                                    pure Value.nil
                                ))
                                pure x13
                          else
                            (do
                              let t ← (do
                              let a0 ← (pure (Value.long 0))
                              let a1 ← (pure x10)
                              let a0r ← Clj.realize call a0
                              let a1r ← Clj.realize call a1
                              liftRun (Clj.lt a0r a1r))
                              if truthy t then
                                do
                                  let a0 ← (do
                                    let t ← (pure x2)
                                    let a0 ← (pure x10)
                                    Clj.condAwaitNanosV t a0)
                                  loop_237_4 nfuel a0
                              else
                                pure Value.nil
                            )
                        )
              loop_237_4 1000000 x10
        )
        []
        (some (
          do
            let t ← (pure x1)
            Clj.unlockV t
        ))

def fn_237 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_237_m0 call env args
  | _ => .error (.arity "jepsen.history.task.StateQueue.poll" args.length)

def fn_238_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x5 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x5)
      Clj.fieldM t "state")
    let x1 ← (do
      let t ← (pure x5)
      Clj.fieldM t "lock")
    let x2 ← (do
      let t ← (pure x5)
      Clj.fieldM t "not-empty")
    do
      let t ← (pure x5)
      let a0 ← (pure (Value.long 9223372036854775807))
      let a1 ← (pure (Clj.timeUnitV "NANOSECONDS"))
      Clj.jvirt call t "java.util.concurrent.BlockingQueue" "poll(long,java.util.concurrent.TimeUnit)" [a0, a1]

def fn_238 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_238_m0 call env args
  | _ => .error (.arity "jepsen.history.task.StateQueue.take" args.length)

def fn_239_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x17 := args.getD 0 Value.nil
  let x18 := args.getD 1 Value.nil
  let x19 := args.getD 2 Value.nil
  do
    let x0 ← (do
      let t ← (pure x17)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x17)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x17)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x17)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x17)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x17)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x17)
      Clj.fieldM t "executor")
    do
      let x20 ← (do
        let t ← (pure x6)
        let a0 ← (pure x18)
        let a1 ← (pure x19)
        Clj.jvirt call t "clojure.lang.IBlockingDeref" "deref(long,java.lang.Object)" [a0, a1])
      (do
        let t ← (do
        let a0 ← (pure x19)
        let a1 ← (pure x20)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
        if truthy t then
          pure x20
        else
          (do
            let t ← (do
            let x ← (pure x20)
            let b ← Clj.instanceOfM call "java.lang.Throwable" x
            pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Throwable"))))
            if truthy t then
              do
                let x ← (pure x20)
                Clj.throwV x
            else
              (do
                let t ← (pure (Value.bool true))
                if truthy t then
                  pure x20
                else
                  pure Value.nil
              )
          )
      )

def fn_239 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_239_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.deref" args.length)

def fn_240_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x24 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x24)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x24)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x24)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x24)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x24)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x24)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x24)
      Clj.fieldM t "executor")
    do
      let x25 ← (do
        let a0 ← (pure x6)
        Clj.derefM call a0)
      (do
        let t ← (do
        let x ← (pure x25)
        let b ← Clj.instanceOfM call "java.lang.Throwable" x
        pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Throwable"))))
        if truthy t then
          do
            let x ← (pure x25)
            Clj.throwV x
        else
          pure x25
      )

def fn_240 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_240_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.deref" args.length)

def fn_241_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x22 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x22)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x22)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x22)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x22)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x22)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x22)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x22)
      Clj.fieldM t "executor")
    do
      let t ← (pure x6)
      (Clj.realizedM call) t

def fn_241 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_241_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.isRealized" args.length)

def fn_242_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x12 := args.getD 0 Value.nil
  let x13 := args.getD 1 Value.nil
  do
    let x0 ← (do
      let t ← (pure x12)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x12)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x12)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x12)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x12)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x12)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x12)
      Clj.fieldM t "executor")
    do
      let x14 ← (do
        let a0 ← (pure x12)
        let a1 ← (pure x13)
        (fun a b => liftRun (Clj.identicalRun a b)) a0 a1)
      (do
        let t ← (pure x14)
        if truthy t then
          pure x14
        else
          do
            let x15 ← (do
              let x ← (pure x13)
              let b ← Clj.instanceOfM call "jepsen.history.task.ITask" x
              pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "jepsen.history.task.ITask"))))
            (do
              let t ← (pure x15)
              if truthy t then
                do
                  let a0 ← (pure x0)
                  let a1 ← (do
                    let t ← (pure x13)
                    Clj.jvirt call t "jepsen.history.task.ITask" "id()" [])
                  Clj.equivM call a0 a1
              else
                pure x15
            )
      )

def fn_242 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_242_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.equals" args.length)

def fn_243_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x23 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x23)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x23)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x23)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x23)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x23)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x23)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x23)
      Clj.fieldM t "executor")
    do
      let a0 ← (pure x0)
      fn_139 call [] [a0]

def fn_243 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_243_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.hashCode" args.length)

def fn_244_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x16 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x16)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x16)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x16)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x16)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x16)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x16)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x16)
      Clj.fieldM t "executor")
    do
      let a0 ← (pure (Value.str "(Task "))
      let a1 ← (pure x0)
      let a2 ← (pure (Value.str " "))
      let a3 ← (do
        let a0 ← (pure x1)
        fn_145 call [] [a0])
      let a4 ← ((do
        let t ← (pure x2)
        if truthy t then
          do
            let a0 ← (pure (Value.str " "))
            let a1 ← (do
              let a0 ← (pure x2)
              fn_145 call [] [a0])
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.strV [a0r, a1r])
        else
          pure Value.nil
      ))
      let a5 ← ((do
        let t ← (do
        let a0 ← (pure (Value.long 0))
        let a1 ← (do
          let a0 ← (pure x3)
          Clj.alengthM a0)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.lt a0r a1r))
        if truthy t then
          do
            let a0 ← (pure (Value.str " "))
            let a1 ← (do
              let a0 ← (do
                let a0 ← (pure x3)
                fn_150 call [] [a0])
              fn_145 call [] [a0])
            let a0r ← Clj.realize call a0
            let a1r ← Clj.realize call a1
            liftRun (Clj.strV [a0r, a1r])
        else
          pure Value.nil
      ))
      let a6 ← (pure (Value.str ")"))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      let a2r ← Clj.realize call a2
      let a3r ← Clj.realize call a3
      let a4r ← Clj.realize call a4
      let a5r ← Clj.realize call a5
      let a6r ← Clj.realize call a6
      liftRun (Clj.strV [a0r, a1r, a2r, a3r, a4r, a5r, a6r])

def fn_244 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_244_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.toString" args.length)

def fn_246_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let c7 := env.getD 0 Value.nil
  let c26 := env.getD 1 Value.nil
  Clj.tryV
    (
      (do
        let t ← (pure c7)
        if truthy t then
          do
            let a0 ← (pure c7)
            let a1 ← (pure c26)
            fn_160 call [] [a0, a1]
        else
          pure Value.nil
      )
    )
    [
      ("java.lang.Throwable", fun x33 => (
        do
          let x34 ← (do
            let a0 ← (liftRun (Clj.externalV "unmodeled var: clojure.tools.logging/*logger-factory*"))
            let a1 ← (pure (Value.jobj "clojure.lang.Namespace" [("name", Value.sym "jepsen.history.task")]))
            call (Value.closure 263 []) [a0, a1])
          (do
            let t ← (do
            let a0 ← (pure x34)
            let a1 ← (pure (Value.kw "fatal"))
            call (Value.closure 262 []) [a0, a1])
            if truthy t then
              do
                let x35 ← (pure x33)
                (do
                  let t ← (do
                  let x ← (pure x35)
                  let b ← Clj.instanceOfM call "java.lang.Throwable" x
                  pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Throwable"))))
                  if truthy t then
                    liftRun (Clj.externalV "unmodeled call: clojure.tools.logging/log*")
                  else
                    liftRun (Clj.externalV "unmodeled call: clojure.tools.logging/log*")
                )
            else
              pure Value.nil
          )
      ))
    ]
    none

def fn_246 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 0 => fn_246_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task$fn" args.length)

def fn_245_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x26 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x26)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x26)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x26)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x26)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x26)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x26)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x26)
      Clj.fieldM t "executor")
    Clj.tryV
      (
        do
          let x28 ← (do
            let a0 ← (do
              let t ← (pure x26)
              Clj.fieldM t "inputs")
            Clj.alengthM a0)
          let x29 ← (do
            let a0 ← (pure x28)
            Clj.arrayOfM call "java.lang.Object" Value.nil a0)
          do
            let _ ← (do
              let x30 ← (pure (Value.long 0))
              let rec loop_245_5 (fuel : Nat) (x30 : Value) : M Value :=
                match fuel with
                | 0 => .error .fuel
                | nfuel + 1 =>
                    (do
                      let t ← (do
                      let a0 ← (pure x30)
                      let a1 ← (pure x28)
                      let a0r ← Clj.realize call a0
                      let a1r ← Clj.realize call a1
                      liftRun (Clj.lt a0r a1r))
                      if truthy t then
                        do
                          let _ ← (do
                            let x31 ← (do
                              let a0 ← (do
                                let a0 ← (do
                                  let t ← (pure x26)
                                  Clj.fieldM t "inputs")
                                let a1 ← (do
                                  let a0 ← (pure x30)
                                  let a0r ← Clj.realize call a0
                                  liftRun (Clj.intCastV a0r))
                                Clj.agetM a0 a1)
                              Clj.derefM call a0)
                            do
                              let _ ← ((do
                                let t ← (do
                                let x ← (pure x31)
                                let b ← Clj.instanceOfM call "java.lang.Throwable" x
                                pure (Value.bool (Clj.truthy b || (!(x matches .nil) && JGenBifurcan.isSub (Java.classOf x) "java.lang.Throwable"))))
                                if truthy t then
                                  do
                                    let x ← (pure x31)
                                    Clj.throwV x
                                else
                                  pure Value.nil
                              ))
                              do
                                let a0 ← (pure x29)
                                let a1 ← (do
                                  let a0 ← (pure x30)
                                  let a0r ← Clj.realize call a0
                                  liftRun (Clj.intCastV a0r))
                                let a2 ← (pure x31)
                                Clj.asetM a0 a1 a2)
                          do
                            let a0 ← (do
                              let a0 ← (pure x30)
                              let a0r ← Clj.realize call a0
                              liftRun ((fun x => Clj.uncheckedIntAddV x (Value.long 1)) a0r))
                            loop_245_5 nfuel a0
                      else
                        pure Value.nil
                    )
              loop_245_5 1000000 x30)
            let _ ← (do
              let t ← (pure x26)
              let v ← (pure Value.nil)
              let _ ← Clj.setF t "inputs" v
              pure v)
            do
              let x32 ← (do
                let f ← (pure x4)
                let a0 ← (do
                  let a0 ← (pure x29)
                  fn_150 call [] [a0])
                call f [a0])
              do
                let a0 ← (pure x6)
                let a1 ← (pure x32)
                Clj.deliverV a0 a1
      )
      [
        ("java.lang.Throwable", fun x27 => (
          do
            let a0 ← (pure x6)
            let a1 ← (pure x27)
            Clj.deliverV a0 a1
        ))
      ]
      (some (
        do
          fn_246 call [x7, x26] []
      ))

def fn_245 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_245_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.run" args.length)

def fn_247_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x21 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x21)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x21)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x21)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x21)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x21)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x21)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x21)
      Clj.fieldM t "executor")
    pure x2

def fn_247 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_247_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.data" args.length)

def fn_248_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x36 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x36)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x36)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x36)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x36)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x36)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x36)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x36)
      Clj.fieldM t "executor")
    do
      let a0 ← (pure x3)
      fn_150 call [] [a0]

def fn_248 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_248_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.dep_ids" args.length)

def fn_249_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x9 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x9)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x9)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x9)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x9)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x9)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x9)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x9)
      Clj.fieldM t "executor")
    pure x0

def fn_249 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_249_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.id" args.length)

def fn_250_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x10 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x10)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x10)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x10)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x10)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x10)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x10)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x10)
      Clj.fieldM t "executor")
    pure x1

def fn_250 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_250_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.name" args.length)

def fn_251_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x11 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x11)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x11)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x11)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x11)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x11)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x11)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x11)
      Clj.fieldM t "executor")
    do
      let a0 ← (pure x6)
      fn_147 call [] [a0]

def fn_251 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_251_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.ran_QMARK_" args.length)

def fn_252_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  do
    let x0 ← (do
      let t ← (pure x8)
      Clj.fieldM t "id")
    let x1 ← (do
      let t ← (pure x8)
      Clj.fieldM t "name")
    let x2 ← (do
      let t ← (pure x8)
      Clj.fieldM t "data")
    let x3 ← (do
      let t ← (pure x8)
      Clj.fieldM t "dep-ids")
    let x4 ← (do
      let t ← (pure x8)
      Clj.fieldM t "f")
    let x6 ← (do
      let t ← (pure x8)
      Clj.fieldM t "output")
    let x7 ← (do
      let t ← (pure x8)
      Clj.fieldM t "executor")
    pure x6

def fn_252 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_252_m0 call env args
  | _ => .error (.arity "jepsen.history.task.Task.output" args.length)

def fn_253_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.util.Date" "getTime()" []

def fn_253 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_253_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_254_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let t ← (pure x0)
    Clj.jvirt call t "java.time.Instant" "toEpochMilli()" []

def fn_254 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_254_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_255_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  pure x2

def fn_255 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_255_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_257_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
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

def fn_257 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_257_m0 call env args
  | _ => .error (.arity "clojure.core$fn$fn" args.length)

def fn_256_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x3 := args.getD 0 Value.nil
  let x4 := args.getD 1 Value.nil
  let x5 := args.getD 2 Value.nil
  do
    let a0 ← (pure (Value.closure 257 [x4]))
    let a1 ← (pure x5)
    let a2 ← (pure x3)
    Clj.reduceM call a0 a1 a2

def fn_256 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_256_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

def fn_258_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x8 := args.getD 0 Value.nil
  let x9 := args.getD 1 Value.nil
  let x10 := args.getD 2 Value.nil
  do
    let t ← (pure x8)
    let a0 ← (pure x9)
    let a1 ← (pure x10)
    Clj.jvirt call t "clojure.lang.IKVReduce" "kvreduce(clojure.lang.IFn,java.lang.Object)" [a0, a1]

def fn_258 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_258_m0 call env args
  | _ => .error (.arity "clojure.core$fn" args.length)

/-- `clojure.core.protocols/coll-reduce`: protocol `clojure.core.protocols/CollReduce`'s method, dispatched on its first argument. -/
def fn_259 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core.protocols/CollReduce" "clojure.core.protocols.CollReduce" "coll_reduce" [] args

/-- `clojure.core.protocols/kv-reduce`: protocol `clojure.core.protocols/IKVReduce`'s method, dispatched on its first argument. -/
def fn_260 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core.protocols/IKVReduce" "clojure.core.protocols.IKVReduce" "kv_reduce" [("nil", Value.closure 255 []), ("java.lang.Object", Value.closure 256 []), ("clojure.lang.IKVReduce", Value.closure 258 [])] args

/-- `clojure.core/inst-ms*`: protocol `clojure.core/Inst`'s method, dispatched on its first argument. -/
def fn_261 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.core/Inst" "clojure.core.Inst" "inst_ms_STAR_" [("java.util.Date", Value.closure 253 []), ("java.time.Instant", Value.closure 254 [])] args

/-- `clojure.tools.logging.impl/enabled?`: protocol `clojure.tools.logging.impl/Logger`'s method, dispatched on its first argument. -/
def fn_262 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.tools.logging.impl/Logger" "clojure.tools.logging.impl.Logger" "enabled_QMARK_" [] args

/-- `clojure.tools.logging.impl/get-logger`: protocol `clojure.tools.logging.impl/LoggerFactory`'s method, dispatched on its first argument. -/
def fn_263 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Clj.protoDispatchWith chainJ call "clojure.tools.logging.impl/LoggerFactory" "clojure.tools.logging.impl.LoggerFactory" "get_logger" [] args

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 101 => some (fn_101 call env args)
  | 163 => some (fn_163 call env args)
  | 143 => some (fn_143 call env args)
  | 165 => some (fn_165 call env args)
  | 167 => some (fn_167 call env args)
  | 168 => some (fn_168 call env args)
  | 177 => some (fn_177 call env args)
  | 187 => some (fn_187 call env args)
  | 184 => some (fn_184 call env args)
  | 194 => some (fn_194 call env args)
  | 195 => some (fn_195 call env args)
  | 145 => some (fn_145 call env args)
  | 199 => some (fn_199 call env args)
  | 202 => some (fn_202 call env args)
  | 203 => some (fn_203 call env args)
  | 201 => some (fn_201 call env args)
  | 196 => some (fn_196 call env args)
  | 204 => some (fn_204 call env args)
  | 193 => some (fn_193 call env args)
  | 172 => some (fn_172 call env args)
  | 100 => some (fn_100 call env args)
  | 103 => some (fn_103 call env args)
  | 152 => some (fn_152 call env args)
  | 102 => some (fn_102 call env args)
  | 105 => some (fn_105 call env args)
  | 106 => some (fn_106 call env args)
  | 173 => some (fn_173 call env args)
  | 174 => some (fn_174 call env args)
  | 175 => some (fn_175 call env args)
  | 176 => some (fn_176 call env args)
  | 135 => some (fn_135 call env args)
  | 134 => some (fn_134 call env args)
  | 136 => some (fn_136 call env args)
  | 137 => some (fn_137 call env args)
  | 138 => some (fn_138 call env args)
  | 133 => some (fn_133 call env args)
  | 180 => some (fn_180 call env args)
  | 181 => some (fn_181 call env args)
  | 182 => some (fn_182 call env args)
  | 183 => some (fn_183 call env args)
  | 179 => some (fn_179 call env args)
  | 157 => some (fn_157 call env args)
  | 104 => some (fn_104 call env args)
  | 108 => some (fn_108 call env args)
  | 109 => some (fn_109 call env args)
  | 151 => some (fn_151 call env args)
  | 159 => some (fn_159 call env args)
  | 158 => some (fn_158 call env args)
  | 146 => some (fn_146 call env args)
  | 170 => some (fn_170 call env args)
  | 171 => some (fn_171 call env args)
  | 189 => some (fn_189 call env args)
  | 169 => some (fn_169 call env args)
  | 107 => some (fn_107 call env args)
  | 111 => some (fn_111 call env args)
  | 112 => some (fn_112 call env args)
  | 113 => some (fn_113 call env args)
  | 114 => some (fn_114 call env args)
  | 115 => some (fn_115 call env args)
  | 191 => some (fn_191 call env args)
  | 192 => some (fn_192 call env args)
  | 190 => some (fn_190 call env args)
  | 156 => some (fn_156 call env args)
  | 110 => some (fn_110 call env args)
  | 117 => some (fn_117 call env args)
  | 118 => some (fn_118 call env args)
  | 116 => some (fn_116 call env args)
  | 120 => some (fn_120 call env args)
  | 121 => some (fn_121 call env args)
  | 122 => some (fn_122 call env args)
  | 154 => some (fn_154 call env args)
  | 155 => some (fn_155 call env args)
  | 153 => some (fn_153 call env args)
  | 119 => some (fn_119 call env args)
  | 124 => some (fn_124 call env args)
  | 139 => some (fn_139 call env args)
  | 123 => some (fn_123 call env args)
  | 126 => some (fn_126 call env args)
  | 127 => some (fn_127 call env args)
  | 125 => some (fn_125 call env args)
  | 129 => some (fn_129 call env args)
  | 130 => some (fn_130 call env args)
  | 128 => some (fn_128 call env args)
  | 132 => some (fn_132 call env args)
  | 131 => some (fn_131 call env args)
  | 140 => some (fn_140 call env args)
  | 142 => some (fn_142 call env args)
  | 149 => some (fn_149 call env args)
  | 141 => some (fn_141 call env args)
  | 144 => some (fn_144 call env args)
  | 147 => some (fn_147 call env args)
  | 148 => some (fn_148 call env args)
  | 188 => some (fn_188 call env args)
  | 150 => some (fn_150 call env args)
  | 161 => some (fn_161 call env args)
  | 198 => some (fn_198 call env args)
  | 206 => some (fn_206 call env args)
  | 205 => some (fn_205 call env args)
  | 197 => some (fn_197 call env args)
  | 160 => some (fn_160 call env args)
  | 162 => some (fn_162 call env args)
  | 164 => some (fn_164 call env args)
  | 166 => some (fn_166 call env args)
  | 178 => some (fn_178 call env args)
  | 200 => some (fn_200 call env args)
  | 185 => some (fn_185 call env args)
  | 186 => some (fn_186 call env args)
  | 208 => some (fn_208 call env args)
  | 207 => some (fn_207 call env args)
  | 209 => some (fn_209 call env args)
  | 210 => some (fn_210 call env args)
  | 211 => some (fn_211 call env args)
  | 212 => some (fn_212 call env args)
  | 213 => some (fn_213 call env args)
  | 214 => some (fn_214 call env args)
  | 215 => some (fn_215 call env args)
  | 216 => some (fn_216 call env args)
  | 217 => some (fn_217 call env args)
  | 218 => some (fn_218 call env args)
  | 219 => some (fn_219 call env args)
  | 220 => some (fn_220 call env args)
  | 221 => some (fn_221 call env args)
  | 222 => some (fn_222 call env args)
  | 223 => some (fn_223 call env args)
  | 224 => some (fn_224 call env args)
  | 226 => some (fn_226 call env args)
  | 225 => some (fn_225 call env args)
  | 227 => some (fn_227 call env args)
  | 228 => some (fn_228 call env args)
  | 229 => some (fn_229 call env args)
  | 230 => some (fn_230 call env args)
  | 231 => some (fn_231 call env args)
  | 232 => some (fn_232 call env args)
  | 233 => some (fn_233 call env args)
  | 234 => some (fn_234 call env args)
  | 236 => some (fn_236 call env args)
  | 235 => some (fn_235 call env args)
  | 237 => some (fn_237 call env args)
  | 238 => some (fn_238 call env args)
  | 239 => some (fn_239 call env args)
  | 240 => some (fn_240 call env args)
  | 241 => some (fn_241 call env args)
  | 242 => some (fn_242 call env args)
  | 243 => some (fn_243 call env args)
  | 244 => some (fn_244 call env args)
  | 246 => some (fn_246 call env args)
  | 245 => some (fn_245 call env args)
  | 247 => some (fn_247 call env args)
  | 248 => some (fn_248 call env args)
  | 249 => some (fn_249 call env args)
  | 250 => some (fn_250 call env args)
  | 251 => some (fn_251 call env args)
  | 252 => some (fn_252 call env args)
  | 253 => some (fn_253 call env args)
  | 254 => some (fn_254 call env args)
  | 255 => some (fn_255 call env args)
  | 257 => some (fn_257 call env args)
  | 256 => some (fn_256 call env args)
  | 258 => some (fn_258 call env args)
  | 259 => some (fn_259 call env args)
  | 260 => some (fn_260 call env args)
  | 261 => some (fn_261 call env args)
  | 262 => some (fn_262 call env args)
  | 263 => some (fn_263 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | "clojure.core.Eduction", "iterator", 0 => some 210
  | "clojure.core.Eduction", "reduce", 2 => some 209
  | "dom_top.core.ExPromise", "deliverThrow", 1 => some 215
  | "dom_top.core.ExPromise", "deref", 0 => some 212
  | "dom_top.core.ExPromise", "deref", 2 => some 211
  | "dom_top.core.ExPromise", "equals", 1 => some 216
  | "dom_top.core.ExPromise", "invoke", 1 => some 213
  | "dom_top.core.ExPromise", "isRealized", 0 => some 214
  | "dom_top.core.ExPromise", "toString", 0 => some 217
  | "dom_top.core.Return", "toString", 0 => some 218
  | "jepsen.history.task.Catch", "data", 0 => some 227
  | "jepsen.history.task.Catch", "dep_ids", 0 => some 228
  | "jepsen.history.task.Catch", "deref", 0 => some 220
  | "jepsen.history.task.Catch", "deref", 2 => some 219
  | "jepsen.history.task.Catch", "equals", 1 => some 222
  | "jepsen.history.task.Catch", "hashCode", 0 => some 223
  | "jepsen.history.task.Catch", "id", 0 => some 229
  | "jepsen.history.task.Catch", "isRealized", 0 => some 221
  | "jepsen.history.task.Catch", "name", 0 => some 230
  | "jepsen.history.task.Catch", "output", 0 => some 232
  | "jepsen.history.task.Catch", "ran_QMARK_", 0 => some 231
  | "jepsen.history.task.Catch", "run", 0 => some 225
  | "jepsen.history.task.Catch", "toString", 0 => some 224
  | "jepsen.history.task.StateQueue", "isEmpty", 0 => some 233
  | "jepsen.history.task.StateQueue", "offer", 1 => some 235
  | "jepsen.history.task.StateQueue", "poll", 2 => some 237
  | "jepsen.history.task.StateQueue", "size", 0 => some 234
  | "jepsen.history.task.StateQueue", "take", 0 => some 238
  | "jepsen.history.task.Task", "data", 0 => some 247
  | "jepsen.history.task.Task", "dep_ids", 0 => some 248
  | "jepsen.history.task.Task", "deref", 0 => some 240
  | "jepsen.history.task.Task", "deref", 2 => some 239
  | "jepsen.history.task.Task", "equals", 1 => some 242
  | "jepsen.history.task.Task", "hashCode", 0 => some 243
  | "jepsen.history.task.Task", "id", 0 => some 249
  | "jepsen.history.task.Task", "isRealized", 0 => some 241
  | "jepsen.history.task.Task", "name", 0 => some 250
  | "jepsen.history.task.Task", "output", 0 => some 252
  | "jepsen.history.task.Task", "ran_QMARK_", 0 => some 251
  | "jepsen.history.task.Task", "run", 0 => some 245
  | "jepsen.history.task.Task", "toString", 0 => some 244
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

def defNames : List (String × Nat) := [("clojure.core.protocols/coll-reduce", 259), ("clojure.core.protocols/kv-reduce", 260), ("clojure.core/chunk-cons", 173), ("clojure.core/chunk-first", 174), ("clojure.core/chunk-rest", 175), ("clojure.core/chunked-seq?", 176), ("clojure.core/completing", 131), ("clojure.core/concat", 133), ("clojure.core/hash", 139), ("clojure.core/hash-map", 177), ("clojure.core/identical?", 140), ("clojure.core/identity", 178), ("clojure.core/inst-ms*", 261), ("clojure.core/into", 141), ("clojure.core/map?", 199), ("clojure.core/not", 143), ("clojure.core/not-empty", 144), ("clojure.core/partial", 179), ("clojure.core/pop-thread-bindings", 184), ("clojure.core/pr", 185), ("clojure.core/pr-on", 200), ("clojure.core/pr-str", 145), ("clojure.core/print", 186), ("clojure.core/print-str", 146), ("clojure.core/push-thread-bindings", 187), ("clojure.core/realized?", 147), ("clojure.core/some", 148), ("clojure.core/transduce", 149), ("clojure.core/vec", 150), ("clojure.core/vector?", 188), ("clojure.core/volatile!", 151), ("clojure.core/vreset!", 189), ("clojure.tools.logging.impl/enabled?", 262), ("clojure.tools.logging.impl/get-logger", 263), ("htask/bfs", 128), ("htask/cancel", 119), ("htask/catch-passes", 116), ("htask/chain", 107), ("htask/claim", 125), ("htask/equality", 123), ("htask/run!", 152), ("htask/run-one", 102), ("htask/submit-one", 100), ("htask/throws", 110), ("htask/with-deps", 104), ("jepsen.history.task/add-dep-edge", 201), ("jepsen.history.task/add-task-helper", 204), ("jepsen.history.task/apply-effects!", 205), ("jepsen.history.task/cancel", 153), ("jepsen.history.task/catch", 156), ("jepsen.history.task/catch*", 190), ("jepsen.history.task/deps", 157), ("jepsen.history.task/finish", 158), ("jepsen.history.task/finish-task!", 160), ("jepsen.history.task/get-task", 162), ("jepsen.history.task/has-task?", 163), ("jepsen.history.task/id", 164), ("jepsen.history.task/pending?", 165), ("jepsen.history.task/pseudotask", 166), ("jepsen.history.task/state", 167), ("jepsen.history.task/state-done?", 168), ("jepsen.history.task/state-queue-claim-task*!", 169), ("jepsen.history.task/submit", 172), ("jepsen.history.task/submit*", 193), ("jepsen.history.task/txn!", 197), ("jepsen.history.task/void-runnable", 207)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenHTask
