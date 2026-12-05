import Clj

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace VectorGen

open Clj

def PersistentVector_EMPTY_NODE : Value := Value.jobj "clojure.lang.PersistentVector.Node" [("edit", Value.nil), ("array", Value.jarray (List.replicate 32 Value.nil))]
def PersistentVector_EMPTY : Value := Value.jobj "clojure.lang.PersistentVector" [("cnt", Value.long 0), ("shift", Value.long 5), ("root", PersistentVector_EMPTY_NODE), ("tail", Value.jarray []), ("_meta", Value.nil)]

def PersistentVector__init__4 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.PersistentVector/<init>" args.length)
  else
    let cnt := args.getD 0 Value.nil
    let shift := args.getD 1 Value.nil
    let root := args.getD 2 Value.nil
    let tail := args.getD 3 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure Value.nil)
          Clj.jset this "_meta" v)
        do
          let this ← (do
            let v ← (pure cnt)
            Clj.jset this "cnt" v)
          do
            let this ← (do
              let v ← (pure shift)
              Clj.jset this "shift" v)
            do
              let this ← (do
                let v ← (pure root)
                Clj.jset this "root" v)
              do
                let this ← (do
                  let v ← (pure tail)
                  Clj.jset this "tail" v)
                pure this

def PersistentVector__init__5 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 5 then
    .error (.arity "clojure.lang.PersistentVector/<init>" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    let cnt := args.getD 1 Value.nil
    let shift := args.getD 2 Value.nil
    let root := args.getD 3 Value.nil
    let tail := args.getD 4 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure meta_)
          Clj.jset this "_meta" v)
        do
          let this ← (do
            let v ← (pure cnt)
            Clj.jset this "cnt" v)
          do
            let this ← (do
              let v ← (pure shift)
              Clj.jset this "shift" v)
            do
              let this ← (do
                let v ← (pure root)
                Clj.jset this "root" v)
              do
                let this ← (do
                  let v ← (pure tail)
                  Clj.jset this "tail" v)
                pure this

def PersistentVector_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.PersistentVector" [("cnt", Value.long 0), ("shift", Value.long 0), ("root", Value.nil), ("tail", Value.jarray []), ("_meta", Value.nil)]
  match args.length with
  | 4 => PersistentVector__init__4 call this args
  | 5 => PersistentVector__init__5 call this args
  | _ => pure this

def PersistentVector_nth_2 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.PersistentVector/nth" args.length)
  else
    let i := args.getD 0 Value.nil
    let notFound := args.getD 1 Value.nil
    do
      let condv5 ← ((do
        let andx1 ← (do
        let a0 ← (pure i)
        let a1 ← (pure (Value.long 0))
        Clj.gte a0 a1)
        let andp2 ← Clj.asBool andx1
        if andp2 then
          (do
            let andy3 ← (do
        let a0 ← (pure i)
        let a1 ← (Clj.jfield this "cnt")
        Clj.lt a0 a1)
            let andq4 ← Clj.asBool andy3
            pure (Value.bool andq4))
        else pure (Value.bool false)))
      let condb6 ← Clj.asBool condv5
      if condb6 then
        do
          let r ← (pure this)
          let a0 ← (pure i)
          call r "nth" [a0]
      else
        pure notFound

def PersistentVector_adopt (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentVector/adopt" args.length)
  else
    let items := args.getD 0 Value.nil
    do
      let a0 ← (do
        let o ← (pure items)
        Clj.jarrayLength o)
      let a1 ← (pure (Value.long 5))
      let a2 ← (pure VectorGen.PersistentVector_EMPTY_NODE)
      let a3 ← (pure items)
      PersistentVector_new call [a0, a1, a2, a3]

def PersistentVector_arrayFor (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentVector/arrayFor" args.length)
  else
    let i := args.getD 0 Value.nil
    do
      let condv11 ← ((do
        let andx7 ← (do
        let a0 ← (pure i)
        let a1 ← (pure (Value.long 0))
        Clj.gte a0 a1)
        let andp8 ← Clj.asBool andx7
        if andp8 then
          (do
            let andy9 ← (do
        let a0 ← (pure i)
        let a1 ← (Clj.jfield this "cnt")
        Clj.lt a0 a1)
            let andq10 ← Clj.asBool andy9
            pure (Value.bool andq10))
        else pure (Value.bool false)))
      let condb12 ← Clj.asBool condv11
      if condb12 then
        do
          let condv15 ← (do
            let a0 ← (pure i)
            let a1 ← (do
              let r ← (pure this)
              call r "tailoff" [])
            Clj.gte a0 a1)
          let condb16 ← Clj.asBool condv15
          if condb16 then
            Clj.jfield this "tail"
          else
            do
              let mut node := (← (Clj.jfield this "root"))
              do
                let mut level := (← (Clj.jfield this "shift"))
                do
                  let mut done1 := false
                  while !done1 do
                    do
                      let condv13 ← (do
                        let a0 ← (pure level)
                        let a1 ← (pure (Value.long 0))
                        Clj.gt a0 a1)
                      let condb14 ← Clj.asBool condv13
                      if condb14 then
                        do
                          node := (← (do
                            let a ← (do
                              let o ← (pure node)
                              Clj.jfield o "array")
                            let i ← (do
                              let a0 ← (do
                                let a0 ← (pure i)
                                let a1 ← (pure level)
                                Clj.intUshr a0 a1)
                              let a1 ← (pure (Value.long 31))
                              Clj.intAnd a0 a1)
                            Clj.jarrayGet a i))
                          do
                            do
                              let v ← (pure (Value.long 5))
                              level := (← (Clj.intSub level v))
                            pure ()
                      else
                        done1 := true
                do
                  let o ← (pure node)
                  Clj.jfield o "array"
      else
        Clj.externalV "Java throw at line None"

def PersistentVector_nth_1 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentVector/nth" args.length)
  else
    let i := args.getD 0 Value.nil
    do
      let node ← (do
        let r ← (pure this)
        let a0 ← (pure i)
        call r "arrayFor" [a0])
      do
        let a ← (pure node)
        let i ← (do
          let a0 ← (pure i)
          let a1 ← (pure (Value.long 31))
          Clj.intAnd a0 a1)
        Clj.jarrayGet a i

def PersistentVector_withMeta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentVector/withMeta" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let condv17 ← (do
        let a0 ← (do
          let r ← (pure this)
          pure Value.nil)
        let a1 ← (pure meta_)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let condb18 ← Clj.asBool condv17
      if condb18 then
        pure this
      else
        do
          let a0 ← (pure meta_)
          let a1 ← (Clj.jfield this "cnt")
          let a2 ← (Clj.jfield this "shift")
          let a3 ← (Clj.jfield this "root")
          let a4 ← (Clj.jfield this "tail")
          PersistentVector_new call [a0, a1, a2, a3, a4]

def PersistentVector_tailoff (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentVector/tailoff" args.length)
  else
    do
      let condv19 ← (do
        let a0 ← (Clj.jfield this "cnt")
        let a1 ← (pure (Value.long 32))
        Clj.lt a0 a1)
      let condb20 ← Clj.asBool condv19
      if condb20 then
        pure (Value.long 0)
      else
        do
          let a0 ← (do
            let a0 ← (do
              let a0 ← (Clj.jfield this "cnt")
              let a1 ← (pure (Value.long 1))
              Clj.intSub a0 a1)
            let a1 ← (pure (Value.long 5))
            Clj.intUshr a0 a1)
          let a1 ← (pure (Value.long 5))
          Clj.intShl a0 a1

def PersistentVector_count (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentVector/count" args.length)
  else
    Clj.jfield this "cnt"

def PersistentVector_meta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentVector/meta" args.length)
  else
    Clj.jfield this "_meta"

def staticField (key : String) : Option Value :=
  match key with
  | "clojure.lang.PersistentVector/EMPTY_NODE" => some PersistentVector_EMPTY_NODE
  | "clojure.lang.PersistentVector/EMPTY" => some PersistentVector_EMPTY
  | "clojure.lang.PersistentVector/serialVersionUID" => some (Value.long (-7896022351281214157))
  | _ => none

def superOf : String → Option String
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
  | "clojure.lang.PersistentVector", "tailoff" => some (PersistentVector_tailoff call recv args)
  | "clojure.lang.PersistentVector", "arrayFor" => some (PersistentVector_arrayFor call recv args)
  | "clojure.lang.PersistentVector", "nth" =>
      match args.length with
      | 1 => some (PersistentVector_nth_1 call recv args)
      | 2 => some (PersistentVector_nth_2 call recv args)
      | _ => none
  | "clojure.lang.PersistentVector", "count" => some (PersistentVector_count call recv args)
  | "clojure.lang.PersistentVector", "withMeta" => some (PersistentVector_withMeta call recv args)
  | "clojure.lang.PersistentVector", "meta" => some (PersistentVector_meta call recv args)
  | _, _ =>
      match superOf cls with
      | some s => javaCallAt call s recv name args
      | none => none

def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : Run Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
      let call := javaCall n
      match recv with
      | .jobj cls _ =>
          match javaCallAt call cls recv name args with
          | some r => r
          | none => .error (.external s!"unmodeled Java method {cls}/{name}")
      | _ => .error (.type s!"Java call on non-object: {repr recv} / {name}")

end VectorGen
