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

def PersistentVector_withMeta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentVector/withMeta" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let condv1 ← (do
        let a0 ← (do
          let r ← (pure this)
          pure Value.nil)
        let a1 ← (pure meta_)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let condb2 ← Clj.asBool condv1
      if condb2 then
        pure this
      else
        do
          let a0 ← (pure meta_)
          let a1 ← (Clj.jfield this "cnt")
          let a2 ← (Clj.jfield this "shift")
          let a3 ← (Clj.jfield this "root")
          let a4 ← (Clj.jfield this "tail")
          PersistentVector_new call [a0, a1, a2, a3, a4]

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
  | "clojure.lang.PersistentVector", "count" => some (PersistentVector_count call recv args)
  | "clojure.lang.PersistentVector", "withMeta" => some (PersistentVector_withMeta call recv args)
  | "clojure.lang.PersistentVector", "meta" => some (PersistentVector_meta call recv args)
  | "clojure.lang.PersistentVector", "nth" =>
      match args with
      | [i] => some (Clj.vectorNthV recv i)
      | [i, d] => some (Clj.vectorNthD recv i d)
      | _ => none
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
