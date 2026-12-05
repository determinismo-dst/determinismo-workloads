import Clj

set_option linter.unusedVariables false

namespace ReaderMacrosGen

open Clj

def WrappingReader__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.LispReader.WrappingReader/<init>" args.length)
  else
    let sym := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure sym)
          Clj.jset this "sym" v)
        pure this

def WrappingReader_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.LispReader.WrappingReader" [("sym", Value.nil)]
  match args.length with
  | 1 => WrappingReader__init_ call this args
  | _ => pure this

def VectorReader__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.LispReader.VectorReader/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def VectorReader_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.LispReader.VectorReader" []
  match args.length with
  | 0 => VectorReader__init_ call this args
  | _ => pure this

def WrappingReader_invoke (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.LispReader.WrappingReader/invoke" args.length)
  else
    let reader := args.getD 0 Value.nil
    let quote := args.getD 1 Value.nil
    let opts := args.getD 2 Value.nil
    let pendingForms := args.getD 3 Value.nil
    do
      let r ← (pure reader)
      do
        let o ← (do
          let a0 ← (pure r)
          let a1 ← (pure (Value.bool true))
          let a2 ← (pure Value.nil)
          let a3 ← (pure (Value.bool true))
          let a4 ← (pure opts)
          let a5 ← (pure Value.nil)
          Clj.readerReadOne a0)
        do
          let a0 ← (Clj.jfield this "sym")
          let a1 ← (pure o)
          Clj.listV [a0, a1]

def VectorReader_invoke (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.LispReader.VectorReader/invoke" args.length)
  else
    let reader := args.getD 0 Value.nil
    let leftparen := args.getD 1 Value.nil
    let opts := args.getD 2 Value.nil
    let pendingForms := args.getD 3 Value.nil
    do
      let r ← (pure reader)
      do
        let a0 ← (do
          let a0 ← (pure (Value.long 93))
          let a1 ← (pure r)
          let a2 ← (pure (Value.bool true))
          let a3 ← (pure opts)
          let a4 ← (pure Value.nil)
          Clj.readerReadDelimited a1 a0)
        Clj.vecFrom a0

def staticField (key : String) : Option Value :=
  match key with
  | _ => none

def superOf : String → Option String
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
  | "clojure.lang.LispReader.WrappingReader", "invoke" => some (WrappingReader_invoke call recv args)
  | "clojure.lang.LispReader.VectorReader", "invoke" => some (VectorReader_invoke call recv args)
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
      | _ => .error (.type "Java call on a non-object")

end ReaderMacrosGen
