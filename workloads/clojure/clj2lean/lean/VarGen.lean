import Clj
import UtilGen
import SymbolGen

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace VarGen

open Clj

def Var__init__2 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Var/<init>" args.length)
  else
    let ns := args.getD 0 Value.nil
    let sym := args.getD 1 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure ns)
          Clj.jset this "ns" v)
        do
          let this ← (do
            let v ← (pure sym)
            Clj.jset this "sym" v)
          do
            let this ← (do
              let v ← (do
                let a0 ← (pure (Value.bool false))
                pure a0)
              Clj.jset this "threadBound" v)
            do
              let this ← (do
                let v ← (do
                  let a0 ← (pure this)
                  pure (Value.jobj "clojure.lang.Var.Unbound" [("v", a0)]))
                Clj.jset this "root" v)
              do
                let _ ← (do
                  let r ← (pure this)
                  let a0 ← (pure (Value.mapv []))
                  call r "setMeta" [a0])
                pure this

def Var__init__3 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 3 then
    .error (.arity "clojure.lang.Var/<init>" args.length)
  else
    let ns := args.getD 0 Value.nil
    let sym := args.getD 1 Value.nil
    let root := args.getD 2 Value.nil
    do
      let this ← (do
        let a0 ← (pure ns)
        let a1 ← (pure sym)
        Var__init__2 call this [a0, a1])
      do
        let this ← (do
          let v ← (pure root)
          Clj.jset this "root" v)
        do
          let _ ← (pure Value.nil)
          pure this

def Var_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Var" [("root", Value.nil), ("dynamic", Value.bool false), ("threadBound", Value.nil), ("sym", Value.nil), ("ns", Value.nil)]
  match args.length with
  | 2 => Var__init__2 call this args
  | 3 => Var__init__3 call this args
  | _ => pure this

def Namespace__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Namespace/<init>" args.length)
  else
    let name := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure name)
          Clj.jset this "name" v)
        do
          let _ ← (do
            let r ← (Clj.jfield this "mappings")
            let a0 ← (pure (Value.mapv []))
            Clj.jset r "value" a0)
          do
            let _ ← (do
              let r ← (Clj.jfield this "aliases")
              let a0 ← (do
                pure (Value.mapv []))
              Clj.jset r "value" a0)
            pure this

def Namespace_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Namespace" [("name", Value.nil), ("mappings", Value.nil), ("aliases", Value.nil)]
  match args.length with
  | 1 => Namespace__init_ call this args
  | _ => pure this

def Var_setDynamic_1 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Var/setDynamic" args.length)
  else
    let b := args.getD 0 Value.nil
    do
      let this ← (do
        let v ← (pure b)
        Clj.jset this "dynamic" v)
      pure this

def Var_create_1 (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Var/create" args.length)
  else
    let root := args.getD 0 Value.nil
    do
      let a0 ← (pure Value.nil)
      let a1 ← (pure Value.nil)
      let a2 ← (pure root)
      Var_new call [a0, a1, a2]

def Var_setDynamic_0 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Var/setDynamic" args.length)
  else
    do
      let this ← (do
        let v ← (pure (Value.bool true))
        Clj.jset this "dynamic" v)
      pure this

def Var_isDynamic (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Var/isDynamic" args.length)
  else
    Clj.jfield this "dynamic"

def Var_toString (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Var/toString" args.length)
  else
    do
      let condv3 ← (do
        let a0 ← (Clj.jfield this "ns")
        let a1 ← (pure Value.nil)
        pure (Value.bool ((!Clj.identicalV a0 a1))))
      let condb4 ← Clj.asBool condv3
      if condb4 then
        do
          let a0 ← (do
            let a0 ← (do
              let a0 ← (pure (Value.str "#'"))
              let a1 ← (do
                let o ← (Clj.jfield this "ns")
                Clj.jfield o "name")
              let x := a0
              let y := a1
              let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
              let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
              Clj.strConcat xs ys)
            let a1 ← (pure (Value.str "/"))
            let x := a0
            let y := a1
            let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
            let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
            Clj.strConcat xs ys)
          let a1 ← (Clj.jfield this "sym")
          let x := a0
          let y := a1
          let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
          let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
          Clj.strConcat xs ys
      else
        do
          let a0 ← (do
            let a0 ← (pure (Value.str "#<Var: "))
            let a1 ← ((do
              let condx1 ← (do
              let a0 ← (Clj.jfield this "sym")
              let a1 ← (pure Value.nil)
              pure (Value.bool ((!Clj.identicalV a0 a1))))
              let condp2 ← Clj.asBool condx1
              if condp2 then
                do
                  let r ← (Clj.jfield this "sym")
                  call r "toString" []
              else
                pure (Value.str "--unnamed--")))
            let x := a0
            let y := a1
            let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
            let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
            Clj.strConcat xs ys)
          let a1 ← (pure (Value.str ">"))
          let x := a0
          let y := a1
          let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
          let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
          Clj.strConcat xs ys

def Var_create_0 (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Var/create" args.length)
  else
    do
      let a0 ← (pure Value.nil)
      let a1 ← (pure Value.nil)
      Var_new call [a0, a1]

def Var_get (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Var/get" args.length)
  else
    do
      let condv5 ← (do
        let x ← (do
          pure (Value.bool false))
        let b ← Clj.asBool x
        pure (Value.bool (!b)))
      let condb6 ← Clj.asBool condv5
      if condb6 then
        Clj.jfield this "root"
      else
        do
          let r ← (pure this)
          call r "deref" []

def Var_getRawRoot (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Var/getRawRoot" args.length)
  else
    Clj.jfield this "root"

def Var_hasRoot (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Var/hasRoot" args.length)
  else
    do
      let x ← (do
        let x ← (Clj.jfield this "root")
        let b ← Clj.isInstance x "clojure.lang.Var.Unbound"
        pure (Value.bool b))
      let b ← Clj.asBool x
      pure (Value.bool (!b))

def Namespace_getMapping (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Namespace/getMapping" args.length)
  else
    let name := args.getD 0 Value.nil
    do
      let r ← (do
        let r ← (Clj.jfield this "mappings")
        Clj.jfield r "value")
      let a0 ← (pure name)
      Clj.getV r a0

def Namespace_findInternedVar (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Namespace/findInternedVar" args.length)
  else
    let symbol := args.getD 0 Value.nil
    do
      let o ← (do
        let r ← (do
          let r ← (Clj.jfield this "mappings")
          Clj.jfield r "value")
        let a0 ← (pure symbol)
        Clj.getV r a0)
      do
        let condv15 ← ((do
          let andx11 ← ((do
          let andx7 ← (do
          let a0 ← (pure o)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
          let andp8 ← Clj.asBool andx7
          if andp8 then
            (do
              let andy9 ← (do
          let x ← (pure o)
          let b ← Clj.isInstance x "clojure.lang.Var"
          pure (Value.bool b))
              let andq10 ← Clj.asBool andy9
              pure (Value.bool andq10))
          else pure (Value.bool false)))
          let andp12 ← Clj.asBool andx11
          if andp12 then
            (do
              let andy13 ← (do
          let a0 ← (do
            let o ← (pure o)
            Clj.jfield o "ns")
          let a1 ← (pure this)
          pure (Value.bool (Clj.identicalV a0 a1)))
              let andq14 ← Clj.asBool andy13
              pure (Value.bool andq14))
          else pure (Value.bool false)))
        let condb16 ← Clj.asBool condv15
        if condb16 then
          pure o
        else
          pure Value.nil

def Namespace_toString (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Namespace/toString" args.length)
  else
    do
      let r ← (Clj.jfield this "name")
      call r "toString" []

def Namespace_getName (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Namespace/getName" args.length)
  else
    Clj.jfield this "name"

def staticField (key : String) : Option Value :=
  match key with
  | "clojure.lang.Var/serialVersionUID" => some (Value.long 8368961370796295279)
  | "clojure.lang.Var/rev" => some (Value.long 0)
  | "clojure.lang.Namespace/serialVersionUID" => some (Value.long (-3134444395801383865))
  | _ => none

def superOf : String → Option String
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
  | "clojure.lang.Var", "setDynamic" =>
      match args.length with
      | 0 => some (Var_setDynamic_0 call recv args)
      | 1 => some (Var_setDynamic_1 call recv args)
      | _ => none
  | "clojure.lang.Var", "isDynamic" => some (Var_isDynamic call recv args)
  | "clojure.lang.Var", "toString" => some (Var_toString call recv args)
  | "clojure.lang.Var", "get" => some (Var_get call recv args)
  | "clojure.lang.Var", "getRawRoot" => some (Var_getRawRoot call recv args)
  | "clojure.lang.Var", "hasRoot" => some (Var_hasRoot call recv args)
  | "clojure.lang.Namespace", "toString" => some (Namespace_toString call recv args)
  | "clojure.lang.Namespace", "getName" => some (Namespace_getName call recv args)
  | "clojure.lang.Namespace", "getMapping" => some (Namespace_getMapping call recv args)
  | "clojure.lang.Namespace", "findInternedVar" => some (Namespace_findInternedVar call recv args)
  | "clojure.lang.Var", "setMeta" =>
      match args with
      | [m] => some (Clj.jset recv "_meta" m)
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
      | .jobj "clojure.lang.Symbol" _ => SymbolGen.javaCall fuel recv name args
      | .jobj cls _ =>
          match javaCallAt call cls recv name args with
          | some r => r
          | none => .error (.external s!"unmodeled Java method {cls}/{name}")
      | _ => .error (.type s!"Java call on non-object: {repr recv} / {name}")

end VarGen
