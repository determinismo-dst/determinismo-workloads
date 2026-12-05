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

def VarReader__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.LispReader.VarReader/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def VarReader_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.LispReader.VarReader" []
  match args.length with
  | 0 => VarReader__init_ call this args
  | _ => pure this

def ListReader__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.LispReader.ListReader/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def ListReader_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.LispReader.ListReader" []
  match args.length with
  | 0 => ListReader__init_ call this args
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

def MapReader__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.LispReader.MapReader/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def MapReader_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.LispReader.MapReader" []
  match args.length with
  | 0 => MapReader__init_ call this args
  | _ => pure this

def SetReader__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.LispReader.SetReader/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def SetReader_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.LispReader.SetReader" []
  match args.length with
  | 0 => SetReader__init_ call this args
  | _ => pure this

def UnmatchedDelimiterReader__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.LispReader.UnmatchedDelimiterReader/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def UnmatchedDelimiterReader_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.LispReader.UnmatchedDelimiterReader" []
  match args.length with
  | 0 => UnmatchedDelimiterReader__init_ call this args
  | _ => pure this

def UnreadableReader__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.LispReader.UnreadableReader/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def UnreadableReader_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.LispReader.UnreadableReader" []
  match args.length with
  | 0 => UnreadableReader__init_ call this args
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

def VarReader_invoke (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.LispReader.VarReader/invoke" args.length)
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
          let a0 ← (pure (Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "var"), ("_hasheq", Value.long 0), ("_meta", Value.nil), ("_str", Value.nil)]))
          let a1 ← (pure o)
          Clj.listV [a0, a1]

def ListReader_invoke (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.LispReader.ListReader/invoke" args.length)
  else
    let reader := args.getD 0 Value.nil
    let leftparen := args.getD 1 Value.nil
    let opts := args.getD 2 Value.nil
    let pendingForms := args.getD 3 Value.nil
    do
      let r ← (pure reader)
      do
        let mut line := (← (pure (Value.long (-1))))
        do
          let mut column := (← (pure (Value.long (-1))))
          do
            let c ← (do
              let x ← (pure r)
              let b ← Clj.isInstance x "clojure.lang.LineNumberingPushbackReader"
              pure (Value.bool b))
            let b ← Clj.asBool c
            if b then
              do
                line := (← (do
                  let r ← (pure r)
                  call r "getLineNumber" []))
                do
                  column := (← (do
                    let a0 ← (do
                      let r ← (pure r)
                      call r "getColumnNumber" [])
                    let a1 ← (pure (Value.long 1))
                    Clj.intSub a0 a1))
                  do
                    let list ← (do
                      let a0 ← (pure (Value.long 41))
                      let a1 ← (pure r)
                      let a2 ← (pure (Value.bool true))
                      let a3 ← (pure opts)
                      let a4 ← (pure Value.nil)
                      Clj.readerReadDelimited a1 a0)
                    do
                      let c ← (do
                        let r ← (pure list)
                        Clj.listEmptyV r)
                      let b ← Clj.asBool c
                      if b then
                        pure (Value.lst [])
                      else
                        do
                          let s ← (do
                            let a0 ← (pure list)
                            Clj.listFromValue a0)
                          do
                            let c ← (do
                              let a0 ← (pure line)
                              let a1 ← (pure (Value.long (-1)))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let b ← Clj.asBool c
                            if b then
                              do
                                let mut meta_ := (← (pure (Value.mapv [])))
                                do
                                  meta_ := (← (do
                                    let a0 ← (pure meta_)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/LINE_KEY")
                                    let a2 ← (do
                                      let a0 ← (pure meta_)
                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/LINE_KEY")
                                      let a2 ← (pure line)
                                      Clj.externalV "unmodeled static: clojure.lang.RT/get")
                                    Clj.assocV a0 a1 a2))
                                  do
                                    meta_ := (← (do
                                      let a0 ← (pure meta_)
                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/COLUMN_KEY")
                                      let a2 ← (do
                                        let a0 ← (pure meta_)
                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/COLUMN_KEY")
                                        let a2 ← (pure column)
                                        Clj.externalV "unmodeled static: clojure.lang.RT/get")
                                      Clj.assocV a0 a1 a2))
                                    do
                                      let r ← (pure s)
                                      pure r
                            else
                              pure s
            else
              do
                let list ← (do
                  let a0 ← (pure (Value.long 41))
                  let a1 ← (pure r)
                  let a2 ← (pure (Value.bool true))
                  let a3 ← (pure opts)
                  let a4 ← (pure Value.nil)
                  Clj.readerReadDelimited a1 a0)
                do
                  let c ← (do
                    let r ← (pure list)
                    Clj.listEmptyV r)
                  let b ← Clj.asBool c
                  if b then
                    pure (Value.lst [])
                  else
                    do
                      let s ← (do
                        let a0 ← (pure list)
                        Clj.listFromValue a0)
                      do
                        let c ← (do
                          let a0 ← (pure line)
                          let a1 ← (pure (Value.long (-1)))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let b ← Clj.asBool c
                        if b then
                          do
                            let mut meta_ := (← (pure (Value.mapv [])))
                            do
                              meta_ := (← (do
                                let a0 ← (pure meta_)
                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/LINE_KEY")
                                let a2 ← (do
                                  let a0 ← (pure meta_)
                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/LINE_KEY")
                                  let a2 ← (pure line)
                                  Clj.externalV "unmodeled static: clojure.lang.RT/get")
                                Clj.assocV a0 a1 a2))
                              do
                                meta_ := (← (do
                                  let a0 ← (pure meta_)
                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/COLUMN_KEY")
                                  let a2 ← (do
                                    let a0 ← (pure meta_)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/COLUMN_KEY")
                                    let a2 ← (pure column)
                                    Clj.externalV "unmodeled static: clojure.lang.RT/get")
                                  Clj.assocV a0 a1 a2))
                                do
                                  let r ← (pure s)
                                  pure r
                        else
                          pure s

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

def MapReader_invoke (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.LispReader.MapReader/invoke" args.length)
  else
    let reader := args.getD 0 Value.nil
    let leftparen := args.getD 1 Value.nil
    let opts := args.getD 2 Value.nil
    let pendingForms := args.getD 3 Value.nil
    do
      let r ← (pure reader)
      do
        let a ← (do
          let r ← (do
            let a0 ← (pure (Value.long 125))
            let a1 ← (pure r)
            let a2 ← (pure (Value.bool true))
            let a3 ← (pure opts)
            let a4 ← (pure Value.nil)
            Clj.readerReadDelimited a1 a0)
          Clj.toArrayV r)
        do
          let c ← (do
            let a0 ← (do
              let a0 ← (do
                let o ← (pure a)
                Clj.jarrayLength o)
              let a1 ← (pure (Value.long 1))
              Clj.intAnd a0 a1)
            let a1 ← (pure (Value.long 1))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let b ← Clj.asBool c
          if b then
            Clj.externalV "Java throw at line None"
          else
            do
              let a0 ← (pure a)
              Clj.mapFromArray a0

def SetReader_invoke (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.LispReader.SetReader/invoke" args.length)
  else
    let reader := args.getD 0 Value.nil
    let leftbracket := args.getD 1 Value.nil
    let opts := args.getD 2 Value.nil
    let pendingForms := args.getD 3 Value.nil
    do
      let r ← (pure reader)
      do
        let a0 ← (do
          let a0 ← (pure (Value.long 125))
          let a1 ← (pure r)
          let a2 ← (pure (Value.bool true))
          let a3 ← (pure opts)
          let a4 ← (pure Value.nil)
          Clj.readerReadDelimited a1 a0)
        Clj.setFromList a0

def UnmatchedDelimiterReader_invoke (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.LispReader.UnmatchedDelimiterReader/invoke" args.length)
  else
    let reader := args.getD 0 Value.nil
    let rightdelim := args.getD 1 Value.nil
    let opts := args.getD 2 Value.nil
    let pendingForms := args.getD 3 Value.nil
    Clj.externalV "Java throw at line None"

def UnreadableReader_invoke (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.LispReader.UnreadableReader/invoke" args.length)
  else
    let reader := args.getD 0 Value.nil
    let leftangle := args.getD 1 Value.nil
    let opts := args.getD 2 Value.nil
    let pendingForms := args.getD 3 Value.nil
    Clj.externalV "Java throw at line None"

def staticField (key : String) : Option Value :=
  match key with
  | _ => none

def superOf : String → Option String
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
  | "clojure.lang.LispReader.WrappingReader", "invoke" => some (WrappingReader_invoke call recv args)
  | "clojure.lang.LispReader.VarReader", "invoke" => some (VarReader_invoke call recv args)
  | "clojure.lang.LispReader.ListReader", "invoke" => some (ListReader_invoke call recv args)
  | "clojure.lang.LispReader.VectorReader", "invoke" => some (VectorReader_invoke call recv args)
  | "clojure.lang.LispReader.MapReader", "invoke" => some (MapReader_invoke call recv args)
  | "clojure.lang.LispReader.SetReader", "invoke" => some (SetReader_invoke call recv args)
  | "clojure.lang.LispReader.UnmatchedDelimiterReader", "invoke" => some (UnmatchedDelimiterReader_invoke call recv args)
  | "clojure.lang.LispReader.UnreadableReader", "invoke" => some (UnreadableReader_invoke call recv args)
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
