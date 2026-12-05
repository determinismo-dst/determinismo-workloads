import Clj

set_option linter.unusedVariables false

namespace CompilerAnalyzerGen

open Clj

def LiteralExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.LiteralExpr/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def LiteralExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.LiteralExpr" []
  match args.length with
  | 0 => LiteralExpr__init_ call this args
  | _ => pure this

def KeywordExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.KeywordExpr/<init>" args.length)
  else
    let k := args.getD 0 Value.nil
    do
      let this ← (do
        LiteralExpr__init_ call this [])
      do
        let this ← (do
          let v ← (pure k)
          Clj.jset this "k" v)
        pure this

def KeywordExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.KeywordExpr" [("k", Value.nil)]
  match args.length with
  | 1 => KeywordExpr__init_ call this args
  | _ => pure this

def NumberExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.NumberExpr/<init>" args.length)
  else
    let n := args.getD 0 Value.nil
    do
      let this ← (do
        LiteralExpr__init_ call this [])
      do
        let this ← (do
          let v ← (pure n)
          Clj.jset this "n" v)
        do
          let this ← (do
            let v ← (pure (Value.long 0))
            Clj.jset this "id" v)
          pure this

def NumberExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.NumberExpr" [("n", Value.nil), ("id", Value.long 0)]
  match args.length with
  | 1 => NumberExpr__init_ call this args
  | _ => pure this

def NilExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.NilExpr/<init>" args.length)
  else
    do
      let this ← (do
        LiteralExpr__init_ call this [])
      pure this

def NilExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.NilExpr" []
  match args.length with
  | 0 => NilExpr__init_ call this args
  | _ => pure this

def BooleanExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.BooleanExpr/<init>" args.length)
  else
    let val := args.getD 0 Value.nil
    do
      let this ← (do
        LiteralExpr__init_ call this [])
      do
        let this ← (do
          let v ← (pure val)
          Clj.jset this "val" v)
        pure this

def BooleanExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)]
  match args.length with
  | 1 => BooleanExpr__init_ call this args
  | _ => pure this

def StringExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.StringExpr/<init>" args.length)
  else
    let str := args.getD 0 Value.nil
    do
      let this ← (do
        LiteralExpr__init_ call this [])
      do
        let this ← (do
          let v ← (pure str)
          Clj.jset this "str" v)
        pure this

def StringExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.StringExpr" [("str", Value.nil)]
  match args.length with
  | 1 => StringExpr__init_ call this args
  | _ => pure this

def IfExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 5 then
    .error (.arity "clojure.lang.Compiler.IfExpr/<init>" args.length)
  else
    let line := args.getD 0 Value.nil
    let column := args.getD 1 Value.nil
    let testExpr := args.getD 2 Value.nil
    let thenExpr := args.getD 3 Value.nil
    let elseExpr := args.getD 4 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure testExpr)
          Clj.jset this "testExpr" v)
        do
          let this ← (do
            let v ← (pure thenExpr)
            Clj.jset this "thenExpr" v)
          do
            let this ← (do
              let v ← (pure elseExpr)
              Clj.jset this "elseExpr" v)
            do
              let this ← (do
                let v ← (pure line)
                Clj.jset this "line" v)
              do
                let this ← (do
                  let v ← (pure column)
                  Clj.jset this "column" v)
                pure this

def IfExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.IfExpr" [("testExpr", Value.nil), ("thenExpr", Value.nil), ("elseExpr", Value.nil), ("line", Value.long 0), ("column", Value.long 0)]
  match args.length with
  | 5 => IfExpr__init_ call this args
  | _ => pure this

def EmptyExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.EmptyExpr/<init>" args.length)
  else
    let coll := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure coll)
          Clj.jset this "coll" v)
        pure this

def EmptyExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.EmptyExpr" [("coll", Value.nil)]
  match args.length with
  | 1 => EmptyExpr__init_ call this args
  | _ => pure this

def ListExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.ListExpr/<init>" args.length)
  else
    let args := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure args)
          Clj.jset this "args" v)
        pure this

def ListExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.ListExpr" [("args", Value.nil)]
  match args.length with
  | 1 => ListExpr__init_ call this args
  | _ => pure this

def MapExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.MapExpr/<init>" args.length)
  else
    let keyvals := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure keyvals)
          Clj.jset this "keyvals" v)
        pure this

def MapExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.MapExpr" [("keyvals", Value.nil)]
  match args.length with
  | 1 => MapExpr__init_ call this args
  | _ => pure this

def SetExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.SetExpr/<init>" args.length)
  else
    let keys := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure keys)
          Clj.jset this "keys" v)
        pure this

def SetExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.SetExpr" [("keys", Value.nil)]
  match args.length with
  | 1 => SetExpr__init_ call this args
  | _ => pure this

def VectorExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.VectorExpr/<init>" args.length)
  else
    let args := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure args)
          Clj.jset this "args" v)
        pure this

def VectorExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.VectorExpr" [("args", Value.nil)]
  match args.length with
  | 1 => VectorExpr__init_ call this args
  | _ => pure this

def BodyExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.BodyExpr/<init>" args.length)
  else
    let exprs := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure exprs)
          Clj.jset this "exprs" v)
        pure this

def BodyExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.BodyExpr" [("exprs", Value.nil)]
  match args.length with
  | 1 => BodyExpr__init_ call this args
  | _ => pure this

def LiteralExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.LiteralExpr/eval" args.length)
  else
    do
      let r ← (pure this)
      call r "val" []

def KeywordExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.KeywordExpr/val" args.length)
  else
    Clj.jfield this "k"

def NumberExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.NumberExpr/val" args.length)
  else
    Clj.jfield this "n"

def NilExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.NilExpr/val" args.length)
  else
    pure Value.nil

def BooleanExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.BooleanExpr/val" args.length)
  else
    (do
      let x ← (Clj.jfield this "val")
      let p ← Clj.asBool x
      if p then
        pure (Value.bool true)
      else
        pure (Value.bool false))

def StringExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.StringExpr/val" args.length)
  else
    Clj.jfield this "str"

def IfExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.IfExpr/eval" args.length)
  else
    do
      let t ← (do
        let r ← (Clj.jfield this "testExpr")
        call r "eval" [])
      do
        let c ← ((do
          let x ← (do
          let a0 ← (pure t)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
          let p ← Clj.asBool x
          if p then
            (do
              let y ← (do
          let a0 ← (pure t)
          let a1 ← (pure (Value.bool false))
          pure (Value.bool ((!Clj.identicalV a0 a1))))
              let q ← Clj.asBool y
              pure (Value.bool q))
          else pure (Value.bool false)))
        let b ← Clj.asBool c
        if b then
          do
            let r ← (Clj.jfield this "thenExpr")
            call r "eval" []
        else
          do
            let r ← (Clj.jfield this "elseExpr")
            call r "eval" []

def EmptyExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.EmptyExpr/eval" args.length)
  else
    Clj.jfield this "coll"

def ListExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.ListExpr/eval" args.length)
  else
    do
      let mut ret := (← (pure (Value.vec [])))
      do
        let mut i := (← (pure (Value.long 0)))
        do
          let mut done1 := false
          while !done1 do
            do
              let c ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let r ← (Clj.jfield this "args")
                  Clj.javaCountV r)
                Clj.lt a0 a1)
              let b ← Clj.asBool c
              if b then
                do
                  ret := (← (do
                    let r ← (pure ret)
                    let a0 ← (do
                      let r ← (do
                        let r ← (Clj.jfield this "args")
                        let a0 ← (pure i)
                        Clj.vectorNthV r a0)
                      call r "eval" [])
                    Clj.conjV r a0))
                  do
                    i := (← (Clj.intAdd i (Value.long 1)))
                    pure ()
              else
                done1 := true
        do
          let r ← (pure ret)
          Clj.seqV r

def MapExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.MapExpr/eval" args.length)
  else
    do
      let mut ret := (← (do
        let n ← (do
          let r ← (Clj.jfield this "keyvals")
          Clj.javaCountV r)
        let i ← Clj.asLong n
        pure (Clj.jarrayNew i.toNat)))
      do
        let mut i := (← (pure (Value.long 0)))
        do
          let mut done1 := false
          while !done1 do
            do
              let c ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let r ← (Clj.jfield this "keyvals")
                  Clj.javaCountV r)
                Clj.lt a0 a1)
              let b ← Clj.asBool c
              if b then
                do
                  ret := (← (do
                    let a ← (pure ret)
                    let i ← (pure i)
                    let v ← (do
                      let r ← (do
                        let r ← (Clj.jfield this "keyvals")
                        let a0 ← (pure i)
                        Clj.vectorNthV r a0)
                      call r "eval" [])
                    Clj.jarraySet a i v))
                  do
                    i := (← (Clj.intAdd i (Value.long 1)))
                    pure ()
              else
                done1 := true
        do
          let a0 ← (pure ret)
          Clj.mapFromArray a0

def SetExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.SetExpr/eval" args.length)
  else
    do
      let mut ret := (← (do
        let n ← (do
          let r ← (Clj.jfield this "keys")
          Clj.javaCountV r)
        let i ← Clj.asLong n
        pure (Clj.jarrayNew i.toNat)))
      do
        let mut i := (← (pure (Value.long 0)))
        do
          let mut done1 := false
          while !done1 do
            do
              let c ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let r ← (Clj.jfield this "keys")
                  Clj.javaCountV r)
                Clj.lt a0 a1)
              let b ← Clj.asBool c
              if b then
                do
                  ret := (← (do
                    let a ← (pure ret)
                    let i ← (pure i)
                    let v ← (do
                      let r ← (do
                        let r ← (Clj.jfield this "keys")
                        let a0 ← (pure i)
                        Clj.vectorNthV r a0)
                      call r "eval" [])
                    Clj.jarraySet a i v))
                  do
                    i := (← (Clj.intAdd i (Value.long 1)))
                    pure ()
              else
                done1 := true
        do
          let a0 ← (pure ret)
          Clj.setFromList a0

def VectorExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.VectorExpr/eval" args.length)
  else
    do
      let mut ret := (← (pure (Value.vec [])))
      do
        let mut i := (← (pure (Value.long 0)))
        do
          let mut done1 := false
          while !done1 do
            do
              let c ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let r ← (Clj.jfield this "args")
                  Clj.javaCountV r)
                Clj.lt a0 a1)
              let b ← Clj.asBool c
              if b then
                do
                  ret := (← (do
                    let r ← (pure ret)
                    let a0 ← (do
                      let r ← (do
                        let r ← (Clj.jfield this "args")
                        let a0 ← (pure i)
                        Clj.vectorNthV r a0)
                      call r "eval" [])
                    Clj.conjV r a0))
                  do
                    i := (← (Clj.intAdd i (Value.long 1)))
                    pure ()
              else
                done1 := true
        pure ret

def BodyExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.BodyExpr/eval" args.length)
  else
    do
      let mut ret := (← (pure Value.nil))
      do
        do
          let srcv ← (Clj.jfield this "exprs")
          let xs1 ← Clj.seqList srcv
          let mut idx1 := 0
          while idx1 < xs1.length do
            do
              let o := xs1.getD idx1 Value.nil
              do
                let e ← (pure o)
                do
                  ret := (← (do
                    let r ← (pure e)
                    call r "eval" []))
                  pure ()
              idx1 := idx1 + 1
        pure ret

def staticField (key : String) : Option Value :=
  match key with
  | _ => none

def superOf : String → Option String
  | "clojure.lang.Compiler.KeywordExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.NumberExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.NilExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.BooleanExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.StringExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
  | "clojure.lang.Compiler.KeywordExpr", "val" => some (KeywordExpr_val call recv args)
  | "clojure.lang.Compiler.LiteralExpr", "eval" => some (LiteralExpr_eval call recv args)
  | "clojure.lang.Compiler.NumberExpr", "val" => some (NumberExpr_val call recv args)
  | "clojure.lang.Compiler.NilExpr", "val" => some (NilExpr_val call recv args)
  | "clojure.lang.Compiler.BooleanExpr", "val" => some (BooleanExpr_val call recv args)
  | "clojure.lang.Compiler.StringExpr", "val" => some (StringExpr_val call recv args)
  | "clojure.lang.Compiler.IfExpr", "eval" => some (IfExpr_eval call recv args)
  | "clojure.lang.Compiler.EmptyExpr", "eval" => some (EmptyExpr_eval call recv args)
  | "clojure.lang.Compiler.ListExpr", "eval" => some (ListExpr_eval call recv args)
  | "clojure.lang.Compiler.MapExpr", "eval" => some (MapExpr_eval call recv args)
  | "clojure.lang.Compiler.SetExpr", "eval" => some (SetExpr_eval call recv args)
  | "clojure.lang.Compiler.VectorExpr", "eval" => some (VectorExpr_eval call recv args)
  | "clojure.lang.Compiler.BodyExpr", "eval" => some (BodyExpr_eval call recv args)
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

end CompilerAnalyzerGen
