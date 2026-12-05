import Clj

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace CompilerAnalyzeGen

open Clj

def DefExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 8 then
    ARun.err (.arity "clojure.lang.Compiler.DefExpr/<init>" args.length)
  else
    let source := args.getD 0 Value.nil
    let line := args.getD 1 Value.nil
    let column := args.getD 2 Value.nil
    let var := args.getD 3 Value.nil
    let init := args.getD 4 Value.nil
    let meta_ := args.getD 5 Value.nil
    let initProvided := args.getD 6 Value.nil
    let isDynamic := args.getD 7 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure source)
          Clj.jset this "source" v)
        do
          let this ← (do
            let v ← (pure line)
            Clj.jset this "line" v)
          do
            let this ← (do
              let v ← (pure column)
              Clj.jset this "column" v)
            do
              let this ← (do
                let v ← (pure var)
                Clj.jset this "var" v)
              do
                let this ← (do
                  let v ← (pure init)
                  Clj.jset this "init" v)
                do
                  let this ← (do
                    let v ← (pure meta_)
                    Clj.jset this "meta" v)
                  do
                    let this ← (do
                      let v ← (pure isDynamic)
                      Clj.jset this "isDynamic" v)
                    do
                      let this ← (do
                        let v ← (pure initProvided)
                        Clj.jset this "initProvided" v)
                      pure this

def DefExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.DefExpr" [("var", Value.nil), ("init", Value.nil), ("meta", Value.nil), ("initProvided", Value.bool false), ("isDynamic", Value.bool false), ("source", Value.nil), ("line", Value.long 0), ("column", Value.long 0)]
  match args.length with
  | 8 => DefExpr__init_ call this args
  | _ => pure this

def LiteralExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.LiteralExpr/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def LiteralExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.LiteralExpr" []
  match args.length with
  | 0 => LiteralExpr__init_ call this args
  | _ => pure this

def KeywordExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.KeywordExpr/<init>" args.length)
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

def KeywordExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.KeywordExpr" [("k", Value.nil)]
  match args.length with
  | 1 => KeywordExpr__init_ call this args
  | _ => pure this

def MethodExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.MethodExpr" []
  match args.length with
  | _ => pure this

def NumberExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.NumberExpr/<init>" args.length)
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

def NumberExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.NumberExpr" [("n", Value.nil), ("id", Value.long 0)]
  match args.length with
  | 1 => NumberExpr__init_ call this args
  | _ => pure this

def ConstantExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.ConstantExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def ConstantExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.ConstantExpr.Parser" []
  match args.length with
  | 0 => ConstantExprParser__init_ call this args
  | _ => pure this

def ConstantExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.ConstantExpr/<init>" args.length)
  else
    let v := args.getD 0 Value.nil
    do
      let this ← (do
        LiteralExpr__init_ call this [])
      do
        let this ← (do
          let v ← (pure v)
          Clj.jset this "v" v)
        do
          let this ← (do
            let v ← (pure (Value.long 0))
            Clj.jset this "id" v)
          pure this

def ConstantExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.ConstantExpr" [("v", Value.nil), ("id", Value.long 0)]
  match args.length with
  | 1 => ConstantExpr__init_ call this args
  | _ => pure this

def NilExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.NilExpr/<init>" args.length)
  else
    do
      let this ← (do
        LiteralExpr__init_ call this [])
      pure this

def NilExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.NilExpr" []
  match args.length with
  | 0 => NilExpr__init_ call this args
  | _ => pure this

def BooleanExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.BooleanExpr/<init>" args.length)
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

def BooleanExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)]
  match args.length with
  | 1 => BooleanExpr__init_ call this args
  | _ => pure this

def StringExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.StringExpr/<init>" args.length)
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

def StringExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.StringExpr" [("str", Value.nil)]
  match args.length with
  | 1 => StringExpr__init_ call this args
  | _ => pure this

def MonitorEnterExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.MonitorEnterExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def MonitorEnterExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.MonitorEnterExpr.Parser" []
  match args.length with
  | 0 => MonitorEnterExprParser__init_ call this args
  | _ => pure this

def MonitorEnterExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.MonitorEnterExpr/<init>" args.length)
  else
    let target := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure target)
          Clj.jset this "target" v)
        pure this

def MonitorEnterExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.MonitorEnterExpr" [("target", Value.nil)]
  match args.length with
  | 1 => MonitorEnterExpr__init_ call this args
  | _ => pure this

def MonitorExitExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.MonitorExitExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def MonitorExitExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.MonitorExitExpr.Parser" []
  match args.length with
  | 0 => MonitorExitExprParser__init_ call this args
  | _ => pure this

def MonitorExitExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.MonitorExitExpr/<init>" args.length)
  else
    let target := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure target)
          Clj.jset this "target" v)
        pure this

def MonitorExitExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.MonitorExitExpr" [("target", Value.nil)]
  match args.length with
  | 1 => MonitorExitExpr__init_ call this args
  | _ => pure this

def CatchClause__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 3 then
    ARun.err (.arity "clojure.lang.Compiler.TryExpr.CatchClause/<init>" args.length)
  else
    let c := args.getD 0 Value.nil
    let lb := args.getD 1 Value.nil
    let handler := args.getD 2 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure c)
          Clj.jset this "c" v)
        do
          let this ← (do
            let v ← (pure lb)
            Clj.jset this "lb" v)
          do
            let this ← (do
              let v ← (pure handler)
              Clj.jset this "handler" v)
            pure this

def CatchClause_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.TryExpr.CatchClause" [("c", Value.nil), ("lb", Value.nil), ("handler", Value.nil), ("label", Value.nil), ("endLabel", Value.nil)]
  match args.length with
  | 3 => CatchClause__init_ call this args
  | _ => pure this

def TryExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.TryExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def TryExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.TryExpr.Parser" []
  match args.length with
  | 0 => TryExprParser__init_ call this args
  | _ => pure this

def TryExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 5 then
    ARun.err (.arity "clojure.lang.Compiler.TryExpr/<init>" args.length)
  else
    let tryExpr := args.getD 0 Value.nil
    let catchExprs := args.getD 1 Value.nil
    let finallyExpr := args.getD 2 Value.nil
    let retLocal := args.getD 3 Value.nil
    let finallyLocal := args.getD 4 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure tryExpr)
          Clj.jset this "tryExpr" v)
        do
          let this ← (do
            let v ← (pure catchExprs)
            Clj.jset this "catchExprs" v)
          do
            let this ← (do
              let v ← (pure finallyExpr)
              Clj.jset this "finallyExpr" v)
            do
              let this ← (do
                let v ← (pure retLocal)
                Clj.jset this "retLocal" v)
              do
                let this ← (do
                  let v ← (pure finallyLocal)
                  Clj.jset this "finallyLocal" v)
                pure this

def TryExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.TryExpr" [("tryExpr", Value.nil), ("finallyExpr", Value.nil), ("catchExprs", Value.nil), ("retLocal", Value.long 0), ("finallyLocal", Value.long 0)]
  match args.length with
  | 5 => TryExpr__init_ call this args
  | _ => pure this

def ThrowExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.ThrowExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def ThrowExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.ThrowExpr.Parser" []
  match args.length with
  | 0 => ThrowExprParser__init_ call this args
  | _ => pure this

def ThrowExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.ThrowExpr/<init>" args.length)
  else
    let excExpr := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure excExpr)
          Clj.jset this "excExpr" v)
        pure this

def ThrowExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.ThrowExpr" [("excExpr", Value.nil)]
  match args.length with
  | 1 => ThrowExpr__init_ call this args
  | _ => pure this

def MetaExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 2 then
    ARun.err (.arity "clojure.lang.Compiler.MetaExpr/<init>" args.length)
  else
    let expr := args.getD 0 Value.nil
    let meta_ := args.getD 1 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure expr)
          Clj.jset this "expr" v)
        do
          let this ← (do
            let v ← (pure meta_)
            Clj.jset this "meta" v)
          pure this

def MetaExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.MetaExpr" [("expr", Value.nil), ("meta", Value.nil)]
  match args.length with
  | 2 => MetaExpr__init_ call this args
  | _ => pure this

def IfExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.IfExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def IfExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.IfExpr.Parser" []
  match args.length with
  | 0 => IfExprParser__init_ call this args
  | _ => pure this

def IfExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 5 then
    ARun.err (.arity "clojure.lang.Compiler.IfExpr/<init>" args.length)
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

def IfExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.IfExpr" [("testExpr", Value.nil), ("thenExpr", Value.nil), ("elseExpr", Value.nil), ("line", Value.long 0), ("column", Value.long 0)]
  match args.length with
  | 5 => IfExpr__init_ call this args
  | _ => pure this

def EmptyExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.EmptyExpr/<init>" args.length)
  else
    let coll := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure coll)
          Clj.jset this "coll" v)
        pure this

def EmptyExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.EmptyExpr" [("coll", Value.nil)]
  match args.length with
  | 1 => EmptyExpr__init_ call this args
  | _ => pure this

def ListExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.ListExpr/<init>" args.length)
  else
    let args_ := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure args_)
          Clj.jset this "args" v)
        pure this

def ListExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.ListExpr" [("args", Value.nil)]
  match args.length with
  | 1 => ListExpr__init_ call this args
  | _ => pure this

def MapExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.MapExpr/<init>" args.length)
  else
    let keyvals := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure keyvals)
          Clj.jset this "keyvals" v)
        pure this

def MapExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.MapExpr" [("keyvals", Value.nil)]
  match args.length with
  | 1 => MapExpr__init_ call this args
  | _ => pure this

def SetExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.SetExpr/<init>" args.length)
  else
    let keys := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure keys)
          Clj.jset this "keys" v)
        pure this

def SetExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.SetExpr" [("keys", Value.nil)]
  match args.length with
  | 1 => SetExpr__init_ call this args
  | _ => pure this

def VectorExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.VectorExpr/<init>" args.length)
  else
    let args_ := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure args_)
          Clj.jset this "args" v)
        pure this

def VectorExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.VectorExpr" [("args", Value.nil)]
  match args.length with
  | 1 => VectorExpr__init_ call this args
  | _ => pure this

def InvokeExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 7 then
    ARun.err (.arity "clojure.lang.Compiler.InvokeExpr/<init>" args.length)
  else
    let source := args.getD 0 Value.nil
    let line := args.getD 1 Value.nil
    let column := args.getD 2 Value.nil
    let tag := args.getD 3 Value.nil
    let fexpr := args.getD 4 Value.nil
    let args_ := args.getD 5 Value.nil
    let tailPosition := args.getD 6 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure source)
          Clj.jset this "source" v)
        do
          let this ← (do
            let v ← (pure fexpr)
            Clj.jset this "fexpr" v)
          do
            let this ← (do
              let v ← (pure args_)
              Clj.jset this "args" v)
            do
              let this ← (do
                let v ← (pure line)
                Clj.jset this "line" v)
              do
                let this ← (do
                  let v ← (pure column)
                  Clj.jset this "column" v)
                do
                  let this ← (do
                    let v ← (pure tailPosition)
                    Clj.jset this "tailPosition" v)
                  do
                    let condv7 ← (do
                      let x ← (pure fexpr)
                      let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                      pure (Value.bool b))
                    let condb8 ← Clj.asBool condv7
                    if condb8 then
                      do
                        let fvar ← (do
                          let o ← (pure fexpr)
                          Clj.jfield o "var")
                        do
                          let pvar ← (do
                            let a0 ← (do
                              let r ← (pure fvar)
                              pure Value.nil)
                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/protocolKey")
                            Clj.getV a0 a1)
                          do
                            let condv13 ← ((do
                              let andx9 ← (do
                              let a0 ← (pure pvar)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andp10 ← Clj.asBool andx9
                              if andp10 then
                                (do
                                  let andy11 ← (pure (Value.bool false))
                                  let andq12 ← Clj.asBool andy11
                                  pure (Value.bool andq12))
                              else pure (Value.bool false)))
                            let condb14 ← Clj.asBool condv13
                            if condb14 then
                              do
                                let this ← (do
                                  let v ← (pure (Value.bool true))
                                  Clj.jset this "isProtocol" v)
                                do
                                  let this ← (do
                                    let v ← (do
                                      let a0 ← (do
                                        let o ← (pure fexpr)
                                        Clj.jfield o "var")
                                      Clj.externalV "unmodeled static: clojure.lang.Compiler/registerProtocolCallsite")
                                    Clj.jset this "siteIndex" v)
                                  do
                                    let pon ← (do
                                      let a0 ← (do
                                        let r ← (pure pvar)
                                        Clj.jfield r "root")
                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.InvokeExpr/onKey")
                                      Clj.getV a0 a1)
                                    do
                                      let this ← (do
                                        let v ← (pure Value.nil)
                                        Clj.jset this "protocolOn" v)
                                      do
                                        let condv15 ← (do
                                          let a0 ← (do
                                            let o ← (pure this)
                                            Clj.jfield o "protocolOn")
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb16 ← Clj.asBool condv15
                                        if condb16 then
                                          do
                                            let mmap ← (do
                                              let a0 ← (do
                                                let r ← (pure pvar)
                                                Clj.jfield r "root")
                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.InvokeExpr/methodMapKey")
                                              Clj.getV a0 a1)
                                            do
                                              let mmapVal ← (do
                                                let r ← (pure mmap)
                                                let a0 ← (pure (Value.kw "kw"))
                                                call r "valAt" [a0])
                                              do
                                                let condv19 ← (do
                                                  let a0 ← (pure mmapVal)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                let condb20 ← Clj.asBool condv19
                                                if condb20 then
                                                  Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let mname ← (do
                                                      let a0 ← (do
                                                        let r ← (do
                                                          let o ← (pure mmapVal)
                                                          Clj.jfield o "sym")
                                                        call r "toString" [])
                                                      pure a0)
                                                    do
                                                      let methods ← (do
                                                        let a0 ← (Clj.jfield this "protocolOn")
                                                        let a1 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure (Value.long 1))
                                                          Clj.intSub a0 a1)
                                                        let a2 ← (pure mname)
                                                        let a3 ← (pure (Value.bool false))
                                                        Clj.externalV "unmodeled static: clojure.lang.Reflector/getMethods")
                                                      do
                                                        let condv17 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure methods)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure (Value.long 1))
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb18 ← Clj.asBool condv17
                                                        if condb18 then
                                                          Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let this ← (do
                                                              let v ← (do
                                                                let r ← (pure methods)
                                                                let a0 ← (pure (Value.long 0))
                                                                call r "get" [a0])
                                                              Clj.jset this "onMethod" v)
                                                            do
                                                              let condv1 ← (do
                                                                let a0 ← (pure tag)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb2 ← Clj.asBool condv1
                                                              if condb2 then
                                                                do
                                                                  let this ← (do
                                                                    let v ← (pure tag)
                                                                    Clj.jset this "tag" v)
                                                                  pure ()
                                                              else
                                                                do
                                                                  let condv3 ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                                    pure (Value.bool b))
                                                                  let condb4 ← Clj.asBool condv3
                                                                  if condb4 then
                                                                    do
                                                                      let v ← (do
                                                                        let o ← (pure fexpr)
                                                                        Clj.jfield o "var")
                                                                      do
                                                                        let arglists ← (do
                                                                          let a0 ← (pure Value.nil)
                                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                                                          Clj.getV a0 a1)
                                                                        do
                                                                          let sigTag ← (do
                                                                            let a0 ← (do
                                                                              let r ← (pure args_)
                                                                              Clj.javaCountV r)
                                                                            let a1 ← (pure v)
                                                                            Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/sigTag")
                                                                          do
                                                                            let this ← (do
                                                                              let v ← ((do
                                                                                let condx5 ← (do
                                                                                let a0 ← (pure sigTag)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let condp6 ← Clj.asBool condx5
                                                                                if condp6 then
                                                                                  do
                                                                                    let o ← (pure fexpr)
                                                                                    Clj.jfield o "tag"
                                                                                else
                                                                                  pure sigTag))
                                                                              Clj.jset this "tag" v)
                                                                            pure ()
                                                                  else
                                                                    do
                                                                      let this ← (do
                                                                        let v ← (pure Value.nil)
                                                                        Clj.jset this "tag" v)
                                                                      pure ()
                                                                  pure ()
                                                              pure this
                                        else
                                          do
                                            let condv1 ← (do
                                              let a0 ← (pure tag)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb2 ← Clj.asBool condv1
                                            if condb2 then
                                              do
                                                let this ← (do
                                                  let v ← (pure tag)
                                                  Clj.jset this "tag" v)
                                                pure ()
                                            else
                                              do
                                                let condv3 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                  pure (Value.bool b))
                                                let condb4 ← Clj.asBool condv3
                                                if condb4 then
                                                  do
                                                    let v ← (do
                                                      let o ← (pure fexpr)
                                                      Clj.jfield o "var")
                                                    do
                                                      let arglists ← (do
                                                        let a0 ← (pure Value.nil)
                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                                        Clj.getV a0 a1)
                                                      do
                                                        let sigTag ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure v)
                                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/sigTag")
                                                        do
                                                          let this ← (do
                                                            let v ← ((do
                                                              let condx5 ← (do
                                                              let a0 ← (pure sigTag)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let condp6 ← Clj.asBool condx5
                                                              if condp6 then
                                                                do
                                                                  let o ← (pure fexpr)
                                                                  Clj.jfield o "tag"
                                                              else
                                                                pure sigTag))
                                                            Clj.jset this "tag" v)
                                                          pure ()
                                                else
                                                  do
                                                    let this ← (do
                                                      let v ← (pure Value.nil)
                                                      Clj.jset this "tag" v)
                                                    pure ()
                                                pure ()
                                            pure this
                            else
                              do
                                let condv1 ← (do
                                  let a0 ← (pure tag)
                                  let a1 ← (pure Value.nil)
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let condb2 ← Clj.asBool condv1
                                if condb2 then
                                  do
                                    let this ← (do
                                      let v ← (pure tag)
                                      Clj.jset this "tag" v)
                                    pure ()
                                else
                                  do
                                    let condv3 ← (do
                                      let x ← (pure fexpr)
                                      let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                      pure (Value.bool b))
                                    let condb4 ← Clj.asBool condv3
                                    if condb4 then
                                      do
                                        let v ← (do
                                          let o ← (pure fexpr)
                                          Clj.jfield o "var")
                                        do
                                          let arglists ← (do
                                            let a0 ← (pure Value.nil)
                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                            Clj.getV a0 a1)
                                          do
                                            let sigTag ← (do
                                              let a0 ← (do
                                                let r ← (pure args_)
                                                Clj.javaCountV r)
                                              let a1 ← (pure v)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/sigTag")
                                            do
                                              let this ← (do
                                                let v ← ((do
                                                  let condx5 ← (do
                                                  let a0 ← (pure sigTag)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condp6 ← Clj.asBool condx5
                                                  if condp6 then
                                                    do
                                                      let o ← (pure fexpr)
                                                      Clj.jfield o "tag"
                                                  else
                                                    pure sigTag))
                                                Clj.jset this "tag" v)
                                              pure ()
                                    else
                                      do
                                        let this ← (do
                                          let v ← (pure Value.nil)
                                          Clj.jset this "tag" v)
                                        pure ()
                                    pure ()
                                pure this
                    else
                      do
                        let condv1 ← (do
                          let a0 ← (pure tag)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb2 ← Clj.asBool condv1
                        if condb2 then
                          do
                            let this ← (do
                              let v ← (pure tag)
                              Clj.jset this "tag" v)
                            pure ()
                        else
                          do
                            let condv3 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                            let condb4 ← Clj.asBool condv3
                            if condb4 then
                              do
                                let v ← (do
                                  let o ← (pure fexpr)
                                  Clj.jfield o "var")
                                do
                                  let arglists ← (do
                                    let a0 ← (pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                    Clj.getV a0 a1)
                                  do
                                    let sigTag ← (do
                                      let a0 ← (do
                                        let r ← (pure args_)
                                        Clj.javaCountV r)
                                      let a1 ← (pure v)
                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/sigTag")
                                    do
                                      let this ← (do
                                        let v ← ((do
                                          let condx5 ← (do
                                          let a0 ← (pure sigTag)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                          let condp6 ← Clj.asBool condx5
                                          if condp6 then
                                            do
                                              let o ← (pure fexpr)
                                              Clj.jfield o "tag"
                                          else
                                            pure sigTag))
                                        Clj.jset this "tag" v)
                                      pure ()
                            else
                              do
                                let this ← (do
                                  let v ← (pure Value.nil)
                                  Clj.jset this "tag" v)
                                pure ()
                            pure ()
                        pure this

def InvokeExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.InvokeExpr" [("fexpr", Value.nil), ("tag", Value.nil), ("args", Value.nil), ("line", Value.long 0), ("column", Value.long 0), ("tailPosition", Value.bool false), ("source", Value.nil), ("isProtocol", Value.bool false), ("isDirect", Value.bool false), ("siteIndex", Value.long 0), ("protocolOn", Value.nil), ("onMethod", Value.nil), ("jc", Value.nil)]
  match args.length with
  | 7 => InvokeExpr__init_ call this args
  | _ => pure this

def ObjExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.ObjExpr/<init>" args.length)
  else
    let tag := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure tag)
          Clj.jset this "tag" v)
        pure this

def ObjExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.ObjExpr" [("name", Value.nil), ("internalName", Value.nil), ("thisName", Value.nil), ("objtype", Value.nil), ("tag", Value.nil), ("closes", Value.nil), ("closesExprs", Value.nil), ("volatiles", Value.nil), ("fields", Value.nil), ("hintedFields", Value.nil), ("keywords", Value.nil), ("vars", Value.nil), ("compiledClass", Value.nil), ("line", Value.long 0), ("column", Value.long 0), ("constants", Value.nil), ("usedConstants", Value.nil), ("constantsID", Value.long 0), ("altCtorDrops", Value.long 0), ("keywordCallsites", Value.nil), ("protocolCallsites", Value.nil), ("onceOnly", Value.bool false), ("letfn", Value.bool false), ("src", Value.nil), ("opts", Value.nil), ("classMeta", Value.nil), ("canBeDirect", Value.bool false), ("loader", Value.nil), ("bytecode", Value.jarray []), ("jc", Value.nil)]
  match args.length with
  | 1 => ObjExpr__init_ call this args
  | _ => pure this

def FnExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.FnExpr/<init>" args.length)
  else
    let tag := args.getD 0 Value.nil
    do
      let this ← (do
        let a0 ← (pure tag)
        ObjExpr__init_ call this [a0])
      pure this

def FnExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.FnExpr" [("name", Value.nil), ("internalName", Value.nil), ("thisName", Value.nil), ("objtype", Value.nil), ("tag", Value.nil), ("closes", Value.nil), ("closesExprs", Value.nil), ("volatiles", Value.nil), ("fields", Value.nil), ("hintedFields", Value.nil), ("keywords", Value.nil), ("vars", Value.nil), ("compiledClass", Value.nil), ("line", Value.long 0), ("column", Value.long 0), ("constants", Value.nil), ("usedConstants", Value.nil), ("constantsID", Value.long 0), ("altCtorDrops", Value.long 0), ("keywordCallsites", Value.nil), ("protocolCallsites", Value.nil), ("onceOnly", Value.bool false), ("letfn", Value.bool false), ("src", Value.nil), ("opts", Value.nil), ("classMeta", Value.nil), ("canBeDirect", Value.bool false), ("loader", Value.nil), ("bytecode", Value.jarray []), ("jc", Value.nil), ("variadicMethod", Value.nil), ("methods", Value.nil), ("hasPrimSigs", Value.bool false), ("hasMeta", Value.bool false), ("hasEnclosingMethod", Value.bool false)]
  match args.length with
  | 1 => FnExpr__init_ call this args
  | _ => pure this

def ObjMethod__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 2 then
    ARun.err (.arity "clojure.lang.Compiler.ObjMethod/<init>" args.length)
  else
    let objx := args.getD 0 Value.nil
    let parent := args.getD 1 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure parent)
          Clj.jset this "parent" v)
        do
          let this ← (do
            let v ← (pure objx)
            Clj.jset this "objx" v)
          pure this

def ObjMethod_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.ObjMethod" [("parent", Value.nil), ("locals", Value.nil), ("indexlocals", Value.nil), ("body", Value.nil), ("objx", Value.nil), ("argLocals", Value.nil), ("maxLocal", Value.long 0), ("line", Value.long 0), ("column", Value.long 0), ("usesThis", Value.bool false), ("localsUsedInCatchFinally", Value.nil), ("methodMeta", Value.nil), ("clearRoot", Value.nil)]
  match args.length with
  | 2 => ObjMethod__init_ call this args
  | _ => pure this

def FnMethod__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 2 then
    ARun.err (.arity "clojure.lang.Compiler.FnMethod/<init>" args.length)
  else
    let objx := args.getD 0 Value.nil
    let parent := args.getD 1 Value.nil
    do
      let this ← (do
        let a0 ← (pure objx)
        let a1 ← (pure parent)
        ObjMethod__init_ call this [a0, a1])
      pure this

def FnMethod_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.FnMethod" [("parent", Value.nil), ("locals", Value.nil), ("indexlocals", Value.nil), ("body", Value.nil), ("objx", Value.nil), ("argLocals", Value.nil), ("maxLocal", Value.long 0), ("line", Value.long 0), ("column", Value.long 0), ("usesThis", Value.bool false), ("localsUsedInCatchFinally", Value.nil), ("methodMeta", Value.nil), ("clearRoot", Value.nil), ("reqParms", Value.nil), ("restParm", Value.nil), ("argtypes", Value.jarray []), ("argclasses", Value.jarray []), ("retClass", Value.nil), ("prim", Value.nil)]
  match args.length with
  | 2 => FnMethod__init_ call this args
  | _ => pure this

def LocalBinding__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 6 then
    ARun.err (.arity "clojure.lang.Compiler.LocalBinding/<init>" args.length)
  else
    let num := args.getD 0 Value.nil
    let sym := args.getD 1 Value.nil
    let tag := args.getD 2 Value.nil
    let init := args.getD 3 Value.nil
    let isArg := args.getD 4 Value.nil
    let clearPathRoot := args.getD 5 Value.nil
    do
      let this ← (pure this)
      do
        let condv25 ← ((do
          let andx21 ← (do
          let a0 ← (pure Value.nil)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
          let andp22 ← Clj.asBool andx21
          if andp22 then
            (do
              let andy23 ← (do
          let a0 ← (pure tag)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
              let andq24 ← Clj.asBool andy23
              pure (Value.bool andq24))
          else pure (Value.bool false)))
        let condb26 ← Clj.asBool condv25
        if condb26 then
          Clj.externalV "Java throw at line None"
        else
          do
            let this ← (do
              let v ← (pure num)
              Clj.jset this "idx" v)
            do
              let this ← (do
                let v ← (pure sym)
                Clj.jset this "sym" v)
              do
                let this ← (do
                  let v ← (pure tag)
                  Clj.jset this "tag" v)
                do
                  let this ← (do
                    let v ← (pure init)
                    Clj.jset this "init" v)
                  do
                    let this ← (do
                      let v ← (pure isArg)
                      Clj.jset this "isArg" v)
                    do
                      let this ← (do
                        let v ← (pure clearPathRoot)
                        Clj.jset this "clearPathRoot" v)
                      do
                        let this ← (do
                          let v ← (do
                            let a0 ← (do
                              let r ← (pure sym)
                              pure (Clj.symbolField r "name"))
                            pure a0)
                          Clj.jset this "name" v)
                        pure this

def LocalBinding_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.LocalBinding" [("sym", Value.nil), ("tag", Value.nil), ("init", Value.nil), ("idx", Value.long 0), ("name", Value.nil), ("isArg", Value.bool false), ("clearPathRoot", Value.nil), ("canBeCleared", Value.bool false), ("recurMistmatch", Value.bool false), ("used", Value.bool false), ("hjc", Value.nil), ("jc", Value.nil)]
  match args.length with
  | 6 => LocalBinding__init_ call this args
  | _ => pure this

def BodyExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.BodyExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def BodyExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.BodyExpr.Parser" []
  match args.length with
  | 0 => BodyExprParser__init_ call this args
  | _ => pure this

def BodyExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 1 then
    ARun.err (.arity "clojure.lang.Compiler.BodyExpr/<init>" args.length)
  else
    let exprs := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure exprs)
          Clj.jset this "exprs" v)
        pure this

def BodyExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.BodyExpr" [("exprs", Value.nil)]
  match args.length with
  | 1 => BodyExpr__init_ call this args
  | _ => pure this

def BindingInit__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 2 then
    ARun.err (.arity "clojure.lang.Compiler.BindingInit/<init>" args.length)
  else
    let binding := args.getD 0 Value.nil
    let init := args.getD 1 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure binding)
          Clj.jset this "binding" v)
        do
          let this ← (do
            let v ← (pure init)
            Clj.jset this "init" v)
          pure this

def BindingInit_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.BindingInit" [("binding", Value.nil), ("init", Value.nil)]
  match args.length with
  | 2 => BindingInit__init_ call this args
  | _ => pure this

def LetFnExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.LetFnExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def LetFnExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.LetFnExpr.Parser" []
  match args.length with
  | 0 => LetFnExprParser__init_ call this args
  | _ => pure this

def LetFnExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 2 then
    ARun.err (.arity "clojure.lang.Compiler.LetFnExpr/<init>" args.length)
  else
    let bindingInits := args.getD 0 Value.nil
    let body := args.getD 1 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure bindingInits)
          Clj.jset this "bindingInits" v)
        do
          let this ← (do
            let v ← (pure body)
            Clj.jset this "body" v)
          pure this

def LetFnExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.LetFnExpr" [("bindingInits", Value.nil), ("body", Value.nil)]
  match args.length with
  | 2 => LetFnExpr__init_ call this args
  | _ => pure this

def LetExprParser__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 0 then
    ARun.err (.arity "clojure.lang.Compiler.LetExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def LetExprParser_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.LetExpr.Parser" []
  match args.length with
  | 0 => LetExprParser__init_ call this args
  | _ => pure this

def LetExpr__init_ (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
  if args.length != 3 then
    ARun.err (.arity "clojure.lang.Compiler.LetExpr/<init>" args.length)
  else
    let bindingInits := args.getD 0 Value.nil
    let body := args.getD 1 Value.nil
    let isLoop := args.getD 2 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure bindingInits)
          Clj.jset this "bindingInits" v)
        do
          let this ← (do
            let v ← (pure body)
            Clj.jset this "body" v)
          do
            let this ← (do
              let v ← (pure isLoop)
              Clj.jset this "isLoop" v)
            pure this

def LetExpr_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler.LetExpr" [("bindingInits", Value.nil), ("body", Value.nil), ("isLoop", Value.bool false)]
  match args.length with
  | 3 => LetExpr__init_ call this args
  | _ => pure this

def Compiler_new (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
  let this := Value.jobj "clojure.lang.Compiler" []
  match args.length with
  | _ => pure this

mutual
  partial def DefExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.DefExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let a0 ← (pure gen)
          let a1 ← (Clj.jfield this "var")
          Clj.ARun.asmInvoke "emitVar" [])
        do
          let condv51 ← (Clj.jfield this "isDynamic")
          let condb52 ← Clj.asBool condv51
          if condb52 then
            do
              let _ ← (do
                let a0 ← (Clj.jfield this "isDynamic")
                Clj.ARun.asmInvoke "push" [a0])
              do
                let _ ← (do
                  let a0 ← (pure (Value.str "clojure.lang.Var"))
                  let a1 ← (pure (Value.str "setDynamic"))
                  Clj.ARun.asmInvoke "invokeVirtual" [a0, a1])
                pure ()
          else
            pure ()
          do
            let condv61 ← (do
              let a0 ← (Clj.jfield this "meta")
              let a1 ← (pure Value.nil)
              pure (Value.bool ((!Clj.identicalV a0 a1))))
            let condb62 ← Clj.asBool condv61
            if condb62 then
              do
                let condv67 ← ((do
                  let andx63 ← (Clj.jfield this "initProvided")
                  let andp64 ← Clj.asBool andx63
                  if andp64 then
                    pure (Value.bool true)
                  else
                    (do
                      let andy65 ← (pure (Value.bool true))
                      let andq66 ← Clj.asBool andy65
                      pure (Value.bool andq66))))
                let condb68 ← Clj.asBool condv67
                if condb68 then
                  do
                    let _ ← (do
                      Clj.ARun.asmInvoke "dup" [])
                    do
                      let _ ← (do
                        let r ← (Clj.jfield this "meta")
                        let a0 ← (pure (Value.kw "EXPRESSION"))
                        let a1 ← (pure objx)
                        let a2 ← (pure gen)
                        call r "emit" [a0, a1, a2])
                      do
                        let _ ← (do
                          let a0 ← (pure (Value.str "clojure.lang.IPersistentMap"))
                          Clj.ARun.asmInvoke "checkCast" [a0])
                        do
                          let _ ← (do
                            let a0 ← (pure (Value.str "clojure.lang.Var"))
                            let a1 ← (pure (Value.str "setMeta"))
                            Clj.ARun.asmInvoke "invokeVirtual" [a0, a1])
                          pure ()
                else
                  pure ()
                pure ()
            else
              pure ()
            do
              let condv71 ← (Clj.jfield this "initProvided")
              let condb72 ← Clj.asBool condv71
              if condb72 then
                do
                  let _ ← (do
                    Clj.ARun.asmInvoke "dup" [])
                  do
                    let condv73 ← (do
                      let x ← (Clj.jfield this "init")
                      let b ← Clj.isInstance x "clojure.lang.Compiler.FnExpr"
                      pure (Value.bool b))
                    let condb74 ← Clj.asBool condv73
                    if condb74 then
                      do
                        let _ ← (do
                          let r ← (Clj.jfield this "init")
                          let a0 ← (pure objx)
                          let a1 ← (pure gen)
                          call r "emitForDefn" [a0, a1])
                        pure ()
                    else
                      do
                        let _ ← (do
                          let r ← (Clj.jfield this "init")
                          let a0 ← (pure (Value.kw "EXPRESSION"))
                          let a1 ← (pure objx)
                          let a2 ← (pure gen)
                          call r "emit" [a0, a1, a2])
                        pure ()
                    do
                      let _ ← (do
                        let a0 ← (pure (Value.str "clojure.lang.Var"))
                        let a1 ← (pure (Value.str "bindRoot"))
                        Clj.ARun.asmInvoke "invokeVirtual" [a0, a1])
                      pure ()
              else
                pure ()
              do
                let condv75 ← (do
                  let a0 ← (pure context)
                  let a1 ← (pure (Value.kw "STATEMENT"))
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb76 ← Clj.asBool condv75
                if condb76 then
                  do
                    let _ ← (do
                      Clj.ARun.asmInvoke "pop" [])
                    pure ()
                else
                  pure ()
                pure Value.nil
  partial def LiteralExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.LiteralExpr/eval" args.length)
    else
      do
        let r ← (pure this)
        call r "val" []
  partial def KeywordExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.KeywordExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let a0 ← (pure gen)
          let a1 ← (Clj.jfield this "k")
          Clj.ARun.asmInvoke "emitKeyword" [])
        do
          let condv77 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb78 ← Clj.asBool condv77
          if condb78 then
            do
              let _ ← (do
                Clj.ARun.asmInvoke "pop" [])
              pure ()
          else
            pure ()
          pure Value.nil
  partial def KeywordExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.KeywordExpr/val" args.length)
    else
      Clj.jfield this "k"
  partial def MethodExpr_emitArgsAsArray (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.MethodExpr/emitArgsAsArray" args.length)
    else
      let args_ := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let a0 ← (do
            let r ← (pure args_)
            Clj.javaCountV r)
          Clj.ARun.asmInvoke "push" [a0])
        do
          let _ ← (do
            let a0 ← (pure (Value.str "java.lang.Object"))
            Clj.ARun.asmInvoke "newArray" [a0])
          do
            let mut i := (← (pure (Value.long 0)))
            do
              let mut done1 := false
              while !done1 do
                do
                  let condv79 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (pure args_)
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb80 ← Clj.asBool condv79
                  if condb80 then
                    do
                      let _ ← (do
                        Clj.ARun.asmInvoke "dup" [])
                      do
                        let _ ← (do
                          let a0 ← (pure i)
                          Clj.ARun.asmInvoke "push" [a0])
                        do
                          let _ ← (do
                            let r ← (do
                              let r ← (pure args_)
                              let a0 ← (pure i)
                              Clj.vectorNthV r a0)
                            let a0 ← (pure (Value.kw "EXPRESSION"))
                            let a1 ← (pure objx)
                            let a2 ← (pure gen)
                            call r "emit" [a0, a1, a2])
                          do
                            let _ ← (do
                              let a0 ← (pure (Value.str "java.lang.Object"))
                              Clj.ARun.asmInvoke "arrayStore" [a0])
                            do
                              i := (← (Clj.intAdd i (Value.long 1)))
                              pure ()
                  else
                    done1 := true
            pure Value.nil
  partial def NumberExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.NumberExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let condv81 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "STATEMENT"))
          pure (Value.bool ((!Clj.identicalV a0 a1))))
        let condb82 ← Clj.asBool condv81
        if condb82 then
          do
            let _ ← (do
              let a0 ← (pure gen)
              let a1 ← (Clj.jfield this "id")
              Clj.ARun.asmInvoke "emitConstant" [])
            pure ()
        else
          pure ()
        pure Value.nil
  partial def NumberExpr_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler.NumberExpr/parse" args.length)
    else
      let form := args.getD 0 Value.nil
      do
        let condv91 ← ((do
          let andx87 ← ((do
          let andx83 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Integer"
          pure (Value.bool b))
          let andp84 ← Clj.asBool andx83
          if andp84 then
            pure (Value.bool true)
          else
            (do
              let andy85 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Double"
          pure (Value.bool b))
              let andq86 ← Clj.asBool andy85
              pure (Value.bool andq86))))
          let andp88 ← Clj.asBool andx87
          if andp88 then
            pure (Value.bool true)
          else
            (do
              let andy89 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Long"
          pure (Value.bool b))
              let andq90 ← Clj.asBool andy89
              pure (Value.bool andq90))))
        let condb92 ← Clj.asBool condv91
        if condb92 then
          do
            let a0 ← (pure form)
            NumberExpr_new call [a0]
        else
          do
            let a0 ← (pure form)
            ConstantExpr_new call [a0]
  partial def NumberExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.NumberExpr/val" args.length)
    else
      Clj.jfield this "n"
  partial def ConstantExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.ConstantExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let argCount ← (do
          let a0 ← (do
            let a0 ← (pure form)
            Clj.javaCountV a0)
          let a1 ← (pure (Value.long 1))
          Clj.intSub a0 a1)
        do
          let condv117 ← (do
            let a0 ← (pure argCount)
            let a1 ← (pure (Value.long 1))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb118 ← Clj.asBool condv117
          if condb118 then
            do
              let exData ← (Clj.externalV "unmodeled new: clojure.lang.PersistentArrayMap")
              Clj.externalV "Java throw at line None"
          else
            do
              let v ← (do
                let a0 ← (pure form)
                Clj.secondV a0)
              do
                let condv111 ← (do
                  let a0 ← (pure v)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb112 ← Clj.asBool condv111
                if condb112 then
                  pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
                else
                  do
                    let condv113 ← (do
                      let a0 ← (pure v)
                      let a1 ← (pure (Value.bool true))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb114 ← Clj.asBool condv113
                    if condb114 then
                      pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
                    else
                      do
                        let condv115 ← (do
                          let a0 ← (pure v)
                          let a1 ← (pure (Value.bool false))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let condb116 ← Clj.asBool condv115
                        if condb116 then
                          pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                        else
                          do
                            let condv93 ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "java.lang.Number"
                              pure (Value.bool b))
                            let condb94 ← Clj.asBool condv93
                            if condb94 then
                              do
                                let a0 ← (pure v)
                                NumberExpr_parse call [a0]
                            else
                              do
                                let condv95 ← (do
                                  let x ← (pure v)
                                  let b ← Clj.isInstance x "java.lang.String"
                                  pure (Value.bool b))
                                let condb96 ← Clj.asBool condv95
                                if condb96 then
                                  do
                                    let a0 ← (pure v)
                                    StringExpr_new call [a0]
                                else
                                  do
                                    let condv109 ← ((do
                                      let andx105 ← ((do
                                      let andx97 ← (do
                                      let x ← (pure v)
                                      let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                      pure (Value.bool b))
                                      let andp98 ← Clj.asBool andx97
                                      if andp98 then
                                        (do
                                          let andy99 ← (do
                                      let a0 ← (do
                                        let r ← (pure v)
                                        Clj.javaCountV r)
                                      let a1 ← (pure (Value.long 0))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let andq100 ← Clj.asBool andy99
                                          pure (Value.bool andq100))
                                      else pure (Value.bool false)))
                                      let andp106 ← Clj.asBool andx105
                                      if andp106 then
                                        (do
                                          let andy107 ← ((do
                                      let andx101 ← (do
                                      let x ← (do
                                        let x ← (pure v)
                                        let b ← Clj.isInstance x "clojure.lang.IObj"
                                        pure (Value.bool b))
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                      let andp102 ← Clj.asBool andx101
                                      if andp102 then
                                        pure (Value.bool true)
                                      else
                                        (do
                                          let andy103 ← (do
                                      let a0 ← (do
                                        let r ← (pure v)
                                        pure Value.nil)
                                      let a1 ← (pure Value.nil)
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let andq104 ← Clj.asBool andy103
                                          pure (Value.bool andq104))))
                                          let andq108 ← Clj.asBool andy107
                                          pure (Value.bool andq108))
                                      else pure (Value.bool false)))
                                    let condb110 ← Clj.asBool condv109
                                    if condb110 then
                                      do
                                        let a0 ← (pure v)
                                        EmptyExpr_new call [a0]
                                    else
                                      do
                                        let a0 ← (pure v)
                                        ConstantExpr_new call [a0]
  partial def ConstantExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.ConstantExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let a0 ← (pure gen)
          let a1 ← (Clj.jfield this "id")
          Clj.ARun.asmInvoke "emitConstant" [])
        do
          let condv119 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb120 ← Clj.asBool condv119
          if condb120 then
            do
              let _ ← (do
                Clj.ARun.asmInvoke "pop" [])
              pure ()
          else
            pure ()
          pure Value.nil
  partial def ConstantExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.ConstantExpr/val" args.length)
    else
      Clj.jfield this "v"
  partial def NilExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.NilExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let a0 ← (pure (Value.str "ACONST_NULL"))
          Clj.ARun.asmInvoke "visitInsn" [a0])
        do
          let condv121 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb122 ← Clj.asBool condv121
          if condb122 then
            do
              let _ ← (do
                Clj.ARun.asmInvoke "pop" [])
              pure ()
          else
            pure ()
          pure Value.nil
  partial def NilExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.NilExpr/val" args.length)
    else
      pure Value.nil
  partial def BooleanExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.BooleanExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let condv125 ← (Clj.jfield this "val")
        let condb126 ← Clj.asBool condv125
        if condb126 then
          do
            let _ ← (do
              let a0 ← (pure (Value.str "java.lang.Boolean"))
              let a1 ← (pure (Value.str "TRUE"))
              let a2 ← (pure (Value.str "java.lang.Boolean"))
              Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
            pure ()
        else
          do
            let _ ← (do
              let a0 ← (pure (Value.str "java.lang.Boolean"))
              let a1 ← (pure (Value.str "FALSE"))
              let a2 ← (pure (Value.str "java.lang.Boolean"))
              Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
            pure ()
        do
          let condv127 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb128 ← Clj.asBool condv127
          if condb128 then
            do
              let _ ← (do
                Clj.ARun.asmInvoke "pop" [])
              pure ()
          else
            pure ()
          pure Value.nil
  partial def BooleanExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.BooleanExpr/val" args.length)
    else
      (do
        let condx129 ← (Clj.jfield this "val")
        let condp130 ← Clj.asBool condx129
        if condp130 then
          pure (Value.bool true)
        else
          pure (Value.bool false))
  partial def StringExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.StringExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let condv131 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "STATEMENT"))
          pure (Value.bool ((!Clj.identicalV a0 a1))))
        let condb132 ← Clj.asBool condv131
        if condb132 then
          do
            let _ ← (do
              let a0 ← (Clj.jfield this "str")
              Clj.ARun.asmInvoke "push" [a0])
            pure ()
        else
          pure ()
        pure Value.nil
  partial def StringExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.StringExpr/val" args.length)
    else
      Clj.jfield this "str"
  partial def MonitorEnterExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.MonitorEnterExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let a0 ← (do
          let a0 ← (pure (Value.kw "EXPRESSION"))
          let a1 ← (do
            let a0 ← (pure form)
            Clj.secondV a0)
          Compiler_analyze_2 call [a0, a1])
        MonitorEnterExpr_new call [a0]
  partial def MonitorExitExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.MonitorExitExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let a0 ← (do
          let a0 ← (pure (Value.kw "EXPRESSION"))
          let a1 ← (do
            let a0 ← (pure form)
            Clj.secondV a0)
          Compiler_analyze_2 call [a0, a1])
        MonitorExitExpr_new call [a0]
  partial def TryExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.TryExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let frm := args.getD 1 Value.nil
      do
        let form ← (pure frm)
        do
          let condv173 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "RETURN"))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb174 ← Clj.asBool condv173
          if condb174 then
            do
              let a0 ← (pure context)
              let a1 ← (do
                let a0 ← (do
                  let a0 ← (pure (Value.sym "fn*"))
                  let a1 ← (pure (Value.vec []))
                  let a2 ← (pure form)
                  Clj.listV [a0, a1, a2])
                Clj.listV [a0])
              Compiler_analyze_2 call [a0, a1]
          else
            do
              let mut body := (← (pure (Value.vec [])))
              do
                let mut catches := (← (pure (Value.vec [])))
                do
                  let mut bodyExpr := (← (pure Value.nil))
                  do
                    let mut finallyExpr := (← (pure Value.nil))
                    do
                      let mut caught := (← (pure (Value.bool false)))
                      do
                        let retLocal ← (Clj.ARun.getAndIncLocalNum)
                        do
                          let finallyLocal ← (Clj.ARun.getAndIncLocalNum)
                          do
                            let mut fs := (← (do
                              let r ← (pure form)
                              Clj.nextV r))
                            do
                              let mut done1 := false
                              while !done1 do
                                do
                                  let condv169 ← (do
                                    let a0 ← (pure fs)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb170 ← Clj.asBool condv169
                                  if condb170 then
                                    do
                                      let f ← (do
                                        let r ← (pure fs)
                                        Clj.firstV r)
                                      do
                                        let op ← ((do
                                          let condx133 ← (do
                                          let x ← (pure f)
                                          let b ← Clj.isInstance x "clojure.lang.ISeq"
                                          pure (Value.bool b))
                                          let condp134 ← Clj.asBool condx133
                                          if condp134 then
                                            do
                                              let r ← (pure f)
                                              Clj.firstV r
                                          else
                                            pure Value.nil))
                                        do
                                          let condv139 ← ((do
                                            let andx135 ← (do
                                            let x ← (do
                                              let a0 ← (pure op)
                                              let a1 ← (pure (Value.sym "catch"))
                                              Clj.equivV a0 a1)
                                            let b ← Clj.asBool x
                                            pure (Value.bool (!b)))
                                            let andp136 ← Clj.asBool andx135
                                            if andp136 then
                                              (do
                                                let andy137 ← (do
                                            let x ← (do
                                              let a0 ← (pure op)
                                              let a1 ← (pure (Value.sym "finally"))
                                              Clj.equivV a0 a1)
                                            let b ← Clj.asBool x
                                            pure (Value.bool (!b)))
                                                let andq138 ← Clj.asBool andy137
                                                pure (Value.bool andq138))
                                            else pure (Value.bool false)))
                                          let condb140 ← Clj.asBool condv139
                                          if condb140 then
                                            do
                                              let condv141 ← (pure caught)
                                              let condb142 ← Clj.asBool condv141
                                              if condb142 then
                                                do
                                                  let _ ← (Clj.externalV "Java throw at line None")
                                              else
                                                do
                                                  body := (← (do
                                                    let r ← (pure body)
                                                    let a0 ← (pure f)
                                                    Clj.conjV r a0))
                                                  do
                                                    fs := (← (do
                                                      let r ← (pure fs)
                                                      Clj.nextV r))
                                                    pure ()
                                          else
                                            do
                                              let condv155 ← (do
                                                let a0 ← (pure bodyExpr)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let condb156 ← Clj.asBool condv155
                                              if condb156 then
                                                do
                                                  let _ ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure Value.nil)
                                                      let a1 ← (pure (Value.bool true))
                                                      let a2 ← (pure (Value.kw "METHOD_RETURN_CONTEXT"))
                                                      let a3 ← (pure Value.nil)
                                                      pure (Value.mapv [(a0, a1), (a2, a3)]))
                                                    Clj.ARun.pushBindingsV a0)
                                                  do
                                                    bodyExpr := (← (do
                                                      let r ← (do
                                                        BodyExprParser_new call [])
                                                      let a0 ← (pure context)
                                                      let a1 ← (do
                                                        let a0 ← (pure body)
                                                        Clj.seqV a0)
                                                      call r "parse" [a0, a1]))
                                                    pure ()
                                              else
                                                pure ()
                                              do
                                                let condv157 ← (do
                                                  let a0 ← (pure op)
                                                  let a1 ← (pure (Value.sym "catch"))
                                                  Clj.equivV a0 a1)
                                                let condb158 ← Clj.asBool condv157
                                                if condb158 then
                                                  do
                                                    let c ← (pure Value.nil)
                                                    do
                                                      let condv165 ← (do
                                                        let a0 ← (pure c)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let condb166 ← Clj.asBool condv165
                                                      if condb166 then
                                                        do
                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                      else
                                                        do
                                                          let condv163 ← (do
                                                            let x ← (do
                                                              let x ← (do
                                                                let a0 ← (pure f)
                                                                Clj.thirdV a0)
                                                              let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                              pure (Value.bool b))
                                                            let b ← Clj.asBool x
                                                            pure (Value.bool (!b)))
                                                          let condb164 ← Clj.asBool condv163
                                                          if condb164 then
                                                            do
                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                          else
                                                            do
                                                              let sym ← (do
                                                                let a0 ← (pure f)
                                                                Clj.thirdV a0)
                                                              do
                                                                let condv161 ← (do
                                                                  let a0 ← (do
                                                                    let r ← (pure sym)
                                                                    pure (Clj.symbolField r "ns"))
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb162 ← Clj.asBool condv161
                                                                if condb162 then
                                                                  do
                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  do
                                                                    let dynamicBindings ← (do
                                                                      let a0 ← (pure (Value.kw "LOCAL_ENV"))
                                                                      let a1 ← (Clj.ARun.getLocalEnv)
                                                                      let a2 ← (pure (Value.kw "NEXT_LOCAL_NUM"))
                                                                      let a3 ← (Clj.ARun.getNextLocal)
                                                                      let a4 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/IN_CATCH_FINALLY")
                                                                      let a5 ← (pure (Value.bool true))
                                                                      pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5)]))
                                                                    do
                                                                      let _ ← (do
                                                                        let a0 ← (pure dynamicBindings)
                                                                        Clj.ARun.pushBindingsV a0)
                                                                      do
                                                                        let lb ← (do
                                                                          let a0 ← (pure sym)
                                                                          let a1 ← ((do
                                                                            let condx159 ← (do
                                                                            let x ← (do
                                                                              let a0 ← (pure f)
                                                                              Clj.secondV a0)
                                                                            let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                            pure (Value.bool b))
                                                                            let condp160 ← Clj.asBool condx159
                                                                            if condp160 then
                                                                              do
                                                                                let a0 ← (pure f)
                                                                                Clj.secondV a0
                                                                            else
                                                                              pure Value.nil))
                                                                          let a2 ← (pure Value.nil)
                                                                          let a3 ← (pure (Value.bool false))
                                                                          Clj.ARun.registerLocalV a0 a1 a2 a3)
                                                                        do
                                                                          let handler ← (do
                                                                            let r ← (do
                                                                              BodyExprParser_new call [])
                                                                            let a0 ← (pure (Value.kw "EXPRESSION"))
                                                                            let a1 ← (do
                                                                              let a0 ← (do
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure f)
                                                                                  Clj.nextV a0)
                                                                                Clj.nextV a0)
                                                                              Clj.nextV a0)
                                                                            call r "parse" [a0, a1])
                                                                          do
                                                                            catches := (← (do
                                                                              let r ← (pure catches)
                                                                              let a0 ← (do
                                                                                let a0 ← (pure c)
                                                                                let a1 ← (pure lb)
                                                                                let a2 ← (pure handler)
                                                                                CatchClause_new call [a0, a1, a2])
                                                                              Clj.conjV r a0))
                                                                            do
                                                                              caught := (← (pure (Value.bool true)))
                                                                              do
                                                                                fs := (← (do
                                                                                  let r ← (pure fs)
                                                                                  Clj.nextV r))
                                                                                pure ()
                                                else
                                                  do
                                                    let condv167 ← (do
                                                      let a0 ← (do
                                                        let r ← (pure fs)
                                                        Clj.nextV r)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb168 ← Clj.asBool condv167
                                                    if condb168 then
                                                      do
                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                    else
                                                      do
                                                        let _ ← (do
                                                          let a0 ← (do
                                                            let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/IN_CATCH_FINALLY")
                                                            let a1 ← (pure (Value.bool true))
                                                            pure (Value.mapv [(a0, a1)]))
                                                          Clj.ARun.pushBindingsV a0)
                                                        do
                                                          finallyExpr := (← (do
                                                            let r ← (do
                                                              BodyExprParser_new call [])
                                                            let a0 ← (pure (Value.kw "STATEMENT"))
                                                            let a1 ← (do
                                                              let a0 ← (pure f)
                                                              Clj.nextV a0)
                                                            call r "parse" [a0, a1]))
                                                          do
                                                            fs := (← (do
                                                              let r ← (pure fs)
                                                              Clj.nextV r))
                                                            pure ()
                                  else
                                    done1 := true
                            do
                              let condv171 ← (do
                                let a0 ← (pure bodyExpr)
                                let a1 ← (pure Value.nil)
                                pure (Value.bool (Clj.identicalV a0 a1)))
                              let condb172 ← Clj.asBool condv171
                              if condb172 then
                                do
                                  let _ ← (do
                                    let a0 ← (do
                                      let a0 ← (pure Value.nil)
                                      let a1 ← (pure (Value.bool true))
                                      pure (Value.mapv [(a0, a1)]))
                                    Clj.ARun.pushBindingsV a0)
                                  do
                                    bodyExpr := (← (do
                                      let r ← (do
                                        BodyExprParser_new call [])
                                      let a0 ← (pure context)
                                      let a1 ← (do
                                        let a0 ← (pure body)
                                        Clj.seqV a0)
                                      call r "parse" [a0, a1]))
                                    pure bodyExpr
                              else
                                do
                                  let a0 ← (pure bodyExpr)
                                  let a1 ← (pure catches)
                                  let a2 ← (pure finallyExpr)
                                  let a3 ← (pure retLocal)
                                  let a4 ← (pure finallyLocal)
                                  TryExpr_new call [a0, a1, a2, a3, a4]
  partial def TryExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.TryExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let startTry ← (do
          Clj.ARun.asmInvoke "newLabel" [])
        do
          let endTry ← (do
            Clj.ARun.asmInvoke "newLabel" [])
          do
            let end_ ← (do
              Clj.ARun.asmInvoke "newLabel" [])
            do
              let ret ← (do
                Clj.ARun.asmInvoke "newLabel" [])
              do
                let finallyLabel ← (do
                  Clj.ARun.asmInvoke "newLabel" [])
                do
                  let mut i := (← (pure (Value.long 0)))
                  do
                    let mut done1 := false
                    while !done1 do
                      do
                        let condv175 ← (do
                          let a0 ← (pure i)
                          let a1 ← (do
                            let r ← (Clj.jfield this "catchExprs")
                            Clj.javaCountV r)
                          Clj.lt a0 a1)
                        let condb176 ← Clj.asBool condv175
                        if condb176 then
                          do
                            let mut clause := (← (do
                              let r ← (Clj.jfield this "catchExprs")
                              let a0 ← (pure i)
                              Clj.vectorNthV r a0))
                            do
                              do
                                let v ← (do
                                  Clj.ARun.asmInvoke "newLabel" [])
                                clause := (← (Clj.jset clause "label" v))
                              do
                                do
                                  let v ← (do
                                    Clj.ARun.asmInvoke "newLabel" [])
                                  clause := (← (Clj.jset clause "endLabel" v))
                                do
                                  i := (← (Clj.intAdd i (Value.long 1)))
                                  pure ()
                        else
                          done1 := true
                  do
                    let _ ← (do
                      let a0 ← (pure startTry)
                      Clj.ARun.asmInvoke "mark" [])
                    do
                      let _ ← (do
                        let r ← (Clj.jfield this "tryExpr")
                        let a0 ← (pure context)
                        let a1 ← (pure objx)
                        let a2 ← (pure gen)
                        call r "emit" [a0, a1, a2])
                      do
                        let condv355 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "STATEMENT"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb356 ← Clj.asBool condv355
                        if condb356 then
                          do
                            let _ ← (do
                              let a0 ← (do
                                let r ← (pure (Value.str "java.lang.Object"))
                                let a0 ← (pure (Value.str "ISTORE"))
                                let t := Clj.valueString r
                                let op := Clj.valueString a0
                                pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                              let a1 ← (Clj.jfield this "retLocal")
                              Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                            pure ()
                        else
                          pure ()
                        do
                          let _ ← (do
                            let a0 ← (pure endTry)
                            Clj.ARun.asmInvoke "mark" [])
                          do
                            let condv445 ← (do
                              let a0 ← (Clj.jfield this "finallyExpr")
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let condb446 ← Clj.asBool condv445
                            if condb446 then
                              do
                                let _ ← (do
                                  let r ← (Clj.jfield this "finallyExpr")
                                  let a0 ← (pure (Value.kw "STATEMENT"))
                                  let a1 ← (pure objx)
                                  let a2 ← (pure gen)
                                  call r "emit" [a0, a1, a2])
                                pure ()
                            else
                              pure ()
                            do
                              let _ ← (do
                                let a0 ← (pure ret)
                                Clj.ARun.asmInvoke "goTo" [])
                              do
                                let mut i_447 := (← (pure (Value.long 0)))
                                do
                                  let mut done53 := false
                                  while !done53 do
                                    do
                                      let condv455 ← (do
                                        let a0 ← (pure i_447)
                                        let a1 ← (do
                                          let r ← (Clj.jfield this "catchExprs")
                                          Clj.javaCountV r)
                                        Clj.lt a0 a1)
                                      let condb456 ← Clj.asBool condv455
                                      if condb456 then
                                        do
                                          let mut clause_448 := (← (do
                                            let r ← (Clj.jfield this "catchExprs")
                                            let a0 ← (pure i_447)
                                            Clj.vectorNthV r a0))
                                          do
                                            let _ ← (do
                                              let a0 ← (do
                                                let o ← (pure clause_448)
                                                Clj.jfield o "label")
                                              Clj.ARun.asmInvoke "mark" [])
                                            do
                                              let _ ← (do
                                                let a0 ← (do
                                                  let r ← (pure (Value.str "java.lang.Object"))
                                                  let a0 ← (pure (Value.str "ISTORE"))
                                                  let t := Clj.valueString r
                                                  let op := Clj.valueString a0
                                                  pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                                                let a1 ← (do
                                                  let o ← (do
                                                    let o ← (pure clause_448)
                                                    Clj.jfield o "lb")
                                                  Clj.jfield o "idx")
                                                Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                                              do
                                                let _ ← (do
                                                  let r ← (do
                                                    let o ← (pure clause_448)
                                                    Clj.jfield o "handler")
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure objx)
                                                  let a2 ← (pure gen)
                                                  call r "emit" [a0, a1, a2])
                                                do
                                                  let condv451 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure (Value.kw "STATEMENT"))
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb452 ← Clj.asBool condv451
                                                  if condb452 then
                                                    do
                                                      let _ ← (do
                                                        let a0 ← (do
                                                          let r ← (pure (Value.str "java.lang.Object"))
                                                          let a0 ← (pure (Value.str "ISTORE"))
                                                          let t := Clj.valueString r
                                                          let op := Clj.valueString a0
                                                          pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                                                        let a1 ← (Clj.jfield this "retLocal")
                                                        Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                                                      pure ()
                                                  else
                                                    pure ()
                                                  do
                                                    let _ ← (do
                                                      let a0 ← (do
                                                        let o ← (pure clause_448)
                                                        Clj.jfield o "endLabel")
                                                      Clj.ARun.asmInvoke "mark" [])
                                                    do
                                                      let condv453 ← (do
                                                        let a0 ← (Clj.jfield this "finallyExpr")
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let condb454 ← Clj.asBool condv453
                                                      if condb454 then
                                                        do
                                                          let _ ← (do
                                                            let r ← (Clj.jfield this "finallyExpr")
                                                            let a0 ← (pure (Value.kw "STATEMENT"))
                                                            let a1 ← (pure objx)
                                                            let a2 ← (pure gen)
                                                            call r "emit" [a0, a1, a2])
                                                          pure ()
                                                      else
                                                        pure ()
                                                      do
                                                        let _ ← (do
                                                          let a0 ← (pure ret)
                                                          Clj.ARun.asmInvoke "goTo" [])
                                                        do
                                                          i_447 := (← (Clj.intAdd i_447 (Value.long 1)))
                                                          pure ()
                                      else
                                        done53 := true
                                do
                                  let condv495 ← (do
                                    let a0 ← (Clj.jfield this "finallyExpr")
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb496 ← Clj.asBool condv495
                                  if condb496 then
                                    do
                                      let _ ← (do
                                        let a0 ← (pure finallyLabel)
                                        Clj.ARun.asmInvoke "mark" [])
                                      do
                                        let _ ← (do
                                          let a0 ← (do
                                            let r ← (pure (Value.str "java.lang.Object"))
                                            let a0 ← (pure (Value.str "ISTORE"))
                                            let t := Clj.valueString r
                                            let op := Clj.valueString a0
                                            pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                                          let a1 ← (Clj.jfield this "finallyLocal")
                                          Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                                        do
                                          let _ ← (do
                                            let r ← (Clj.jfield this "finallyExpr")
                                            let a0 ← (pure (Value.kw "STATEMENT"))
                                            let a1 ← (pure objx)
                                            let a2 ← (pure gen)
                                            call r "emit" [a0, a1, a2])
                                          do
                                            let _ ← (do
                                              let a0 ← (do
                                                let r ← (pure (Value.str "java.lang.Object"))
                                                let a0 ← (pure (Value.str "ILOAD"))
                                                let t := Clj.valueString r
                                                let op := Clj.valueString a0
                                                pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                                              let a1 ← (Clj.jfield this "finallyLocal")
                                              Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                                            do
                                              let _ ← (do
                                                Clj.ARun.asmInvoke "throwException" [])
                                              pure ()
                                  else
                                    pure ()
                                  do
                                    let _ ← (do
                                      let a0 ← (pure ret)
                                      Clj.ARun.asmInvoke "mark" [])
                                    do
                                      let condv515 ← (do
                                        let a0 ← (pure context)
                                        let a1 ← (pure (Value.kw "STATEMENT"))
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb516 ← Clj.asBool condv515
                                      if condb516 then
                                        do
                                          let _ ← (do
                                            let a0 ← (do
                                              let r ← (pure (Value.str "java.lang.Object"))
                                              let a0 ← (pure (Value.str "ILOAD"))
                                              let t := Clj.valueString r
                                              let op := Clj.valueString a0
                                              pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                                            let a1 ← (Clj.jfield this "retLocal")
                                            Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                                          pure ()
                                      else
                                        pure ()
                                      do
                                        let _ ← (do
                                          let a0 ← (pure end_)
                                          Clj.ARun.asmInvoke "mark" [])
                                        do
                                          let mut i_517 := (← (pure (Value.long 0)))
                                          do
                                            let mut done66 := false
                                            while !done66 do
                                              do
                                                let condv519 ← (do
                                                  let a0 ← (pure i_517)
                                                  let a1 ← (do
                                                    let r ← (Clj.jfield this "catchExprs")
                                                    Clj.javaCountV r)
                                                  Clj.lt a0 a1)
                                                let condb520 ← Clj.asBool condv519
                                                if condb520 then
                                                  do
                                                    let mut clause_518 := (← (do
                                                      let r ← (Clj.jfield this "catchExprs")
                                                      let a0 ← (pure i_517)
                                                      Clj.vectorNthV r a0))
                                                    do
                                                      let _ ← (do
                                                        let a0 ← (pure startTry)
                                                        let a1 ← (pure endTry)
                                                        let a2 ← (do
                                                          let o ← (pure clause_518)
                                                          Clj.jfield o "label")
                                                        let a3 ← (do
                                                          let r ← (do
                                                            let r ← (do
                                                              let o ← (pure clause_518)
                                                              Clj.jfield o "c")
                                                            pure (Value.str (Clj.valueString r)))
                                                          let a0 ← (pure (Value.long 46))
                                                          let a1 ← (pure (Value.long 47))
                                                          Clj.strReplaceV r a0 a1)
                                                        Clj.ARun.asmInvoke "visitTryCatchBlock" [a0, a1, a2, a3])
                                                      do
                                                        i_517 := (← (Clj.intAdd i_517 (Value.long 1)))
                                                        pure ()
                                                else
                                                  done66 := true
                                          do
                                            let condv525 ← (do
                                              let a0 ← (Clj.jfield this "finallyExpr")
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb526 ← Clj.asBool condv525
                                            if condb526 then
                                              do
                                                let _ ← (do
                                                  let a0 ← (pure startTry)
                                                  let a1 ← (pure endTry)
                                                  let a2 ← (pure finallyLabel)
                                                  let a3 ← (pure Value.nil)
                                                  Clj.ARun.asmInvoke "visitTryCatchBlock" [a0, a1, a2, a3])
                                                do
                                                  let mut i_527 := (← (pure (Value.long 0)))
                                                  do
                                                    let mut done68 := false
                                                    while !done68 do
                                                      do
                                                        let condv529 ← (do
                                                          let a0 ← (pure i_527)
                                                          let a1 ← (do
                                                            let r ← (Clj.jfield this "catchExprs")
                                                            Clj.javaCountV r)
                                                          Clj.lt a0 a1)
                                                        let condb530 ← Clj.asBool condv529
                                                        if condb530 then
                                                          do
                                                            let mut clause_528 := (← (do
                                                              let r ← (Clj.jfield this "catchExprs")
                                                              let a0 ← (pure i_527)
                                                              Clj.vectorNthV r a0))
                                                            do
                                                              let _ ← (do
                                                                let a0 ← (do
                                                                  let o ← (pure clause_528)
                                                                  Clj.jfield o "label")
                                                                let a1 ← (do
                                                                  let o ← (pure clause_528)
                                                                  Clj.jfield o "endLabel")
                                                                let a2 ← (pure finallyLabel)
                                                                let a3 ← (pure Value.nil)
                                                                Clj.ARun.asmInvoke "visitTryCatchBlock" [a0, a1, a2, a3])
                                                              do
                                                                i_527 := (← (Clj.intAdd i_527 (Value.long 1)))
                                                                pure ()
                                                        else
                                                          done68 := true
                                                  pure ()
                                            else
                                              pure ()
                                            do
                                              let mut i_531 := (← (pure (Value.long 0)))
                                              do
                                                let mut done69 := false
                                                while !done69 do
                                                  do
                                                    let condv533 ← (do
                                                      let a0 ← (pure i_531)
                                                      let a1 ← (do
                                                        let r ← (Clj.jfield this "catchExprs")
                                                        Clj.javaCountV r)
                                                      Clj.lt a0 a1)
                                                    let condb534 ← Clj.asBool condv533
                                                    if condb534 then
                                                      do
                                                        let mut clause_532 := (← (do
                                                          let r ← (Clj.jfield this "catchExprs")
                                                          let a0 ← (pure i_531)
                                                          Clj.vectorNthV r a0))
                                                        do
                                                          let _ ← (do
                                                            let a0 ← (do
                                                              let o ← (do
                                                                let o ← (pure clause_532)
                                                                Clj.jfield o "lb")
                                                              Clj.jfield o "name")
                                                            let a1 ← (pure (Value.str "Ljava/lang/Object;"))
                                                            let a2 ← (pure Value.nil)
                                                            let a3 ← (do
                                                              let o ← (pure clause_532)
                                                              Clj.jfield o "label")
                                                            let a4 ← (do
                                                              let o ← (pure clause_532)
                                                              Clj.jfield o "endLabel")
                                                            let a5 ← (do
                                                              let o ← (do
                                                                let o ← (pure clause_532)
                                                                Clj.jfield o "lb")
                                                              Clj.jfield o "idx")
                                                            Clj.ARun.asmInvoke "visitLocalVariable" [a0, a1, a2, a3, a4, a5])
                                                          do
                                                            i_531 := (← (Clj.intAdd i_531 (Value.long 1)))
                                                            pure ()
                                                    else
                                                      done69 := true
                                              pure Value.nil
  partial def ThrowExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.ThrowExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let condv535 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "EVAL"))
          pure (Value.bool (Clj.identicalV a0 a1)))
        let condb536 ← Clj.asBool condv535
        if condb536 then
          do
            let a0 ← (pure context)
            let a1 ← (do
              let a0 ← (do
                let a0 ← (pure (Value.sym "fn*"))
                let a1 ← (pure (Value.vec []))
                let a2 ← (pure form)
                Clj.listV [a0, a1, a2])
              Clj.listV [a0])
            Compiler_analyze_2 call [a0, a1]
        else
          do
            let condv537 ← (do
              let a0 ← (do
                let a0 ← (pure form)
                Clj.javaCountV a0)
              let a1 ← (pure (Value.long 1))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb538 ← Clj.asBool condv537
            if condb538 then
              Clj.externalV "Java throw at line None"
            else
              do
                let condv539 ← (do
                  let a0 ← (do
                    let a0 ← (pure form)
                    Clj.javaCountV a0)
                  let a1 ← (pure (Value.long 2))
                  Clj.gt a0 a1)
                let condb540 ← Clj.asBool condv539
                if condb540 then
                  Clj.externalV "Java throw at line None"
                else
                  do
                    let a0 ← (do
                      let a0 ← (pure (Value.kw "EXPRESSION"))
                      let a1 ← (do
                        let a0 ← (pure form)
                        Clj.secondV a0)
                      Compiler_analyze_2 call [a0, a1])
                    ThrowExpr_new call [a0]
  partial def MetaExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.MetaExpr/eval" args.length)
    else
      do
        let r ← (do
          let r ← (Clj.jfield this "expr")
          call r "eval" [])
        pure r
  partial def IfExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.IfExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let frm := args.getD 1 Value.nil
      do
        let form ← (pure frm)
        do
          let condv543 ← (do
            let a0 ← (do
              let r ← (pure form)
              Clj.javaCountV r)
            let a1 ← (pure (Value.long 4))
            Clj.gt a0 a1)
          let condb544 ← Clj.asBool condv543
          if condb544 then
            Clj.externalV "Java throw at line None"
          else
            do
              let condv545 ← (do
                let a0 ← (do
                  let r ← (pure form)
                  Clj.javaCountV r)
                let a1 ← (pure (Value.long 3))
                Clj.lt a0 a1)
              let condb546 ← Clj.asBool condv545
              if condb546 then
                Clj.externalV "Java throw at line None"
              else
                do
                  let branch ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                  do
                    let testexpr ← (do
                      let a0 ← ((do
                        let condx541 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp542 ← Clj.asBool condx541
                        if condp542 then
                          pure context
                        else
                          pure (Value.kw "EXPRESSION")))
                      let a1 ← (do
                        let a0 ← (pure form)
                        Clj.secondV a0)
                      Compiler_analyze_2 call [a0, a1])
                    do
                      let mut thenexpr := Value.nil
                      do
                        let mut elseexpr := Value.nil
                        do
                          let _ ← (do
                            let a0 ← (do
                              let a0 ← (pure (Value.kw "CLEAR_PATH"))
                              let a1 ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                              pure (Value.mapv [(a0, a1)]))
                            Clj.ARun.pushBindingsV a0)
                          do
                            thenexpr := (← (do
                              let a0 ← (pure context)
                              let a1 ← (do
                                let a0 ← (pure form)
                                Clj.thirdV a0)
                              Compiler_analyze_2 call [a0, a1]))
                            do
                              let _ ← (do
                                let a0 ← (do
                                  let a0 ← (pure (Value.kw "CLEAR_PATH"))
                                  let a1 ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                                  pure (Value.mapv [(a0, a1)]))
                                Clj.ARun.pushBindingsV a0)
                              do
                                elseexpr := (← (do
                                  let a0 ← (pure context)
                                  let a1 ← (do
                                    let a0 ← (pure form)
                                    Clj.fourthV a0)
                                  Compiler_analyze_2 call [a0, a1]))
                                do
                                  let a0 ← (pure (Value.long 0))
                                  let a1 ← (pure (Value.long 0))
                                  let a2 ← (pure testexpr)
                                  let a3 ← (pure thenexpr)
                                  let a4 ← (pure elseexpr)
                                  IfExpr_new call [a0, a1, a2, a3, a4]
  partial def IfExpr_doEmit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 4 then
      ARun.err (.arity "clojure.lang.Compiler.IfExpr/doEmit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      let emitUnboxed := args.getD 3 Value.nil
      do
        let nullLabel ← (do
          Clj.ARun.asmInvoke "newLabel" [])
        do
          let falseLabel ← (do
            Clj.ARun.asmInvoke "newLabel" [])
          do
            let endLabel ← (do
              Clj.ARun.asmInvoke "newLabel" [])
            do
              let _ ← (do
                let a0 ← (Clj.jfield this "line")
                let a1 ← (do
                  Clj.ARun.asmInvoke "mark" [])
                Clj.ARun.asmInvoke "visitLineNumber" [a0])
              do
                let condv557 ← ((do
                  let andx547 ← (do
                  let x ← (Clj.jfield this "testExpr")
                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticMethodExpr"
                  pure (Value.bool b))
                  let andp548 ← Clj.asBool andx547
                  if andp548 then
                    (do
                      let andy549 ← (do
                  let r ← (Clj.jfield this "testExpr")
                  call r "canEmitIntrinsicPredicate" [])
                      let andq550 ← Clj.asBool andy549
                      pure (Value.bool andq550))
                  else pure (Value.bool false)))
                let condb558 ← Clj.asBool condv557
                if condb558 then
                  do
                    let _ ← (do
                      let r ← (Clj.jfield this "testExpr")
                      let a0 ← (pure (Value.kw "EXPRESSION"))
                      let a1 ← (pure objx)
                      let a2 ← (pure gen)
                      let a3 ← (pure falseLabel)
                      call r "emitIntrinsicPredicate" [a0, a1, a2, a3])
                    pure ()
                else
                  do
                    let condv559 ← (do
                      let a0 ← (pure Value.nil)
                      let a1 ← (pure (Value.str "boolean"))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb560 ← Clj.asBool condv559
                    if condb560 then
                      do
                        let _ ← (do
                          let r ← (Clj.jfield this "testExpr")
                          let a0 ← (pure (Value.kw "EXPRESSION"))
                          let a1 ← (pure objx)
                          let a2 ← (pure gen)
                          call r "emitUnboxed" [a0, a1, a2])
                        do
                          let _ ← (do
                            let a0 ← (Clj.externalV "unmodeled static field: clojure.asm.commons.GeneratorAdapter/EQ")
                            let a1 ← (pure falseLabel)
                            Clj.ARun.asmInvoke "ifZCmp" [a0, a1])
                          pure ()
                    else
                      do
                        let _ ← (do
                          let r ← (Clj.jfield this "testExpr")
                          let a0 ← (pure (Value.kw "EXPRESSION"))
                          let a1 ← (pure objx)
                          let a2 ← (pure gen)
                          call r "emit" [a0, a1, a2])
                        do
                          let _ ← (do
                            Clj.ARun.asmInvoke "dup" [])
                          do
                            let _ ← (do
                              let a0 ← (pure nullLabel)
                              Clj.ARun.asmInvoke "ifNull" [])
                            do
                              let _ ← (do
                                let a0 ← (pure (Value.str "java.lang.Boolean"))
                                let a1 ← (pure (Value.str "FALSE"))
                                let a2 ← (pure (Value.str "java.lang.Boolean"))
                                Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
                              do
                                let _ ← (do
                                  let a0 ← (pure (Value.str "IF_ACMPEQ"))
                                  let a1 ← (pure falseLabel)
                                  Clj.ARun.asmInvoke "visitJumpInsn" [a0])
                                pure ()
                    pure ()
                do
                  let condv563 ← (pure emitUnboxed)
                  let condb564 ← Clj.asBool condv563
                  if condb564 then
                    do
                      let _ ← (do
                        let r ← (Clj.jfield this "thenExpr")
                        let a0 ← (pure context)
                        let a1 ← (pure objx)
                        let a2 ← (pure gen)
                        call r "emitUnboxed" [a0, a1, a2])
                      pure ()
                  else
                    do
                      let _ ← (do
                        let r ← (Clj.jfield this "thenExpr")
                        let a0 ← (pure context)
                        let a1 ← (pure objx)
                        let a2 ← (pure gen)
                        call r "emit" [a0, a1, a2])
                      pure ()
                  do
                    let _ ← (do
                      let a0 ← (pure endLabel)
                      Clj.ARun.asmInvoke "goTo" [])
                    do
                      let _ ← (do
                        let a0 ← (pure nullLabel)
                        Clj.ARun.asmInvoke "mark" [])
                      do
                        let _ ← (do
                          Clj.ARun.asmInvoke "pop" [])
                        do
                          let _ ← (do
                            let a0 ← (pure falseLabel)
                            Clj.ARun.asmInvoke "mark" [])
                          do
                            let condv565 ← (pure emitUnboxed)
                            let condb566 ← Clj.asBool condv565
                            if condb566 then
                              do
                                let _ ← (do
                                  let r ← (Clj.jfield this "elseExpr")
                                  let a0 ← (pure context)
                                  let a1 ← (pure objx)
                                  let a2 ← (pure gen)
                                  call r "emitUnboxed" [a0, a1, a2])
                                pure ()
                            else
                              do
                                let _ ← (do
                                  let r ← (Clj.jfield this "elseExpr")
                                  let a0 ← (pure context)
                                  let a1 ← (pure objx)
                                  let a2 ← (pure gen)
                                  call r "emit" [a0, a1, a2])
                                pure ()
                            do
                              let _ ← (do
                                let a0 ← (pure endLabel)
                                Clj.ARun.asmInvoke "mark" [])
                              pure Value.nil
  partial def IfExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.IfExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let r ← (pure this)
          let a0 ← (pure context)
          let a1 ← (pure objx)
          let a2 ← (pure gen)
          let a3 ← (pure (Value.bool false))
          call r "doEmit" [a0, a1, a2, a3])
        pure Value.nil
  partial def IfExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.IfExpr/eval" args.length)
    else
      do
        let t ← (do
          let r ← (Clj.jfield this "testExpr")
          call r "eval" [])
        do
          let condv571 ← ((do
            let andx567 ← (do
            let a0 ← (pure t)
            let a1 ← (pure Value.nil)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
            let andp568 ← Clj.asBool andx567
            if andp568 then
              (do
                let andy569 ← (do
            let a0 ← (pure t)
            let a1 ← (pure (Value.bool false))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
                let andq570 ← Clj.asBool andy569
                pure (Value.bool andq570))
            else pure (Value.bool false)))
          let condb572 ← Clj.asBool condv571
          if condb572 then
            do
              let r ← (Clj.jfield this "thenExpr")
              call r "eval" []
          else
            do
              let r ← (Clj.jfield this "elseExpr")
              call r "eval" []
  partial def EmptyExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.EmptyExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let condv575 ← (do
          let x ← (Clj.jfield this "coll")
          let b ← Clj.isInstance x "clojure.lang.IPersistentList"
          pure (Value.bool b))
        let condb576 ← Clj.asBool condv575
        if condb576 then
          do
            let _ ← (do
              let a0 ← (pure (Value.str "clojure.lang.PersistentList"))
              let a1 ← (pure (Value.str "EMPTY"))
              let a2 ← (pure (Value.str "clojure.lang.PersistentList$EmptyList"))
              Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
            do
              let condv573 ← (do
                let a0 ← (pure context)
                let a1 ← (pure (Value.kw "STATEMENT"))
                pure (Value.bool (Clj.identicalV a0 a1)))
              let condb574 ← Clj.asBool condv573
              if condb574 then
                do
                  let _ ← (do
                    Clj.ARun.asmInvoke "pop" [])
                  pure ()
              else
                pure ()
              pure Value.nil
        else
          do
            let condv577 ← (do
              let x ← (Clj.jfield this "coll")
              let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
              pure (Value.bool b))
            let condb578 ← Clj.asBool condv577
            if condb578 then
              do
                let _ ← (do
                  let a0 ← (pure (Value.str "clojure.lang.PersistentVector"))
                  let a1 ← (pure (Value.str "EMPTY"))
                  let a2 ← (pure (Value.str "clojure.lang.PersistentVector"))
                  Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
                do
                  let condv573 ← (do
                    let a0 ← (pure context)
                    let a1 ← (pure (Value.kw "STATEMENT"))
                    pure (Value.bool (Clj.identicalV a0 a1)))
                  let condb574 ← Clj.asBool condv573
                  if condb574 then
                    do
                      let _ ← (do
                        Clj.ARun.asmInvoke "pop" [])
                      pure ()
                  else
                    pure ()
                  pure Value.nil
            else
              do
                let condv579 ← (do
                  let x ← (Clj.jfield this "coll")
                  let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                  pure (Value.bool b))
                let condb580 ← Clj.asBool condv579
                if condb580 then
                  do
                    let _ ← (do
                      let a0 ← (pure (Value.str "clojure.lang.PersistentArrayMap"))
                      let a1 ← (pure (Value.str "EMPTY"))
                      let a2 ← (pure (Value.str "clojure.lang.PersistentArrayMap"))
                      Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
                    do
                      let condv573 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "STATEMENT"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                      let condb574 ← Clj.asBool condv573
                      if condb574 then
                        do
                          let _ ← (do
                            Clj.ARun.asmInvoke "pop" [])
                          pure ()
                      else
                        pure ()
                      pure Value.nil
                else
                  do
                    let condv581 ← (do
                      let x ← (Clj.jfield this "coll")
                      let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                      pure (Value.bool b))
                    let condb582 ← Clj.asBool condv581
                    if condb582 then
                      do
                        let _ ← (do
                          let a0 ← (pure (Value.str "clojure.lang.PersistentHashSet"))
                          let a1 ← (pure (Value.str "EMPTY"))
                          let a2 ← (pure (Value.str "clojure.lang.PersistentHashSet"))
                          Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
                        do
                          let condv573 ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "STATEMENT"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                          let condb574 ← Clj.asBool condv573
                          if condb574 then
                            do
                              let _ ← (do
                                Clj.ARun.asmInvoke "pop" [])
                              pure ()
                          else
                            pure ()
                          pure Value.nil
                    else
                      Clj.externalV "Java throw at line None"
  partial def EmptyExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.EmptyExpr/eval" args.length)
    else
      Clj.jfield this "coll"
  partial def ListExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.ListExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let a0 ← (Clj.jfield this "args")
          let a1 ← (pure objx)
          let a2 ← (pure gen)
          MethodExpr_emitArgsAsArray call [a0, a1, a2])
        do
          let _ ← (do
            let a0 ← (pure (Value.str "clojure.lang.RT"))
            let a1 ← (pure (Value.str "arrayToList"))
            Clj.ARun.asmInvoke "invokeStatic" [a0, a1])
          do
            let condv583 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "STATEMENT"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb584 ← Clj.asBool condv583
            if condb584 then
              do
                let _ ← (do
                  Clj.ARun.asmInvoke "pop" [])
                pure ()
            else
              pure ()
            pure Value.nil
  partial def ListExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.ListExpr/eval" args.length)
    else
      do
        let mut ret := (← (pure (Value.vec [])))
        do
          let mut i := (← (pure (Value.long 0)))
          do
            let mut done1 := false
            while !done1 do
              do
                let condv585 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb586 ← Clj.asBool condv585
                if condb586 then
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
  partial def MapExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.MapExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let mut allKeysConstant := (← (pure (Value.bool true)))
        do
          let mut allConstantKeysUnique := (← (pure (Value.bool true)))
          do
            let mut constantKeys := (← (pure (Value.setv [])))
            do
              let mut i := (← (pure (Value.long 0)))
              do
                let mut done1 := false
                while !done1 do
                  do
                    let condv591 ← (do
                      let a0 ← (pure i)
                      let a1 ← (do
                        let r ← (Clj.jfield this "keyvals")
                        Clj.javaCountV r)
                      Clj.lt a0 a1)
                    let condb592 ← Clj.asBool condv591
                    if condb592 then
                      do
                        let k ← (do
                          let r ← (Clj.jfield this "keyvals")
                          let a0 ← (pure i)
                          Clj.vectorNthV r a0)
                        do
                          let condv587 ← (do
                            let x ← (pure k)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                            pure (Value.bool b))
                          let condb588 ← Clj.asBool condv587
                          if condb588 then
                            do
                              let kval ← (do
                                let r ← (pure k)
                                call r "eval" [])
                              do
                                let condv589 ← (do
                                  let r ← (pure constantKeys)
                                  let a0 ← (pure kval)
                                  Clj.containsV r a0)
                                let condb590 ← Clj.asBool condv589
                                if condb590 then
                                  do
                                    allConstantKeysUnique := (← (pure (Value.bool false)))
                                    pure ()
                                else
                                  do
                                    constantKeys := (← (do
                                      let r ← (pure constantKeys)
                                      let a0 ← (pure kval)
                                      Clj.conjV r a0))
                                    pure ()
                                pure ()
                          else
                            do
                              allKeysConstant := (← (pure (Value.bool false)))
                              pure ()
                          do
                            do
                              let v ← (pure (Value.long 2))
                              i := (← (Clj.intAdd i v))
                            pure ()
                    else
                      done1 := true
              do
                let _ ← (do
                  let a0 ← (Clj.jfield this "keyvals")
                  let a1 ← (pure objx)
                  let a2 ← (pure gen)
                  MethodExpr_emitArgsAsArray call [a0, a1, a2])
                do
                  let condv603 ← ((do
                    let andx597 ← ((do
                    let andx593 ← (pure allKeysConstant)
                    let andp594 ← Clj.asBool andx593
                    if andp594 then
                      (do
                        let andy595 ← (pure allConstantKeysUnique)
                        let andq596 ← Clj.asBool andy595
                        pure (Value.bool andq596))
                    else pure (Value.bool false)))
                    let andp598 ← Clj.asBool andx597
                    if andp598 then
                      pure (Value.bool true)
                    else
                      (do
                        let andy599 ← (do
                    let a0 ← (do
                      let r ← (Clj.jfield this "keyvals")
                      Clj.javaCountV r)
                    let a1 ← (pure (Value.long 2))
                    Clj.lte a0 a1)
                        let andq600 ← Clj.asBool andy599
                        pure (Value.bool andq600))))
                  let condb604 ← Clj.asBool condv603
                  if condb604 then
                    do
                      let _ ← (do
                        let a0 ← (pure (Value.str "clojure.lang.RT"))
                        let a1 ← (pure (Value.str "mapUniqueKeys"))
                        Clj.ARun.asmInvoke "invokeStatic" [a0, a1])
                      pure ()
                  else
                    do
                      let _ ← (do
                        let a0 ← (pure (Value.str "clojure.lang.RT"))
                        let a1 ← (pure (Value.str "map"))
                        Clj.ARun.asmInvoke "invokeStatic" [a0, a1])
                      pure ()
                  do
                    let condv605 ← (do
                      let a0 ← (pure context)
                      let a1 ← (pure (Value.kw "STATEMENT"))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb606 ← Clj.asBool condv605
                    if condb606 then
                      do
                        let _ ← (do
                          Clj.ARun.asmInvoke "pop" [])
                        pure ()
                    else
                      pure ()
                    pure Value.nil
  partial def MapExpr_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.MapExpr/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let mut keyvals := (← (pure (Value.vec [])))
        do
          let mut keysConstant := (← (pure (Value.bool true)))
          do
            let mut valsConstant := (← (pure (Value.bool true)))
            do
              let mut allConstantKeysUnique := (← (pure (Value.bool true)))
              do
                let mut constantKeys := (← (pure (Value.setv [])))
                do
                  let mut s := (← (do
                    let a0 ← (pure form)
                    Clj.seqV a0))
                  do
                    let mut done1 := false
                    while !done1 do
                      do
                        let condv619 ← (do
                          let a0 ← (pure s)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb620 ← Clj.asBool condv619
                        if condb620 then
                          do
                            let e ← (do
                              let r ← (pure s)
                              Clj.firstV r)
                            do
                              let k ← (do
                                let a0 ← ((do
                                  let condx607 ← (do
                                  let a0 ← (pure context)
                                  let a1 ← (pure (Value.kw "EVAL"))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                  let condp608 ← Clj.asBool condx607
                                  if condp608 then
                                    pure context
                                  else
                                    pure (Value.kw "EXPRESSION")))
                                let a1 ← (do
                                  let r ← (pure e)
                                  Clj.vectorNthV r (Value.long 0))
                                Compiler_analyze_2 call [a0, a1])
                              do
                                let v ← (do
                                  let a0 ← ((do
                                    let condx609 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let condp610 ← Clj.asBool condx609
                                    if condp610 then
                                      pure context
                                    else
                                      pure (Value.kw "EXPRESSION")))
                                  let a1 ← (do
                                    let r ← (pure e)
                                    Clj.vectorNthV r (Value.long 1))
                                  Compiler_analyze_2 call [a0, a1])
                                do
                                  keyvals := (← (do
                                    let r ← (pure keyvals)
                                    let a0 ← (pure k)
                                    Clj.conjV r a0))
                                  do
                                    keyvals := (← (do
                                      let r ← (pure keyvals)
                                      let a0 ← (pure v)
                                      Clj.conjV r a0))
                                    do
                                      let condv613 ← (do
                                        let x ← (pure k)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                        pure (Value.bool b))
                                      let condb614 ← Clj.asBool condv613
                                      if condb614 then
                                        do
                                          let kval ← (do
                                            let r ← (pure k)
                                            call r "eval" [])
                                          do
                                            let condv615 ← (do
                                              let r ← (pure constantKeys)
                                              let a0 ← (pure kval)
                                              Clj.containsV r a0)
                                            let condb616 ← Clj.asBool condv615
                                            if condb616 then
                                              do
                                                allConstantKeysUnique := (← (pure (Value.bool false)))
                                                pure ()
                                            else
                                              do
                                                constantKeys := (← (do
                                                  let r ← (pure constantKeys)
                                                  let a0 ← (pure kval)
                                                  Clj.conjV r a0))
                                                pure ()
                                            pure ()
                                      else
                                        do
                                          keysConstant := (← (pure (Value.bool false)))
                                          pure ()
                                      do
                                        let condv617 ← (do
                                          let x ← (do
                                            let x ← (pure v)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                        let condb618 ← Clj.asBool condv617
                                        if condb618 then
                                          do
                                            valsConstant := (← (pure (Value.bool false)))
                                            pure ()
                                        else
                                          pure ()
                                        do
                                          s := (← (do
                                            let r ← (pure s)
                                            Clj.nextV r))
                                          pure ()
                        else
                          done1 := true
                  do
                    let ret ← (do
                      let a0 ← (pure keyvals)
                      MapExpr_new call [a0])
                    do
                      let condv625 ← ((do
                        let andx621 ← (do
                        let x ← (pure form)
                        let b ← Clj.isInstance x "clojure.lang.IObj"
                        pure (Value.bool b))
                        let andp622 ← Clj.asBool andx621
                        if andp622 then
                          (do
                            let andy623 ← (do
                        let a0 ← (do
                          let r ← (pure form)
                          pure Value.nil)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let andq624 ← Clj.asBool andy623
                            pure (Value.bool andq624))
                        else pure (Value.bool false)))
                      let condb626 ← Clj.asBool condv625
                      if condb626 then
                        do
                          let a0 ← (pure ret)
                          let a1 ← (do
                            let a0 ← ((do
                              let condx627 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                              let condp628 ← Clj.asBool condx627
                              if condp628 then
                                pure context
                              else
                                pure (Value.kw "EXPRESSION")))
                            let a1 ← (do
                              let r ← (pure form)
                              pure Value.nil)
                            MapExpr_parse call [a0, a1])
                          MetaExpr_new call [a0, a1]
                      else
                        do
                          let condv629 ← (pure keysConstant)
                          let condb630 ← Clj.asBool condv629
                          if condb630 then
                            do
                              let condv635 ← (do
                                let x ← (pure allConstantKeysUnique)
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb636 ← Clj.asBool condv635
                              if condb636 then
                                Clj.externalV "Java throw at line None"
                              else
                                do
                                  let condv631 ← (pure valsConstant)
                                  let condb632 ← Clj.asBool condv631
                                  if condb632 then
                                    do
                                      let mut m := (← (pure (Value.mapv [])))
                                      do
                                        let mut i := (← (pure (Value.long 0)))
                                        do
                                          let mut done2 := false
                                          while !done2 do
                                            do
                                              let condv633 ← (do
                                                let a0 ← (pure i)
                                                let a1 ← (do
                                                  let r ← (pure keyvals)
                                                  Clj.javaCountV r)
                                                Clj.lt a0 a1)
                                              let condb634 ← Clj.asBool condv633
                                              if condb634 then
                                                do
                                                  m := (← (do
                                                    let r ← (pure m)
                                                    let a0 ← (do
                                                      let r ← (do
                                                        let r ← (pure keyvals)
                                                        let a0 ← (pure i)
                                                        Clj.vectorNthV r a0)
                                                      call r "val" [])
                                                    let a1 ← (do
                                                      let r ← (do
                                                        let r ← (pure keyvals)
                                                        let a0 ← (do
                                                          let a0 ← (pure i)
                                                          let a1 ← (pure (Value.long 1))
                                                          Clj.intAdd a0 a1)
                                                        Clj.vectorNthV r a0)
                                                      call r "val" [])
                                                    Clj.assocV r a0 a1))
                                                  do
                                                    do
                                                      let v ← (pure (Value.long 2))
                                                      i := (← (Clj.intAdd i v))
                                                    pure ()
                                              else
                                                done2 := true
                                        do
                                          let a0 ← (pure m)
                                          ConstantExpr_new call [a0]
                                  else
                                    pure ret
                          else
                            pure ret
  partial def MapExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.MapExpr/eval" args.length)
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
                let condv637 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "keyvals")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb638 ← Clj.asBool condv637
                if condb638 then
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
  partial def SetExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.SetExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let a0 ← (Clj.jfield this "keys")
          let a1 ← (pure objx)
          let a2 ← (pure gen)
          MethodExpr_emitArgsAsArray call [a0, a1, a2])
        do
          let _ ← (do
            let a0 ← (pure (Value.str "clojure.lang.RT"))
            let a1 ← (pure (Value.str "set"))
            Clj.ARun.asmInvoke "invokeStatic" [a0, a1])
          do
            let condv639 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "STATEMENT"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb640 ← Clj.asBool condv639
            if condb640 then
              do
                let _ ← (do
                  Clj.ARun.asmInvoke "pop" [])
                pure ()
            else
              pure ()
            pure Value.nil
  partial def SetExpr_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.SetExpr/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let mut keys := (← (pure (Value.vec [])))
        do
          let mut constant := (← (pure (Value.bool true)))
          do
            let mut s := (← (do
              let a0 ← (pure form)
              Clj.seqV a0))
            do
              let mut done1 := false
              while !done1 do
                do
                  let condv645 ← (do
                    let a0 ← (pure s)
                    let a1 ← (pure Value.nil)
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let condb646 ← Clj.asBool condv645
                  if condb646 then
                    do
                      let e ← (do
                        let r ← (pure s)
                        Clj.firstV r)
                      do
                        let expr ← (do
                          let a0 ← ((do
                            let condx641 ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "EVAL"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                            let condp642 ← Clj.asBool condx641
                            if condp642 then
                              pure context
                            else
                              pure (Value.kw "EXPRESSION")))
                          let a1 ← (pure e)
                          Compiler_analyze_2 call [a0, a1])
                        do
                          keys := (← (do
                            let r ← (pure keys)
                            let a0 ← (pure expr)
                            Clj.conjV r a0))
                          do
                            let condv643 ← (do
                              let x ← (do
                                let x ← (pure expr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                pure (Value.bool b))
                              let b ← Clj.asBool x
                              pure (Value.bool (!b)))
                            let condb644 ← Clj.asBool condv643
                            if condb644 then
                              do
                                constant := (← (pure (Value.bool false)))
                                pure ()
                            else
                              pure ()
                            do
                              s := (← (do
                                let r ← (pure s)
                                Clj.nextV r))
                              pure ()
                  else
                    done1 := true
            do
              let ret ← (do
                let a0 ← (pure keys)
                SetExpr_new call [a0])
              do
                let condv651 ← ((do
                  let andx647 ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let andp648 ← Clj.asBool andx647
                  if andp648 then
                    (do
                      let andy649 ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let andq650 ← Clj.asBool andy649
                      pure (Value.bool andq650))
                  else pure (Value.bool false)))
                let condb652 ← Clj.asBool condv651
                if condb652 then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let condx653 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp654 ← Clj.asBool condx653
                        if condp654 then
                          pure context
                        else
                          pure (Value.kw "EXPRESSION")))
                      let a1 ← (do
                        let r ← (pure form)
                        pure Value.nil)
                      MapExpr_parse call [a0, a1])
                    MetaExpr_new call [a0, a1]
                else
                  do
                    let condv655 ← (pure constant)
                    let condb656 ← Clj.asBool condv655
                    if condb656 then
                      do
                        let mut set := (← (pure (Value.setv [])))
                        do
                          let mut i := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let condv657 ← (do
                                  let a0 ← (pure i)
                                  let a1 ← (do
                                    let r ← (pure keys)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let condb658 ← Clj.asBool condv657
                                if condb658 then
                                  do
                                    let ve ← (do
                                      let r ← (pure keys)
                                      let a0 ← (pure i)
                                      Clj.vectorNthV r a0)
                                    do
                                      set := (← (do
                                        let r ← (pure set)
                                        let a0 ← (do
                                          let r ← (pure ve)
                                          call r "val" [])
                                        Clj.conjV r a0))
                                      do
                                        i := (← (Clj.intAdd i (Value.long 1)))
                                        pure ()
                                else
                                  done2 := true
                          do
                            let a0 ← (pure set)
                            ConstantExpr_new call [a0]
                    else
                      pure ret
  partial def SetExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.SetExpr/eval" args.length)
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
                let condv659 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "keys")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb660 ← Clj.asBool condv659
                if condb660 then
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
  partial def VectorExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.VectorExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let condv663 ← (do
          let a0 ← (do
            let r ← (Clj.jfield this "args")
            Clj.javaCountV r)
          let a1 ← (pure (Value.long 32))
          Clj.lte a0 a1)
        let condb664 ← Clj.asBool condv663
        if condb664 then
          do
            let mut i := (← (pure (Value.long 0)))
            do
              let mut done1 := false
              while !done1 do
                do
                  let condv665 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (Clj.jfield this "args")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb666 ← Clj.asBool condv665
                  if condb666 then
                    do
                      let _ ← (do
                        let r ← (do
                          let r ← (Clj.jfield this "args")
                          let a0 ← (pure i)
                          Clj.vectorNthV r a0)
                        let a0 ← (pure (Value.kw "EXPRESSION"))
                        let a1 ← (pure objx)
                        let a2 ← (pure gen)
                        call r "emit" [a0, a1, a2])
                      do
                        i := (← (Clj.intAdd i (Value.long 1)))
                        pure ()
                  else
                    done1 := true
            do
              let _ ← (do
                let a0 ← (pure (Value.str "clojure.lang.Tuple"))
                let a1 ← (do
                  let a ← (pure (Value.jarray (List.replicate 33 (Value.str "create"))))
                  let i ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.jarrayGet a i)
                Clj.ARun.asmInvoke "invokeStatic" [a0, a1])
              pure ()
        else
          do
            let _ ← (do
              let a0 ← (Clj.jfield this "args")
              let a1 ← (pure objx)
              let a2 ← (pure gen)
              MethodExpr_emitArgsAsArray call [a0, a1, a2])
            do
              let _ ← (do
                let a0 ← (pure (Value.str "clojure.lang.RT"))
                let a1 ← (pure (Value.str "vector"))
                Clj.ARun.asmInvoke "invokeStatic" [a0, a1])
              pure ()
        do
          let condv667 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb668 ← Clj.asBool condv667
          if condb668 then
            do
              let _ ← (do
                Clj.ARun.asmInvoke "pop" [])
              pure ()
          else
            pure ()
          pure Value.nil
  partial def VectorExpr_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.VectorExpr/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let mut constant := (← (pure (Value.bool true)))
        do
          let mut args := (← (pure (Value.vec [])))
          do
            let mut i := (← (pure (Value.long 0)))
            do
              let mut done1 := false
              while !done1 do
                do
                  let condv673 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (pure form)
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb674 ← Clj.asBool condv673
                  if condb674 then
                    do
                      let v ← (do
                        let a0 ← ((do
                          let condx669 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let condp670 ← Clj.asBool condx669
                          if condp670 then
                            pure context
                          else
                            pure (Value.kw "EXPRESSION")))
                        let a1 ← (do
                          let r ← (pure form)
                          let a0 ← (pure i)
                          Clj.vectorNthV r a0)
                        Compiler_analyze_2 call [a0, a1])
                      do
                        args := (← (do
                          let r ← (pure args)
                          let a0 ← (pure v)
                          Clj.conjV r a0))
                        do
                          let condv671 ← (do
                            let x ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                              pure (Value.bool b))
                            let b ← Clj.asBool x
                            pure (Value.bool (!b)))
                          let condb672 ← Clj.asBool condv671
                          if condb672 then
                            do
                              constant := (← (pure (Value.bool false)))
                              pure ()
                          else
                            pure ()
                          do
                            i := (← (Clj.intAdd i (Value.long 1)))
                            pure ()
                  else
                    done1 := true
            do
              let ret ← (do
                let a0 ← (pure args)
                VectorExpr_new call [a0])
              do
                let condv679 ← ((do
                  let andx675 ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let andp676 ← Clj.asBool andx675
                  if andp676 then
                    (do
                      let andy677 ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let andq678 ← Clj.asBool andy677
                      pure (Value.bool andq678))
                  else pure (Value.bool false)))
                let condb680 ← Clj.asBool condv679
                if condb680 then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let condx681 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp682 ← Clj.asBool condx681
                        if condp682 then
                          pure context
                        else
                          pure (Value.kw "EXPRESSION")))
                      let a1 ← (do
                        let r ← (pure form)
                        pure Value.nil)
                      MapExpr_parse call [a0, a1])
                    MetaExpr_new call [a0, a1]
                else
                  do
                    let condv683 ← (pure constant)
                    let condb684 ← Clj.asBool condv683
                    if condb684 then
                      do
                        let mut rv := (← (pure (Value.vec [])))
                        do
                          let mut i_685 := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let condv686 ← (do
                                  let a0 ← (pure i_685)
                                  let a1 ← (do
                                    let r ← (pure args)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let condb687 ← Clj.asBool condv686
                                if condb687 then
                                  do
                                    let ve ← (do
                                      let r ← (pure args)
                                      let a0 ← (pure i_685)
                                      Clj.vectorNthV r a0)
                                    do
                                      rv := (← (do
                                        let r ← (pure rv)
                                        let a0 ← (do
                                          let r ← (pure ve)
                                          call r "val" [])
                                        Clj.conjV r a0))
                                      do
                                        i_685 := (← (Clj.intAdd i_685 (Value.long 1)))
                                        pure ()
                                else
                                  done2 := true
                          do
                            let a0 ← (pure rv)
                            ConstantExpr_new call [a0]
                    else
                      pure ret
  partial def VectorExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.VectorExpr/eval" args.length)
    else
      do
        let mut ret := (← (pure (Value.vec [])))
        do
          let mut i := (← (pure (Value.long 0)))
          do
            let mut done1 := false
            while !done1 do
              do
                let condv688 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb689 ← Clj.asBool condv688
                if condb689 then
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
  partial def InvokeExpr_emitArgsAndCall (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 4 then
      ARun.err (.arity "clojure.lang.Compiler.InvokeExpr/emitArgsAndCall" args.length)
    else
      let firstArgToEmit := args.getD 0 Value.nil
      let context := args.getD 1 Value.nil
      let objx := args.getD 2 Value.nil
      let gen := args.getD 3 Value.nil
      do
        let mut i := (← (pure firstArgToEmit))
        do
          let mut done1 := false
          while !done1 do
            do
              let condv690 ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let a0 ← (pure (Value.long 20))
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.minV a0 a1)
                Clj.lt a0 a1)
              let condb691 ← Clj.asBool condv690
              if condb691 then
                do
                  let e ← (do
                    let r ← (Clj.jfield this "args")
                    let a0 ← (pure i)
                    Clj.vectorNthV r a0)
                  do
                    let _ ← (do
                      let r ← (pure e)
                      let a0 ← (pure (Value.kw "EXPRESSION"))
                      let a1 ← (pure objx)
                      let a2 ← (pure gen)
                      call r "emit" [a0, a1, a2])
                    do
                      i := (← (Clj.intAdd i (Value.long 1)))
                      pure ()
              else
                done1 := true
        do
          let condv698 ← (do
            let a0 ← (do
              let r ← (Clj.jfield this "args")
              Clj.javaCountV r)
            let a1 ← (pure (Value.long 20))
            Clj.gt a0 a1)
          let condb699 ← Clj.asBool condv698
          if condb699 then
            do
              let mut restArgs := (← (pure (Value.vec [])))
              do
                let mut i_700 := (← (pure (Value.long 20)))
                do
                  let mut done2 := false
                  while !done2 do
                    do
                      let condv701 ← (do
                        let a0 ← (pure i_700)
                        let a1 ← (do
                          let r ← (Clj.jfield this "args")
                          Clj.javaCountV r)
                        Clj.lt a0 a1)
                      let condb702 ← Clj.asBool condv701
                      if condb702 then
                        do
                          restArgs := (← (do
                            let r ← (pure restArgs)
                            let a0 ← (do
                              let r ← (Clj.jfield this "args")
                              let a0 ← (pure i_700)
                              Clj.vectorNthV r a0)
                            Clj.conjV r a0))
                          do
                            i_700 := (← (Clj.intAdd i_700 (Value.long 1)))
                            pure ()
                      else
                        done2 := true
                do
                  let _ ← (do
                    let a0 ← (pure restArgs)
                    let a1 ← (pure objx)
                    let a2 ← (pure gen)
                    MethodExpr_emitArgsAsArray call [a0, a1, a2])
                  pure ()
          else
            pure ()
          do
            let _ ← (do
              let a0 ← (Clj.jfield this "line")
              let a1 ← (do
                Clj.ARun.asmInvoke "mark" [])
              Clj.ARun.asmInvoke "visitLineNumber" [a0])
            do
              let condv707 ← ((do
                let andx703 ← (Clj.jfield this "tailPosition")
                let andp704 ← Clj.asBool andx703
                if andp704 then
                  (do
                    let andy705 ← (do
                let x ← (do
                  let o ← (pure objx)
                  Clj.jfield o "canBeDirect")
                let b ← Clj.asBool x
                pure (Value.bool (!b)))
                    let andq706 ← Clj.asBool andy705
                    pure (Value.bool andq706))
                else pure (Value.bool false)))
              let condb708 ← Clj.asBool condv707
              if condb708 then
                do
                  let method ← (Clj.ARun.getMethod)
                  do
                    let _ ← (do
                      let r ← (pure method)
                      let a0 ← (pure gen)
                      call r "emitClearThis" [a0])
                    pure ()
              else
                pure ()
              do
                let _ ← (do
                  let a0 ← (pure (Value.str "clojure.lang.IFn"))
                  let a1 ← (do
                    let a0 ← (pure (Value.str "invoke"))
                    let a1 ← (pure (Value.str "java.lang.Object"))
                    let a2 ← (do
                      let a ← (pure (Value.jarray (List.replicate 22 (Value.str "java.lang.Object"))))
                      let i ← (do
                        let a0 ← (do
                          let a0 ← (pure (Value.long 20))
                          let a1 ← (pure (Value.long 1))
                          Clj.intAdd a0 a1)
                        let a1 ← (do
                          let r ← (Clj.jfield this "args")
                          Clj.javaCountV r)
                        Clj.minV a0 a1)
                      Clj.jarrayGet a i)
                    pure a0)
                  Clj.ARun.asmInvoke "invokeInterface" [a0, a1])
                pure Value.nil
  partial def InvokeExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.InvokeExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let condv711 ← (Clj.jfield this "isProtocol")
        let condb712 ← Clj.asBool condv711
        if condb712 then
          do
            let _ ← (do
              let a0 ← (Clj.jfield this "line")
              let a1 ← (do
                Clj.ARun.asmInvoke "mark" [])
              Clj.ARun.asmInvoke "visitLineNumber" [a0])
            do
              let _ ← (do
                let r ← (pure this)
                let a0 ← (pure context)
                let a1 ← (pure objx)
                let a2 ← (pure gen)
                call r "emitProto" [a0, a1, a2])
              pure ()
        else
          do
            let _ ← (do
              let r ← (Clj.jfield this "fexpr")
              let a0 ← (pure (Value.kw "EXPRESSION"))
              let a1 ← (pure objx)
              let a2 ← (pure gen)
              call r "emit" [a0, a1, a2])
            do
              let _ ← (do
                let a0 ← (Clj.jfield this "line")
                let a1 ← (do
                  Clj.ARun.asmInvoke "mark" [])
                Clj.ARun.asmInvoke "visitLineNumber" [a0])
              do
                let _ ← (do
                  let a0 ← (pure (Value.str "clojure.lang.IFn"))
                  Clj.ARun.asmInvoke "checkCast" [a0])
                do
                  let _ ← (do
                    let r ← (pure this)
                    let a0 ← (pure (Value.long 0))
                    let a1 ← (pure context)
                    let a2 ← (pure objx)
                    let a3 ← (pure gen)
                    call r "emitArgsAndCall" [a0, a1, a2, a3])
                  pure ()
        do
          let condv713 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb714 ← Clj.asBool condv713
          if condb714 then
            do
              let _ ← (do
                Clj.ARun.asmInvoke "pop" [])
              pure ()
          else
            pure ()
          pure Value.nil
  partial def InvokeExpr_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.InvokeExpr/parse" args.length)
    else
      let mut context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let tailPosition ← (pure (Value.bool false))
        do
          let condv789 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "EVAL"))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb790 ← Clj.asBool condv789
          if condb790 then
            do
              context := (← (pure (Value.kw "EXPRESSION")))
              pure ()
          else
            pure ()
          do
            let fexpr ← (do
              let a0 ← (pure context)
              let a1 ← (do
                let r ← (pure form)
                Clj.firstV r)
              Compiler_analyze_2 call [a0, a1])
            do
              let condv861 ← ((do
                let andx795 ← ((do
                let andx791 ← (do
                let x ← (pure fexpr)
                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                pure (Value.bool b))
                let andp792 ← Clj.asBool andx791
                if andp792 then
                  (do
                    let andy793 ← (do
                let r ← (do
                  let o ← (pure fexpr)
                  Clj.jfield o "var")
                let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/INSTANCE")
                Clj.equivV r a0)
                    let andq794 ← Clj.asBool andy793
                    pure (Value.bool andq794))
                else pure (Value.bool false)))
                let andp796 ← Clj.asBool andx795
                if andp796 then
                  (do
                    let andy797 ← (do
                let a0 ← (do
                  let a0 ← (pure form)
                  Clj.javaCountV a0)
                let a1 ← (pure (Value.long 3))
                pure (Value.bool (Clj.identicalV a0 a1)))
                    let andq798 ← Clj.asBool andy797
                    pure (Value.bool andq798))
                else pure (Value.bool false)))
              let condb862 ← Clj.asBool condv861
              if condb862 then
                do
                  let sexpr ← (do
                    let a0 ← (pure (Value.kw "EXPRESSION"))
                    let a1 ← (do
                      let a0 ← (pure form)
                      Clj.secondV a0)
                    Compiler_analyze_2 call [a0, a1])
                  do
                    let condv863 ← (do
                      let x ← (pure sexpr)
                      let b ← Clj.isInstance x "clojure.lang.Compiler.ConstantExpr"
                      pure (Value.bool b))
                    let condb864 ← Clj.asBool condv863
                    if condb864 then
                      do
                        let val ← (do
                          let r ← (pure sexpr)
                          call r "val" [])
                        do
                          let condv865 ← (do
                            let x ← (pure val)
                            let b ← Clj.isInstance x "java.lang.Class"
                            pure (Value.bool b))
                          let condb866 ← Clj.asBool condv865
                          if condb866 then
                            Clj.externalV "unmodeled new: clojure.lang.Compiler.InstanceOfExpr"
                          else
                            do
                              let condv847 ← ((do
                                let andx803 ← ((do
                                let andx799 ← (do
                                let a0 ← (pure (Value.bool false))
                                pure (Value.bool (Clj.truthy a0)))
                                let andp800 ← Clj.asBool andx799
                                if andp800 then
                                  (do
                                    let andy801 ← (do
                                let x ← (pure fexpr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                pure (Value.bool b))
                                    let andq802 ← Clj.asBool andy801
                                    pure (Value.bool andq802))
                                else pure (Value.bool false)))
                                let andp804 ← Clj.asBool andx803
                                if andp804 then
                                  (do
                                    let andy805 ← (do
                                let a0 ← (pure context)
                                let a1 ← (pure (Value.kw "EVAL"))
                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                    let andq806 ← Clj.asBool andy805
                                    pure (Value.bool andq806))
                                else pure (Value.bool false)))
                              let condb848 ← Clj.asBool condv847
                              if condb848 then
                                do
                                  let v ← (do
                                    let o ← (pure fexpr)
                                    Clj.jfield o "var")
                                  do
                                    let condv853 ← ((do
                                      let andx849 ← (do
                                      let x ← (do
                                        let r ← (pure v)
                                        call r "isDynamic" [])
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                      let andp850 ← Clj.asBool andx849
                                      if andp850 then
                                        (do
                                          let andy851 ← (do
                                      let x ← (do
                                        let a0 ← (do
                                          let a0 ← (do
                                            let r ← (pure v)
                                            pure Value.nil)
                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/redefKey")
                                          let a2 ← (pure (Value.bool false))
                                          Clj.externalV "unmodeled static: clojure.lang.RT/get")
                                        pure (Value.bool (Clj.truthy a0)))
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                          let andq852 ← Clj.asBool andy851
                                          pure (Value.bool andq852))
                                      else pure (Value.bool false)))
                                    let condb854 ← Clj.asBool condv853
                                    if condb854 then
                                      do
                                        let formtag ← (pure Value.nil)
                                        do
                                          let arglists ← (do
                                            let a0 ← (pure Value.nil)
                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                            Clj.getV a0 a1)
                                          do
                                            let arity ← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.javaCountV a0)
                                            do
                                              let sigtag ← (do
                                                let a0 ← (pure arity)
                                                let a1 ← (pure v)
                                                Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/sigTag")
                                              do
                                                let vtag ← (do
                                                  let a0 ← (pure Value.nil)
                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/TAG_KEY")
                                                  Clj.getV a0 a1)
                                                do
                                                  let ret ← (do
                                                    let a0 ← (pure v)
                                                    let a1 ← (do
                                                      let a0 ← (pure form)
                                                      Clj.nextV a0)
                                                    let a2 ← ((do
                                                      let condx857 ← (do
                                                      let a0 ← (pure formtag)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let condp858 ← Clj.asBool condx857
                                                      if condp858 then
                                                        pure formtag
                                                      else
                                                        (do
                                                          let condx855 ← (do
                                                          let a0 ← (pure sigtag)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condp856 ← Clj.asBool condx855
                                                          if condp856 then
                                                            pure sigtag
                                                          else
                                                            pure vtag)))
                                                    let a3 ← (pure tailPosition)
                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                                  do
                                                    let condv859 ← (do
                                                      let a0 ← (pure ret)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb860 ← Clj.asBool condv859
                                                    if condb860 then
                                                      pure ret
                                                    else
                                                      do
                                                        let condv837 ← ((do
                                                          let andx807 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                          pure (Value.bool b))
                                                          let andp808 ← Clj.asBool andx807
                                                          if andp808 then
                                                            (do
                                                              let andy809 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (pure (Value.kw "EVAL"))
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let andq810 ← Clj.asBool andy809
                                                              pure (Value.bool andq810))
                                                          else pure (Value.bool false)))
                                                        let condb838 ← Clj.asBool condv837
                                                        if condb838 then
                                                          do
                                                            let v ← (do
                                                              let o ← (pure fexpr)
                                                              Clj.jfield o "var")
                                                            do
                                                              let arglists ← (do
                                                                let a0 ← (pure Value.nil)
                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                                                Clj.getV a0 a1)
                                                              do
                                                                let arity ← (do
                                                                  let a0 ← (do
                                                                    let r ← (pure form)
                                                                    Clj.nextV r)
                                                                  Clj.javaCountV a0)
                                                                do
                                                                  let mut s_839 := (← (do
                                                                    let a0 ← (pure arglists)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done4 := false
                                                                    while !done4 do
                                                                      do
                                                                        let condv845 ← (do
                                                                          let a0 ← (pure s_839)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb846 ← Clj.asBool condv845
                                                                        if condb846 then
                                                                          do
                                                                            let mut args_840 := (← (do
                                                                              let r ← (pure s_839)
                                                                              Clj.firstV r))
                                                                            do
                                                                              let condv841 ← (do
                                                                                let a0 ← (do
                                                                                  let r ← (pure args_840)
                                                                                  Clj.javaCountV r)
                                                                                let a1 ← (pure arity)
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let condb842 ← Clj.asBool condv841
                                                                              if condb842 then
                                                                                do
                                                                                  let primc ← (pure Value.nil)
                                                                                  do
                                                                                    let condv843 ← (do
                                                                                      let a0 ← (pure primc)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb844 ← Clj.asBool condv843
                                                                                    if condb844 then
                                                                                      do
                                                                                        let meta_ ← (do
                                                                                          let a0 ← (do
                                                                                            let a0 ← (pure Value.nil)
                                                                                            let a1 ← (pure Value.nil)
                                                                                            Clj.conjV a0 a1)
                                                                                          let a1 ← (pure Value.nil)
                                                                                          Clj.conjV a0 a1)
                                                                                        do
                                                                                          let _ ← (Clj.externalV "Java return inside loop")
                                                                                    else
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java break")
                                                                              else
                                                                                do
                                                                                  s_839 := (← (do
                                                                                    let r ← (pure s_839)
                                                                                    Clj.nextV r))
                                                                                  pure ()
                                                                        else
                                                                          done4 := true
                                                                  do
                                                                    let condv835 ← ((do
                                                                      let andx815 ← ((do
                                                                      let andx811 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                      pure (Value.bool b))
                                                                      let andp812 ← Clj.asBool andx811
                                                                      if andp812 then
                                                                        (do
                                                                          let andy813 ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure form)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 2))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andq814 ← Clj.asBool andy813
                                                                          pure (Value.bool andq814))
                                                                      else pure (Value.bool false)))
                                                                      let andp816 ← Clj.asBool andx815
                                                                      if andp816 then
                                                                        (do
                                                                          let andy817 ← (pure (Value.bool false))
                                                                          let andq818 ← Clj.asBool andy817
                                                                          pure (Value.bool andq818))
                                                                      else pure (Value.bool false)))
                                                                    let condb836 ← Clj.asBool condv835
                                                                    if condb836 then
                                                                      do
                                                                        let target ← (do
                                                                          let a0 ← (pure context)
                                                                          let a1 ← (do
                                                                            let a0 ← (pure form)
                                                                            Clj.secondV a0)
                                                                          Compiler_analyze_2 call [a0, a1])
                                                                        Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                                                    else
                                                                      do
                                                                        let mut args_819 := (← (pure (Value.vec [])))
                                                                        do
                                                                          let mut s_820 := (← (do
                                                                            let a0 ← (do
                                                                              let r ← (pure form)
                                                                              Clj.nextV r)
                                                                            Clj.seqV a0))
                                                                          do
                                                                            let mut done3 := false
                                                                            while !done3 do
                                                                              do
                                                                                let condv821 ← (do
                                                                                  let a0 ← (pure s_820)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let condb822 ← Clj.asBool condv821
                                                                                if condb822 then
                                                                                  do
                                                                                    args_819 := (← (do
                                                                                      let r ← (pure args_819)
                                                                                      let a0 ← (do
                                                                                        let a0 ← (pure context)
                                                                                        let a1 ← (do
                                                                                          let r ← (pure s_820)
                                                                                          Clj.firstV r)
                                                                                        Compiler_analyze_2 call [a0, a1])
                                                                                      Clj.conjV r a0))
                                                                                    do
                                                                                      s_820 := (← (do
                                                                                        let r ← (pure s_820)
                                                                                        Clj.nextV r))
                                                                                      pure ()
                                                                                else
                                                                                  done3 := true
                                                                          do
                                                                            let condv831 ← (do
                                                                              let x ← (pure fexpr)
                                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                              pure (Value.bool b))
                                                                            let condb832 ← Clj.asBool condv831
                                                                            if condb832 then
                                                                              do
                                                                                let condv833 ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args_819)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let condb834 ← Clj.asBool condv833
                                                                                if condb834 then
                                                                                  pure fexpr
                                                                                else
                                                                                  Clj.externalV "Java throw at line None"
                                                                            else
                                                                              do
                                                                                let condv823 ← (do
                                                                                  let x ← (pure fexpr)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                                  pure (Value.bool b))
                                                                                let condb824 ← Clj.asBool condv823
                                                                                if condb824 then
                                                                                  do
                                                                                    let qmexpr ← (pure fexpr)
                                                                                    do
                                                                                      let condv829 ← ((do
                                                                                        let andx825 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure qmexpr)
                                                                                          Clj.jfield o "kind")
                                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andp826 ← Clj.asBool andx825
                                                                                        if andp826 then
                                                                                          (do
                                                                                            let andy827 ← (do
                                                                                        let a0 ← (do
                                                                                          let a0 ← (pure args_819)
                                                                                          Clj.javaCountV a0)
                                                                                        let a1 ← (pure (Value.long 0))
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let andq828 ← Clj.asBool andy827
                                                                                            pure (Value.bool andq828))
                                                                                        else pure (Value.bool false)))
                                                                                      let condb830 ← Clj.asBool condv829
                                                                                      if condb830 then
                                                                                        Clj.externalV "Java throw at line None"
                                                                                      else
                                                                                        do
                                                                                          let a0 ← (pure qmexpr)
                                                                                          let a1 ← (do
                                                                                            let r ← (pure Value.nil)
                                                                                            pure Value.nil)
                                                                                          let a2 ← (pure (Value.long 0))
                                                                                          let a3 ← (pure (Value.long 0))
                                                                                          let a4 ← (pure Value.nil)
                                                                                          let a5 ← (pure tailPosition)
                                                                                          let a6 ← (pure args_819)
                                                                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                                                else
                                                                                  do
                                                                                    let a0 ← (do
                                                                                      let r ← (pure Value.nil)
                                                                                      pure Value.nil)
                                                                                    let a1 ← (pure (Value.long 0))
                                                                                    let a2 ← (pure (Value.long 0))
                                                                                    let a3 ← (pure Value.nil)
                                                                                    let a4 ← (pure fexpr)
                                                                                    let a5 ← (pure args_819)
                                                                                    let a6 ← (pure tailPosition)
                                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                        else
                                                          do
                                                            let condv835 ← ((do
                                                              let andx815 ← ((do
                                                              let andx811 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                              pure (Value.bool b))
                                                              let andp812 ← Clj.asBool andx811
                                                              if andp812 then
                                                                (do
                                                                  let andy813 ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure form)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 2))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andq814 ← Clj.asBool andy813
                                                                  pure (Value.bool andq814))
                                                              else pure (Value.bool false)))
                                                              let andp816 ← Clj.asBool andx815
                                                              if andp816 then
                                                                (do
                                                                  let andy817 ← (pure (Value.bool false))
                                                                  let andq818 ← Clj.asBool andy817
                                                                  pure (Value.bool andq818))
                                                              else pure (Value.bool false)))
                                                            let condb836 ← Clj.asBool condv835
                                                            if condb836 then
                                                              do
                                                                let target ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let a0 ← (pure form)
                                                                    Clj.secondV a0)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                                            else
                                                              do
                                                                let mut args_819 := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut s_820 := (← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure form)
                                                                      Clj.nextV r)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done3 := false
                                                                    while !done3 do
                                                                      do
                                                                        let condv821 ← (do
                                                                          let a0 ← (pure s_820)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb822 ← Clj.asBool condv821
                                                                        if condb822 then
                                                                          do
                                                                            args_819 := (← (do
                                                                              let r ← (pure args_819)
                                                                              let a0 ← (do
                                                                                let a0 ← (pure context)
                                                                                let a1 ← (do
                                                                                  let r ← (pure s_820)
                                                                                  Clj.firstV r)
                                                                                Compiler_analyze_2 call [a0, a1])
                                                                              Clj.conjV r a0))
                                                                            do
                                                                              s_820 := (← (do
                                                                                let r ← (pure s_820)
                                                                                Clj.nextV r))
                                                                              pure ()
                                                                        else
                                                                          done3 := true
                                                                  do
                                                                    let condv831 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                      pure (Value.bool b))
                                                                    let condb832 ← Clj.asBool condv831
                                                                    if condb832 then
                                                                      do
                                                                        let condv833 ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args_819)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let condb834 ← Clj.asBool condv833
                                                                        if condb834 then
                                                                          pure fexpr
                                                                        else
                                                                          Clj.externalV "Java throw at line None"
                                                                    else
                                                                      do
                                                                        let condv823 ← (do
                                                                          let x ← (pure fexpr)
                                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                          pure (Value.bool b))
                                                                        let condb824 ← Clj.asBool condv823
                                                                        if condb824 then
                                                                          do
                                                                            let qmexpr ← (pure fexpr)
                                                                            do
                                                                              let condv829 ← ((do
                                                                                let andx825 ← (do
                                                                                let a0 ← (do
                                                                                  let o ← (pure qmexpr)
                                                                                  Clj.jfield o "kind")
                                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let andp826 ← Clj.asBool andx825
                                                                                if andp826 then
                                                                                  (do
                                                                                    let andy827 ← (do
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure args_819)
                                                                                  Clj.javaCountV a0)
                                                                                let a1 ← (pure (Value.long 0))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andq828 ← Clj.asBool andy827
                                                                                    pure (Value.bool andq828))
                                                                                else pure (Value.bool false)))
                                                                              let condb830 ← Clj.asBool condv829
                                                                              if condb830 then
                                                                                Clj.externalV "Java throw at line None"
                                                                              else
                                                                                do
                                                                                  let a0 ← (pure qmexpr)
                                                                                  let a1 ← (do
                                                                                    let r ← (pure Value.nil)
                                                                                    pure Value.nil)
                                                                                  let a2 ← (pure (Value.long 0))
                                                                                  let a3 ← (pure (Value.long 0))
                                                                                  let a4 ← (pure Value.nil)
                                                                                  let a5 ← (pure tailPosition)
                                                                                  let a6 ← (pure args_819)
                                                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                                        else
                                                                          do
                                                                            let a0 ← (do
                                                                              let r ← (pure Value.nil)
                                                                              pure Value.nil)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            let a2 ← (pure (Value.long 0))
                                                                            let a3 ← (pure Value.nil)
                                                                            let a4 ← (pure fexpr)
                                                                            let a5 ← (pure args_819)
                                                                            let a6 ← (pure tailPosition)
                                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                    else
                                      do
                                        let condv837 ← ((do
                                          let andx807 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                          pure (Value.bool b))
                                          let andp808 ← Clj.asBool andx807
                                          if andp808 then
                                            (do
                                              let andy809 ← (do
                                          let a0 ← (pure context)
                                          let a1 ← (pure (Value.kw "EVAL"))
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let andq810 ← Clj.asBool andy809
                                              pure (Value.bool andq810))
                                          else pure (Value.bool false)))
                                        let condb838 ← Clj.asBool condv837
                                        if condb838 then
                                          do
                                            let v ← (do
                                              let o ← (pure fexpr)
                                              Clj.jfield o "var")
                                            do
                                              let arglists ← (do
                                                let a0 ← (pure Value.nil)
                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                                Clj.getV a0 a1)
                                              do
                                                let arity ← (do
                                                  let a0 ← (do
                                                    let r ← (pure form)
                                                    Clj.nextV r)
                                                  Clj.javaCountV a0)
                                                do
                                                  let mut s_839 := (← (do
                                                    let a0 ← (pure arglists)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done4 := false
                                                    while !done4 do
                                                      do
                                                        let condv845 ← (do
                                                          let a0 ← (pure s_839)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb846 ← Clj.asBool condv845
                                                        if condb846 then
                                                          do
                                                            let mut args_840 := (← (do
                                                              let r ← (pure s_839)
                                                              Clj.firstV r))
                                                            do
                                                              let condv841 ← (do
                                                                let a0 ← (do
                                                                  let r ← (pure args_840)
                                                                  Clj.javaCountV r)
                                                                let a1 ← (pure arity)
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let condb842 ← Clj.asBool condv841
                                                              if condb842 then
                                                                do
                                                                  let primc ← (pure Value.nil)
                                                                  do
                                                                    let condv843 ← (do
                                                                      let a0 ← (pure primc)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb844 ← Clj.asBool condv843
                                                                    if condb844 then
                                                                      do
                                                                        let meta_ ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure Value.nil)
                                                                            let a1 ← (pure Value.nil)
                                                                            Clj.conjV a0 a1)
                                                                          let a1 ← (pure Value.nil)
                                                                          Clj.conjV a0 a1)
                                                                        do
                                                                          let _ ← (Clj.externalV "Java return inside loop")
                                                                    else
                                                                      do
                                                                        let _ ← (Clj.externalV "Java break")
                                                              else
                                                                do
                                                                  s_839 := (← (do
                                                                    let r ← (pure s_839)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                        else
                                                          done4 := true
                                                  do
                                                    let condv835 ← ((do
                                                      let andx815 ← ((do
                                                      let andx811 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                      pure (Value.bool b))
                                                      let andp812 ← Clj.asBool andx811
                                                      if andp812 then
                                                        (do
                                                          let andy813 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure form)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 2))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andq814 ← Clj.asBool andy813
                                                          pure (Value.bool andq814))
                                                      else pure (Value.bool false)))
                                                      let andp816 ← Clj.asBool andx815
                                                      if andp816 then
                                                        (do
                                                          let andy817 ← (pure (Value.bool false))
                                                          let andq818 ← Clj.asBool andy817
                                                          pure (Value.bool andq818))
                                                      else pure (Value.bool false)))
                                                    let condb836 ← Clj.asBool condv835
                                                    if condb836 then
                                                      do
                                                        let target ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let a0 ← (pure form)
                                                            Clj.secondV a0)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                                    else
                                                      do
                                                        let mut args_819 := (← (pure (Value.vec [])))
                                                        do
                                                          let mut s_820 := (← (do
                                                            let a0 ← (do
                                                              let r ← (pure form)
                                                              Clj.nextV r)
                                                            Clj.seqV a0))
                                                          do
                                                            let mut done3 := false
                                                            while !done3 do
                                                              do
                                                                let condv821 ← (do
                                                                  let a0 ← (pure s_820)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb822 ← Clj.asBool condv821
                                                                if condb822 then
                                                                  do
                                                                    args_819 := (← (do
                                                                      let r ← (pure args_819)
                                                                      let a0 ← (do
                                                                        let a0 ← (pure context)
                                                                        let a1 ← (do
                                                                          let r ← (pure s_820)
                                                                          Clj.firstV r)
                                                                        Compiler_analyze_2 call [a0, a1])
                                                                      Clj.conjV r a0))
                                                                    do
                                                                      s_820 := (← (do
                                                                        let r ← (pure s_820)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                                else
                                                                  done3 := true
                                                          do
                                                            let condv831 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                              pure (Value.bool b))
                                                            let condb832 ← Clj.asBool condv831
                                                            if condb832 then
                                                              do
                                                                let condv833 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_819)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let condb834 ← Clj.asBool condv833
                                                                if condb834 then
                                                                  pure fexpr
                                                                else
                                                                  Clj.externalV "Java throw at line None"
                                                            else
                                                              do
                                                                let condv823 ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                  pure (Value.bool b))
                                                                let condb824 ← Clj.asBool condv823
                                                                if condb824 then
                                                                  do
                                                                    let qmexpr ← (pure fexpr)
                                                                    do
                                                                      let condv829 ← ((do
                                                                        let andx825 ← (do
                                                                        let a0 ← (do
                                                                          let o ← (pure qmexpr)
                                                                          Clj.jfield o "kind")
                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andp826 ← Clj.asBool andx825
                                                                        if andp826 then
                                                                          (do
                                                                            let andy827 ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure args_819)
                                                                          Clj.javaCountV a0)
                                                                        let a1 ← (pure (Value.long 0))
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let andq828 ← Clj.asBool andy827
                                                                            pure (Value.bool andq828))
                                                                        else pure (Value.bool false)))
                                                                      let condb830 ← Clj.asBool condv829
                                                                      if condb830 then
                                                                        Clj.externalV "Java throw at line None"
                                                                      else
                                                                        do
                                                                          let a0 ← (pure qmexpr)
                                                                          let a1 ← (do
                                                                            let r ← (pure Value.nil)
                                                                            pure Value.nil)
                                                                          let a2 ← (pure (Value.long 0))
                                                                          let a3 ← (pure (Value.long 0))
                                                                          let a4 ← (pure Value.nil)
                                                                          let a5 ← (pure tailPosition)
                                                                          let a6 ← (pure args_819)
                                                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                                else
                                                                  do
                                                                    let a0 ← (do
                                                                      let r ← (pure Value.nil)
                                                                      pure Value.nil)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    let a2 ← (pure (Value.long 0))
                                                                    let a3 ← (pure Value.nil)
                                                                    let a4 ← (pure fexpr)
                                                                    let a5 ← (pure args_819)
                                                                    let a6 ← (pure tailPosition)
                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                        else
                                          do
                                            let condv835 ← ((do
                                              let andx815 ← ((do
                                              let andx811 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                              pure (Value.bool b))
                                              let andp812 ← Clj.asBool andx811
                                              if andp812 then
                                                (do
                                                  let andy813 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure form)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 2))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let andq814 ← Clj.asBool andy813
                                                  pure (Value.bool andq814))
                                              else pure (Value.bool false)))
                                              let andp816 ← Clj.asBool andx815
                                              if andp816 then
                                                (do
                                                  let andy817 ← (pure (Value.bool false))
                                                  let andq818 ← Clj.asBool andy817
                                                  pure (Value.bool andq818))
                                              else pure (Value.bool false)))
                                            let condb836 ← Clj.asBool condv835
                                            if condb836 then
                                              do
                                                let target ← (do
                                                  let a0 ← (pure context)
                                                  let a1 ← (do
                                                    let a0 ← (pure form)
                                                    Clj.secondV a0)
                                                  Compiler_analyze_2 call [a0, a1])
                                                Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                            else
                                              do
                                                let mut args_819 := (← (pure (Value.vec [])))
                                                do
                                                  let mut s_820 := (← (do
                                                    let a0 ← (do
                                                      let r ← (pure form)
                                                      Clj.nextV r)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done3 := false
                                                    while !done3 do
                                                      do
                                                        let condv821 ← (do
                                                          let a0 ← (pure s_820)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb822 ← Clj.asBool condv821
                                                        if condb822 then
                                                          do
                                                            args_819 := (← (do
                                                              let r ← (pure args_819)
                                                              let a0 ← (do
                                                                let a0 ← (pure context)
                                                                let a1 ← (do
                                                                  let r ← (pure s_820)
                                                                  Clj.firstV r)
                                                                Compiler_analyze_2 call [a0, a1])
                                                              Clj.conjV r a0))
                                                            do
                                                              s_820 := (← (do
                                                                let r ← (pure s_820)
                                                                Clj.nextV r))
                                                              pure ()
                                                        else
                                                          done3 := true
                                                  do
                                                    let condv831 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                      pure (Value.bool b))
                                                    let condb832 ← Clj.asBool condv831
                                                    if condb832 then
                                                      do
                                                        let condv833 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_819)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb834 ← Clj.asBool condv833
                                                        if condb834 then
                                                          pure fexpr
                                                        else
                                                          Clj.externalV "Java throw at line None"
                                                    else
                                                      do
                                                        let condv823 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                          pure (Value.bool b))
                                                        let condb824 ← Clj.asBool condv823
                                                        if condb824 then
                                                          do
                                                            let qmexpr ← (pure fexpr)
                                                            do
                                                              let condv829 ← ((do
                                                                let andx825 ← (do
                                                                let a0 ← (do
                                                                  let o ← (pure qmexpr)
                                                                  Clj.jfield o "kind")
                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andp826 ← Clj.asBool andx825
                                                                if andp826 then
                                                                  (do
                                                                    let andy827 ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args_819)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andq828 ← Clj.asBool andy827
                                                                    pure (Value.bool andq828))
                                                                else pure (Value.bool false)))
                                                              let condb830 ← Clj.asBool condv829
                                                              if condb830 then
                                                                Clj.externalV "Java throw at line None"
                                                              else
                                                                do
                                                                  let a0 ← (pure qmexpr)
                                                                  let a1 ← (do
                                                                    let r ← (pure Value.nil)
                                                                    pure Value.nil)
                                                                  let a2 ← (pure (Value.long 0))
                                                                  let a3 ← (pure (Value.long 0))
                                                                  let a4 ← (pure Value.nil)
                                                                  let a5 ← (pure tailPosition)
                                                                  let a6 ← (pure args_819)
                                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                        else
                                                          do
                                                            let a0 ← (do
                                                              let r ← (pure Value.nil)
                                                              pure Value.nil)
                                                            let a1 ← (pure (Value.long 0))
                                                            let a2 ← (pure (Value.long 0))
                                                            let a3 ← (pure Value.nil)
                                                            let a4 ← (pure fexpr)
                                                            let a5 ← (pure args_819)
                                                            let a6 ← (pure tailPosition)
                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let condv837 ← ((do
                                    let andx807 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                    let andp808 ← Clj.asBool andx807
                                    if andp808 then
                                      (do
                                        let andy809 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let andq810 ← Clj.asBool andy809
                                        pure (Value.bool andq810))
                                    else pure (Value.bool false)))
                                  let condb838 ← Clj.asBool condv837
                                  if condb838 then
                                    do
                                      let v ← (do
                                        let o ← (pure fexpr)
                                        Clj.jfield o "var")
                                      do
                                        let arglists ← (do
                                          let a0 ← (pure Value.nil)
                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                          Clj.getV a0 a1)
                                        do
                                          let arity ← (do
                                            let a0 ← (do
                                              let r ← (pure form)
                                              Clj.nextV r)
                                            Clj.javaCountV a0)
                                          do
                                            let mut s_839 := (← (do
                                              let a0 ← (pure arglists)
                                              Clj.seqV a0))
                                            do
                                              let mut done4 := false
                                              while !done4 do
                                                do
                                                  let condv845 ← (do
                                                    let a0 ← (pure s_839)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb846 ← Clj.asBool condv845
                                                  if condb846 then
                                                    do
                                                      let mut args_840 := (← (do
                                                        let r ← (pure s_839)
                                                        Clj.firstV r))
                                                      do
                                                        let condv841 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_840)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure arity)
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb842 ← Clj.asBool condv841
                                                        if condb842 then
                                                          do
                                                            let primc ← (pure Value.nil)
                                                            do
                                                              let condv843 ← (do
                                                                let a0 ← (pure primc)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb844 ← Clj.asBool condv843
                                                              if condb844 then
                                                                do
                                                                  let meta_ ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure Value.nil)
                                                                      let a1 ← (pure Value.nil)
                                                                      Clj.conjV a0 a1)
                                                                    let a1 ← (pure Value.nil)
                                                                    Clj.conjV a0 a1)
                                                                  do
                                                                    let _ ← (Clj.externalV "Java return inside loop")
                                                              else
                                                                do
                                                                  let _ ← (Clj.externalV "Java break")
                                                        else
                                                          do
                                                            s_839 := (← (do
                                                              let r ← (pure s_839)
                                                              Clj.nextV r))
                                                            pure ()
                                                  else
                                                    done4 := true
                                            do
                                              let condv835 ← ((do
                                                let andx815 ← ((do
                                                let andx811 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let andp812 ← Clj.asBool andx811
                                                if andp812 then
                                                  (do
                                                    let andy813 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andq814 ← Clj.asBool andy813
                                                    pure (Value.bool andq814))
                                                else pure (Value.bool false)))
                                                let andp816 ← Clj.asBool andx815
                                                if andp816 then
                                                  (do
                                                    let andy817 ← (pure (Value.bool false))
                                                    let andq818 ← Clj.asBool andy817
                                                    pure (Value.bool andq818))
                                                else pure (Value.bool false)))
                                              let condb836 ← Clj.asBool condv835
                                              if condb836 then
                                                do
                                                  let target ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let a0 ← (pure form)
                                                      Clj.secondV a0)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                              else
                                                do
                                                  let mut args_819 := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s_820 := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done3 := false
                                                      while !done3 do
                                                        do
                                                          let condv821 ← (do
                                                            let a0 ← (pure s_820)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condb822 ← Clj.asBool condv821
                                                          if condb822 then
                                                            do
                                                              args_819 := (← (do
                                                                let r ← (pure args_819)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s_820)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s_820 := (← (do
                                                                  let r ← (pure s_820)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done3 := true
                                                    do
                                                      let condv831 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let condb832 ← Clj.asBool condv831
                                                      if condb832 then
                                                        do
                                                          let condv833 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_819)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let condb834 ← Clj.asBool condv833
                                                          if condb834 then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let condv823 ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let condb824 ← Clj.asBool condv823
                                                          if condb824 then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let condv829 ← ((do
                                                                  let andx825 ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andp826 ← Clj.asBool andx825
                                                                  if andp826 then
                                                                    (do
                                                                      let andy827 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_819)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let andq828 ← Clj.asBool andy827
                                                                      pure (Value.bool andq828))
                                                                  else pure (Value.bool false)))
                                                                let condb830 ← Clj.asBool condv829
                                                                if condb830 then
                                                                  Clj.externalV "Java throw at line None"
                                                                else
                                                                  do
                                                                    let a0 ← (pure qmexpr)
                                                                    let a1 ← (do
                                                                      let r ← (pure Value.nil)
                                                                      pure Value.nil)
                                                                    let a2 ← (pure (Value.long 0))
                                                                    let a3 ← (pure (Value.long 0))
                                                                    let a4 ← (pure Value.nil)
                                                                    let a5 ← (pure tailPosition)
                                                                    let a6 ← (pure args_819)
                                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                          else
                                                            do
                                                              let a0 ← (do
                                                                let r ← (pure Value.nil)
                                                                pure Value.nil)
                                                              let a1 ← (pure (Value.long 0))
                                                              let a2 ← (pure (Value.long 0))
                                                              let a3 ← (pure Value.nil)
                                                              let a4 ← (pure fexpr)
                                                              let a5 ← (pure args_819)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let condv835 ← ((do
                                        let andx815 ← ((do
                                        let andx811 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let andp812 ← Clj.asBool andx811
                                        if andp812 then
                                          (do
                                            let andy813 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andq814 ← Clj.asBool andy813
                                            pure (Value.bool andq814))
                                        else pure (Value.bool false)))
                                        let andp816 ← Clj.asBool andx815
                                        if andp816 then
                                          (do
                                            let andy817 ← (pure (Value.bool false))
                                            let andq818 ← Clj.asBool andy817
                                            pure (Value.bool andq818))
                                        else pure (Value.bool false)))
                                      let condb836 ← Clj.asBool condv835
                                      if condb836 then
                                        do
                                          let target ← (do
                                            let a0 ← (pure context)
                                            let a1 ← (do
                                              let a0 ← (pure form)
                                              Clj.secondV a0)
                                            Compiler_analyze_2 call [a0, a1])
                                          Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                      else
                                        do
                                          let mut args_819 := (← (pure (Value.vec [])))
                                          do
                                            let mut s_820 := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done3 := false
                                              while !done3 do
                                                do
                                                  let condv821 ← (do
                                                    let a0 ← (pure s_820)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb822 ← Clj.asBool condv821
                                                  if condb822 then
                                                    do
                                                      args_819 := (← (do
                                                        let r ← (pure args_819)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s_820)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s_820 := (← (do
                                                          let r ← (pure s_820)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done3 := true
                                            do
                                              let condv831 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let condb832 ← Clj.asBool condv831
                                              if condb832 then
                                                do
                                                  let condv833 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_819)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb834 ← Clj.asBool condv833
                                                  if condb834 then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let condv823 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let condb824 ← Clj.asBool condv823
                                                  if condb824 then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let condv829 ← ((do
                                                          let andx825 ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andp826 ← Clj.asBool andx825
                                                          if andp826 then
                                                            (do
                                                              let andy827 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_819)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq828 ← Clj.asBool andy827
                                                              pure (Value.bool andq828))
                                                          else pure (Value.bool false)))
                                                        let condb830 ← Clj.asBool condv829
                                                        if condb830 then
                                                          Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let a0 ← (pure qmexpr)
                                                            let a1 ← (do
                                                              let r ← (pure Value.nil)
                                                              pure Value.nil)
                                                            let a2 ← (pure (Value.long 0))
                                                            let a3 ← (pure (Value.long 0))
                                                            let a4 ← (pure Value.nil)
                                                            let a5 ← (pure tailPosition)
                                                            let a6 ← (pure args_819)
                                                            Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                  else
                                                    do
                                                      let a0 ← (do
                                                        let r ← (pure Value.nil)
                                                        pure Value.nil)
                                                      let a1 ← (pure (Value.long 0))
                                                      let a2 ← (pure (Value.long 0))
                                                      let a3 ← (pure Value.nil)
                                                      let a4 ← (pure fexpr)
                                                      let a5 ← (pure args_819)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                    else
                      do
                        let condv847 ← ((do
                          let andx803 ← ((do
                          let andx799 ← (do
                          let a0 ← (pure (Value.bool false))
                          pure (Value.bool (Clj.truthy a0)))
                          let andp800 ← Clj.asBool andx799
                          if andp800 then
                            (do
                              let andy801 ← (do
                          let x ← (pure fexpr)
                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                          pure (Value.bool b))
                              let andq802 ← Clj.asBool andy801
                              pure (Value.bool andq802))
                          else pure (Value.bool false)))
                          let andp804 ← Clj.asBool andx803
                          if andp804 then
                            (do
                              let andy805 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andq806 ← Clj.asBool andy805
                              pure (Value.bool andq806))
                          else pure (Value.bool false)))
                        let condb848 ← Clj.asBool condv847
                        if condb848 then
                          do
                            let v ← (do
                              let o ← (pure fexpr)
                              Clj.jfield o "var")
                            do
                              let condv853 ← ((do
                                let andx849 ← (do
                                let x ← (do
                                  let r ← (pure v)
                                  call r "isDynamic" [])
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                                let andp850 ← Clj.asBool andx849
                                if andp850 then
                                  (do
                                    let andy851 ← (do
                                let x ← (do
                                  let a0 ← (do
                                    let a0 ← (do
                                      let r ← (pure v)
                                      pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/redefKey")
                                    let a2 ← (pure (Value.bool false))
                                    Clj.externalV "unmodeled static: clojure.lang.RT/get")
                                  pure (Value.bool (Clj.truthy a0)))
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                                    let andq852 ← Clj.asBool andy851
                                    pure (Value.bool andq852))
                                else pure (Value.bool false)))
                              let condb854 ← Clj.asBool condv853
                              if condb854 then
                                do
                                  let formtag ← (pure Value.nil)
                                  do
                                    let arglists ← (do
                                      let a0 ← (pure Value.nil)
                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                      Clj.getV a0 a1)
                                    do
                                      let arity ← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.javaCountV a0)
                                      do
                                        let sigtag ← (do
                                          let a0 ← (pure arity)
                                          let a1 ← (pure v)
                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/sigTag")
                                        do
                                          let vtag ← (do
                                            let a0 ← (pure Value.nil)
                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/TAG_KEY")
                                            Clj.getV a0 a1)
                                          do
                                            let ret ← (do
                                              let a0 ← (pure v)
                                              let a1 ← (do
                                                let a0 ← (pure form)
                                                Clj.nextV a0)
                                              let a2 ← ((do
                                                let condx857 ← (do
                                                let a0 ← (pure formtag)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let condp858 ← Clj.asBool condx857
                                                if condp858 then
                                                  pure formtag
                                                else
                                                  (do
                                                    let condx855 ← (do
                                                    let a0 ← (pure sigtag)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condp856 ← Clj.asBool condx855
                                                    if condp856 then
                                                      pure sigtag
                                                    else
                                                      pure vtag)))
                                              let a3 ← (pure tailPosition)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                            do
                                              let condv859 ← (do
                                                let a0 ← (pure ret)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb860 ← Clj.asBool condv859
                                              if condb860 then
                                                pure ret
                                              else
                                                do
                                                  let condv837 ← ((do
                                                    let andx807 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                    pure (Value.bool b))
                                                    let andp808 ← Clj.asBool andx807
                                                    if andp808 then
                                                      (do
                                                        let andy809 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure (Value.kw "EVAL"))
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let andq810 ← Clj.asBool andy809
                                                        pure (Value.bool andq810))
                                                    else pure (Value.bool false)))
                                                  let condb838 ← Clj.asBool condv837
                                                  if condb838 then
                                                    do
                                                      let v ← (do
                                                        let o ← (pure fexpr)
                                                        Clj.jfield o "var")
                                                      do
                                                        let arglists ← (do
                                                          let a0 ← (pure Value.nil)
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                                          Clj.getV a0 a1)
                                                        do
                                                          let arity ← (do
                                                            let a0 ← (do
                                                              let r ← (pure form)
                                                              Clj.nextV r)
                                                            Clj.javaCountV a0)
                                                          do
                                                            let mut s_839 := (← (do
                                                              let a0 ← (pure arglists)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done4 := false
                                                              while !done4 do
                                                                do
                                                                  let condv845 ← (do
                                                                    let a0 ← (pure s_839)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb846 ← Clj.asBool condv845
                                                                  if condb846 then
                                                                    do
                                                                      let mut args_840 := (← (do
                                                                        let r ← (pure s_839)
                                                                        Clj.firstV r))
                                                                      do
                                                                        let condv841 ← (do
                                                                          let a0 ← (do
                                                                            let r ← (pure args_840)
                                                                            Clj.javaCountV r)
                                                                          let a1 ← (pure arity)
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let condb842 ← Clj.asBool condv841
                                                                        if condb842 then
                                                                          do
                                                                            let primc ← (pure Value.nil)
                                                                            do
                                                                              let condv843 ← (do
                                                                                let a0 ← (pure primc)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let condb844 ← Clj.asBool condv843
                                                                              if condb844 then
                                                                                do
                                                                                  let meta_ ← (do
                                                                                    let a0 ← (do
                                                                                      let a0 ← (pure Value.nil)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      Clj.conjV a0 a1)
                                                                                    let a1 ← (pure Value.nil)
                                                                                    Clj.conjV a0 a1)
                                                                                  do
                                                                                    let _ ← (Clj.externalV "Java return inside loop")
                                                                              else
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java break")
                                                                        else
                                                                          do
                                                                            s_839 := (← (do
                                                                              let r ← (pure s_839)
                                                                              Clj.nextV r))
                                                                            pure ()
                                                                  else
                                                                    done4 := true
                                                            do
                                                              let condv835 ← ((do
                                                                let andx815 ← ((do
                                                                let andx811 ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                pure (Value.bool b))
                                                                let andp812 ← Clj.asBool andx811
                                                                if andp812 then
                                                                  (do
                                                                    let andy813 ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure form)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 2))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andq814 ← Clj.asBool andy813
                                                                    pure (Value.bool andq814))
                                                                else pure (Value.bool false)))
                                                                let andp816 ← Clj.asBool andx815
                                                                if andp816 then
                                                                  (do
                                                                    let andy817 ← (pure (Value.bool false))
                                                                    let andq818 ← Clj.asBool andy817
                                                                    pure (Value.bool andq818))
                                                                else pure (Value.bool false)))
                                                              let condb836 ← Clj.asBool condv835
                                                              if condb836 then
                                                                do
                                                                  let target ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (do
                                                                      let a0 ← (pure form)
                                                                      Clj.secondV a0)
                                                                    Compiler_analyze_2 call [a0, a1])
                                                                  Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                                              else
                                                                do
                                                                  let mut args_819 := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut s_820 := (← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure form)
                                                                        Clj.nextV r)
                                                                      Clj.seqV a0))
                                                                    do
                                                                      let mut done3 := false
                                                                      while !done3 do
                                                                        do
                                                                          let condv821 ← (do
                                                                            let a0 ← (pure s_820)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let condb822 ← Clj.asBool condv821
                                                                          if condb822 then
                                                                            do
                                                                              args_819 := (← (do
                                                                                let r ← (pure args_819)
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (do
                                                                                    let r ← (pure s_820)
                                                                                    Clj.firstV r)
                                                                                  Compiler_analyze_2 call [a0, a1])
                                                                                Clj.conjV r a0))
                                                                              do
                                                                                s_820 := (← (do
                                                                                  let r ← (pure s_820)
                                                                                  Clj.nextV r))
                                                                                pure ()
                                                                          else
                                                                            done3 := true
                                                                    do
                                                                      let condv831 ← (do
                                                                        let x ← (pure fexpr)
                                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                        pure (Value.bool b))
                                                                      let condb832 ← Clj.asBool condv831
                                                                      if condb832 then
                                                                        do
                                                                          let condv833 ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args_819)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let condb834 ← Clj.asBool condv833
                                                                          if condb834 then
                                                                            pure fexpr
                                                                          else
                                                                            Clj.externalV "Java throw at line None"
                                                                      else
                                                                        do
                                                                          let condv823 ← (do
                                                                            let x ← (pure fexpr)
                                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                            pure (Value.bool b))
                                                                          let condb824 ← Clj.asBool condv823
                                                                          if condb824 then
                                                                            do
                                                                              let qmexpr ← (pure fexpr)
                                                                              do
                                                                                let condv829 ← ((do
                                                                                  let andx825 ← (do
                                                                                  let a0 ← (do
                                                                                    let o ← (pure qmexpr)
                                                                                    Clj.jfield o "kind")
                                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp826 ← Clj.asBool andx825
                                                                                  if andp826 then
                                                                                    (do
                                                                                      let andy827 ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args_819)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq828 ← Clj.asBool andy827
                                                                                      pure (Value.bool andq828))
                                                                                  else pure (Value.bool false)))
                                                                                let condb830 ← Clj.asBool condv829
                                                                                if condb830 then
                                                                                  Clj.externalV "Java throw at line None"
                                                                                else
                                                                                  do
                                                                                    let a0 ← (pure qmexpr)
                                                                                    let a1 ← (do
                                                                                      let r ← (pure Value.nil)
                                                                                      pure Value.nil)
                                                                                    let a2 ← (pure (Value.long 0))
                                                                                    let a3 ← (pure (Value.long 0))
                                                                                    let a4 ← (pure Value.nil)
                                                                                    let a5 ← (pure tailPosition)
                                                                                    let a6 ← (pure args_819)
                                                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                                          else
                                                                            do
                                                                              let a0 ← (do
                                                                                let r ← (pure Value.nil)
                                                                                pure Value.nil)
                                                                              let a1 ← (pure (Value.long 0))
                                                                              let a2 ← (pure (Value.long 0))
                                                                              let a3 ← (pure Value.nil)
                                                                              let a4 ← (pure fexpr)
                                                                              let a5 ← (pure args_819)
                                                                              let a6 ← (pure tailPosition)
                                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                  else
                                                    do
                                                      let condv835 ← ((do
                                                        let andx815 ← ((do
                                                        let andx811 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                        pure (Value.bool b))
                                                        let andp812 ← Clj.asBool andx811
                                                        if andp812 then
                                                          (do
                                                            let andy813 ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure form)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 2))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andq814 ← Clj.asBool andy813
                                                            pure (Value.bool andq814))
                                                        else pure (Value.bool false)))
                                                        let andp816 ← Clj.asBool andx815
                                                        if andp816 then
                                                          (do
                                                            let andy817 ← (pure (Value.bool false))
                                                            let andq818 ← Clj.asBool andy817
                                                            pure (Value.bool andq818))
                                                        else pure (Value.bool false)))
                                                      let condb836 ← Clj.asBool condv835
                                                      if condb836 then
                                                        do
                                                          let target ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let a0 ← (pure form)
                                                              Clj.secondV a0)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                                      else
                                                        do
                                                          let mut args_819 := (← (pure (Value.vec [])))
                                                          do
                                                            let mut s_820 := (← (do
                                                              let a0 ← (do
                                                                let r ← (pure form)
                                                                Clj.nextV r)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done3 := false
                                                              while !done3 do
                                                                do
                                                                  let condv821 ← (do
                                                                    let a0 ← (pure s_820)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb822 ← Clj.asBool condv821
                                                                  if condb822 then
                                                                    do
                                                                      args_819 := (← (do
                                                                        let r ← (pure args_819)
                                                                        let a0 ← (do
                                                                          let a0 ← (pure context)
                                                                          let a1 ← (do
                                                                            let r ← (pure s_820)
                                                                            Clj.firstV r)
                                                                          Compiler_analyze_2 call [a0, a1])
                                                                        Clj.conjV r a0))
                                                                      do
                                                                        s_820 := (← (do
                                                                          let r ← (pure s_820)
                                                                          Clj.nextV r))
                                                                        pure ()
                                                                  else
                                                                    done3 := true
                                                            do
                                                              let condv831 ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                pure (Value.bool b))
                                                              let condb832 ← Clj.asBool condv831
                                                              if condb832 then
                                                                do
                                                                  let condv833 ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args_819)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let condb834 ← Clj.asBool condv833
                                                                  if condb834 then
                                                                    pure fexpr
                                                                  else
                                                                    Clj.externalV "Java throw at line None"
                                                              else
                                                                do
                                                                  let condv823 ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                    pure (Value.bool b))
                                                                  let condb824 ← Clj.asBool condv823
                                                                  if condb824 then
                                                                    do
                                                                      let qmexpr ← (pure fexpr)
                                                                      do
                                                                        let condv829 ← ((do
                                                                          let andx825 ← (do
                                                                          let a0 ← (do
                                                                            let o ← (pure qmexpr)
                                                                            Clj.jfield o "kind")
                                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andp826 ← Clj.asBool andx825
                                                                          if andp826 then
                                                                            (do
                                                                              let andy827 ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args_819)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let andq828 ← Clj.asBool andy827
                                                                              pure (Value.bool andq828))
                                                                          else pure (Value.bool false)))
                                                                        let condb830 ← Clj.asBool condv829
                                                                        if condb830 then
                                                                          Clj.externalV "Java throw at line None"
                                                                        else
                                                                          do
                                                                            let a0 ← (pure qmexpr)
                                                                            let a1 ← (do
                                                                              let r ← (pure Value.nil)
                                                                              pure Value.nil)
                                                                            let a2 ← (pure (Value.long 0))
                                                                            let a3 ← (pure (Value.long 0))
                                                                            let a4 ← (pure Value.nil)
                                                                            let a5 ← (pure tailPosition)
                                                                            let a6 ← (pure args_819)
                                                                            Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                                  else
                                                                    do
                                                                      let a0 ← (do
                                                                        let r ← (pure Value.nil)
                                                                        pure Value.nil)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      let a2 ← (pure (Value.long 0))
                                                                      let a3 ← (pure Value.nil)
                                                                      let a4 ← (pure fexpr)
                                                                      let a5 ← (pure args_819)
                                                                      let a6 ← (pure tailPosition)
                                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let condv837 ← ((do
                                    let andx807 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                    let andp808 ← Clj.asBool andx807
                                    if andp808 then
                                      (do
                                        let andy809 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let andq810 ← Clj.asBool andy809
                                        pure (Value.bool andq810))
                                    else pure (Value.bool false)))
                                  let condb838 ← Clj.asBool condv837
                                  if condb838 then
                                    do
                                      let v ← (do
                                        let o ← (pure fexpr)
                                        Clj.jfield o "var")
                                      do
                                        let arglists ← (do
                                          let a0 ← (pure Value.nil)
                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                          Clj.getV a0 a1)
                                        do
                                          let arity ← (do
                                            let a0 ← (do
                                              let r ← (pure form)
                                              Clj.nextV r)
                                            Clj.javaCountV a0)
                                          do
                                            let mut s_839 := (← (do
                                              let a0 ← (pure arglists)
                                              Clj.seqV a0))
                                            do
                                              let mut done4 := false
                                              while !done4 do
                                                do
                                                  let condv845 ← (do
                                                    let a0 ← (pure s_839)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb846 ← Clj.asBool condv845
                                                  if condb846 then
                                                    do
                                                      let mut args_840 := (← (do
                                                        let r ← (pure s_839)
                                                        Clj.firstV r))
                                                      do
                                                        let condv841 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_840)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure arity)
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb842 ← Clj.asBool condv841
                                                        if condb842 then
                                                          do
                                                            let primc ← (pure Value.nil)
                                                            do
                                                              let condv843 ← (do
                                                                let a0 ← (pure primc)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb844 ← Clj.asBool condv843
                                                              if condb844 then
                                                                do
                                                                  let meta_ ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure Value.nil)
                                                                      let a1 ← (pure Value.nil)
                                                                      Clj.conjV a0 a1)
                                                                    let a1 ← (pure Value.nil)
                                                                    Clj.conjV a0 a1)
                                                                  do
                                                                    let _ ← (Clj.externalV "Java return inside loop")
                                                              else
                                                                do
                                                                  let _ ← (Clj.externalV "Java break")
                                                        else
                                                          do
                                                            s_839 := (← (do
                                                              let r ← (pure s_839)
                                                              Clj.nextV r))
                                                            pure ()
                                                  else
                                                    done4 := true
                                            do
                                              let condv835 ← ((do
                                                let andx815 ← ((do
                                                let andx811 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let andp812 ← Clj.asBool andx811
                                                if andp812 then
                                                  (do
                                                    let andy813 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andq814 ← Clj.asBool andy813
                                                    pure (Value.bool andq814))
                                                else pure (Value.bool false)))
                                                let andp816 ← Clj.asBool andx815
                                                if andp816 then
                                                  (do
                                                    let andy817 ← (pure (Value.bool false))
                                                    let andq818 ← Clj.asBool andy817
                                                    pure (Value.bool andq818))
                                                else pure (Value.bool false)))
                                              let condb836 ← Clj.asBool condv835
                                              if condb836 then
                                                do
                                                  let target ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let a0 ← (pure form)
                                                      Clj.secondV a0)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                              else
                                                do
                                                  let mut args_819 := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s_820 := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done3 := false
                                                      while !done3 do
                                                        do
                                                          let condv821 ← (do
                                                            let a0 ← (pure s_820)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condb822 ← Clj.asBool condv821
                                                          if condb822 then
                                                            do
                                                              args_819 := (← (do
                                                                let r ← (pure args_819)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s_820)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s_820 := (← (do
                                                                  let r ← (pure s_820)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done3 := true
                                                    do
                                                      let condv831 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let condb832 ← Clj.asBool condv831
                                                      if condb832 then
                                                        do
                                                          let condv833 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_819)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let condb834 ← Clj.asBool condv833
                                                          if condb834 then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let condv823 ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let condb824 ← Clj.asBool condv823
                                                          if condb824 then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let condv829 ← ((do
                                                                  let andx825 ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andp826 ← Clj.asBool andx825
                                                                  if andp826 then
                                                                    (do
                                                                      let andy827 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_819)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let andq828 ← Clj.asBool andy827
                                                                      pure (Value.bool andq828))
                                                                  else pure (Value.bool false)))
                                                                let condb830 ← Clj.asBool condv829
                                                                if condb830 then
                                                                  Clj.externalV "Java throw at line None"
                                                                else
                                                                  do
                                                                    let a0 ← (pure qmexpr)
                                                                    let a1 ← (do
                                                                      let r ← (pure Value.nil)
                                                                      pure Value.nil)
                                                                    let a2 ← (pure (Value.long 0))
                                                                    let a3 ← (pure (Value.long 0))
                                                                    let a4 ← (pure Value.nil)
                                                                    let a5 ← (pure tailPosition)
                                                                    let a6 ← (pure args_819)
                                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                          else
                                                            do
                                                              let a0 ← (do
                                                                let r ← (pure Value.nil)
                                                                pure Value.nil)
                                                              let a1 ← (pure (Value.long 0))
                                                              let a2 ← (pure (Value.long 0))
                                                              let a3 ← (pure Value.nil)
                                                              let a4 ← (pure fexpr)
                                                              let a5 ← (pure args_819)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let condv835 ← ((do
                                        let andx815 ← ((do
                                        let andx811 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let andp812 ← Clj.asBool andx811
                                        if andp812 then
                                          (do
                                            let andy813 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andq814 ← Clj.asBool andy813
                                            pure (Value.bool andq814))
                                        else pure (Value.bool false)))
                                        let andp816 ← Clj.asBool andx815
                                        if andp816 then
                                          (do
                                            let andy817 ← (pure (Value.bool false))
                                            let andq818 ← Clj.asBool andy817
                                            pure (Value.bool andq818))
                                        else pure (Value.bool false)))
                                      let condb836 ← Clj.asBool condv835
                                      if condb836 then
                                        do
                                          let target ← (do
                                            let a0 ← (pure context)
                                            let a1 ← (do
                                              let a0 ← (pure form)
                                              Clj.secondV a0)
                                            Compiler_analyze_2 call [a0, a1])
                                          Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                      else
                                        do
                                          let mut args_819 := (← (pure (Value.vec [])))
                                          do
                                            let mut s_820 := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done3 := false
                                              while !done3 do
                                                do
                                                  let condv821 ← (do
                                                    let a0 ← (pure s_820)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb822 ← Clj.asBool condv821
                                                  if condb822 then
                                                    do
                                                      args_819 := (← (do
                                                        let r ← (pure args_819)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s_820)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s_820 := (← (do
                                                          let r ← (pure s_820)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done3 := true
                                            do
                                              let condv831 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let condb832 ← Clj.asBool condv831
                                              if condb832 then
                                                do
                                                  let condv833 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_819)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb834 ← Clj.asBool condv833
                                                  if condb834 then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let condv823 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let condb824 ← Clj.asBool condv823
                                                  if condb824 then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let condv829 ← ((do
                                                          let andx825 ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andp826 ← Clj.asBool andx825
                                                          if andp826 then
                                                            (do
                                                              let andy827 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_819)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq828 ← Clj.asBool andy827
                                                              pure (Value.bool andq828))
                                                          else pure (Value.bool false)))
                                                        let condb830 ← Clj.asBool condv829
                                                        if condb830 then
                                                          Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let a0 ← (pure qmexpr)
                                                            let a1 ← (do
                                                              let r ← (pure Value.nil)
                                                              pure Value.nil)
                                                            let a2 ← (pure (Value.long 0))
                                                            let a3 ← (pure (Value.long 0))
                                                            let a4 ← (pure Value.nil)
                                                            let a5 ← (pure tailPosition)
                                                            let a6 ← (pure args_819)
                                                            Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                  else
                                                    do
                                                      let a0 ← (do
                                                        let r ← (pure Value.nil)
                                                        pure Value.nil)
                                                      let a1 ← (pure (Value.long 0))
                                                      let a2 ← (pure (Value.long 0))
                                                      let a3 ← (pure Value.nil)
                                                      let a4 ← (pure fexpr)
                                                      let a5 ← (pure args_819)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let condv837 ← ((do
                              let andx807 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                              let andp808 ← Clj.asBool andx807
                              if andp808 then
                                (do
                                  let andy809 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let andq810 ← Clj.asBool andy809
                                  pure (Value.bool andq810))
                              else pure (Value.bool false)))
                            let condb838 ← Clj.asBool condv837
                            if condb838 then
                              do
                                let v ← (do
                                  let o ← (pure fexpr)
                                  Clj.jfield o "var")
                                do
                                  let arglists ← (do
                                    let a0 ← (pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                    Clj.getV a0 a1)
                                  do
                                    let arity ← (do
                                      let a0 ← (do
                                        let r ← (pure form)
                                        Clj.nextV r)
                                      Clj.javaCountV a0)
                                    do
                                      let mut s_839 := (← (do
                                        let a0 ← (pure arglists)
                                        Clj.seqV a0))
                                      do
                                        let mut done4 := false
                                        while !done4 do
                                          do
                                            let condv845 ← (do
                                              let a0 ← (pure s_839)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb846 ← Clj.asBool condv845
                                            if condb846 then
                                              do
                                                let mut args_840 := (← (do
                                                  let r ← (pure s_839)
                                                  Clj.firstV r))
                                                do
                                                  let condv841 ← (do
                                                    let a0 ← (do
                                                      let r ← (pure args_840)
                                                      Clj.javaCountV r)
                                                    let a1 ← (pure arity)
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb842 ← Clj.asBool condv841
                                                  if condb842 then
                                                    do
                                                      let primc ← (pure Value.nil)
                                                      do
                                                        let condv843 ← (do
                                                          let a0 ← (pure primc)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb844 ← Clj.asBool condv843
                                                        if condb844 then
                                                          do
                                                            let meta_ ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure Value.nil)
                                                                let a1 ← (pure Value.nil)
                                                                Clj.conjV a0 a1)
                                                              let a1 ← (pure Value.nil)
                                                              Clj.conjV a0 a1)
                                                            do
                                                              let _ ← (Clj.externalV "Java return inside loop")
                                                        else
                                                          do
                                                            let _ ← (Clj.externalV "Java break")
                                                  else
                                                    do
                                                      s_839 := (← (do
                                                        let r ← (pure s_839)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              done4 := true
                                      do
                                        let condv835 ← ((do
                                          let andx815 ← ((do
                                          let andx811 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let andp812 ← Clj.asBool andx811
                                          if andp812 then
                                            (do
                                              let andy813 ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq814 ← Clj.asBool andy813
                                              pure (Value.bool andq814))
                                          else pure (Value.bool false)))
                                          let andp816 ← Clj.asBool andx815
                                          if andp816 then
                                            (do
                                              let andy817 ← (pure (Value.bool false))
                                              let andq818 ← Clj.asBool andy817
                                              pure (Value.bool andq818))
                                          else pure (Value.bool false)))
                                        let condb836 ← Clj.asBool condv835
                                        if condb836 then
                                          do
                                            let target ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (do
                                                let a0 ← (pure form)
                                                Clj.secondV a0)
                                              Compiler_analyze_2 call [a0, a1])
                                            Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                        else
                                          do
                                            let mut args_819 := (← (pure (Value.vec [])))
                                            do
                                              let mut s_820 := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done3 := false
                                                while !done3 do
                                                  do
                                                    let condv821 ← (do
                                                      let a0 ← (pure s_820)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb822 ← Clj.asBool condv821
                                                    if condb822 then
                                                      do
                                                        args_819 := (← (do
                                                          let r ← (pure args_819)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s_820)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s_820 := (← (do
                                                            let r ← (pure s_820)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done3 := true
                                              do
                                                let condv831 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let condb832 ← Clj.asBool condv831
                                                if condb832 then
                                                  do
                                                    let condv833 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_819)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let condb834 ← Clj.asBool condv833
                                                    if condb834 then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let condv823 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let condb824 ← Clj.asBool condv823
                                                    if condb824 then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let condv829 ← ((do
                                                            let andx825 ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andp826 ← Clj.asBool andx825
                                                            if andp826 then
                                                              (do
                                                                let andy827 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_819)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andq828 ← Clj.asBool andy827
                                                                pure (Value.bool andq828))
                                                            else pure (Value.bool false)))
                                                          let condb830 ← Clj.asBool condv829
                                                          if condb830 then
                                                            Clj.externalV "Java throw at line None"
                                                          else
                                                            do
                                                              let a0 ← (pure qmexpr)
                                                              let a1 ← (do
                                                                let r ← (pure Value.nil)
                                                                pure Value.nil)
                                                              let a2 ← (pure (Value.long 0))
                                                              let a3 ← (pure (Value.long 0))
                                                              let a4 ← (pure Value.nil)
                                                              let a5 ← (pure tailPosition)
                                                              let a6 ← (pure args_819)
                                                              Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                    else
                                                      do
                                                        let a0 ← (do
                                                          let r ← (pure Value.nil)
                                                          pure Value.nil)
                                                        let a1 ← (pure (Value.long 0))
                                                        let a2 ← (pure (Value.long 0))
                                                        let a3 ← (pure Value.nil)
                                                        let a4 ← (pure fexpr)
                                                        let a5 ← (pure args_819)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let condv835 ← ((do
                                  let andx815 ← ((do
                                  let andx811 ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                  pure (Value.bool b))
                                  let andp812 ← Clj.asBool andx811
                                  if andp812 then
                                    (do
                                      let andy813 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure form)
                                    Clj.javaCountV a0)
                                  let a1 ← (pure (Value.long 2))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                      let andq814 ← Clj.asBool andy813
                                      pure (Value.bool andq814))
                                  else pure (Value.bool false)))
                                  let andp816 ← Clj.asBool andx815
                                  if andp816 then
                                    (do
                                      let andy817 ← (pure (Value.bool false))
                                      let andq818 ← Clj.asBool andy817
                                      pure (Value.bool andq818))
                                  else pure (Value.bool false)))
                                let condb836 ← Clj.asBool condv835
                                if condb836 then
                                  do
                                    let target ← (do
                                      let a0 ← (pure context)
                                      let a1 ← (do
                                        let a0 ← (pure form)
                                        Clj.secondV a0)
                                      Compiler_analyze_2 call [a0, a1])
                                    Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                else
                                  do
                                    let mut args_819 := (← (pure (Value.vec [])))
                                    do
                                      let mut s_820 := (← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.seqV a0))
                                      do
                                        let mut done3 := false
                                        while !done3 do
                                          do
                                            let condv821 ← (do
                                              let a0 ← (pure s_820)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb822 ← Clj.asBool condv821
                                            if condb822 then
                                              do
                                                args_819 := (← (do
                                                  let r ← (pure args_819)
                                                  let a0 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let r ← (pure s_820)
                                                      Clj.firstV r)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.conjV r a0))
                                                do
                                                  s_820 := (← (do
                                                    let r ← (pure s_820)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
                                              done3 := true
                                      do
                                        let condv831 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                          pure (Value.bool b))
                                        let condb832 ← Clj.asBool condv831
                                        if condb832 then
                                          do
                                            let condv833 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_819)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb834 ← Clj.asBool condv833
                                            if condb834 then
                                              pure fexpr
                                            else
                                              Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv823 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                              pure (Value.bool b))
                                            let condb824 ← Clj.asBool condv823
                                            if condb824 then
                                              do
                                                let qmexpr ← (pure fexpr)
                                                do
                                                  let condv829 ← ((do
                                                    let andx825 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure qmexpr)
                                                      Clj.jfield o "kind")
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andp826 ← Clj.asBool andx825
                                                    if andp826 then
                                                      (do
                                                        let andy827 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_819)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let andq828 ← Clj.asBool andy827
                                                        pure (Value.bool andq828))
                                                    else pure (Value.bool false)))
                                                  let condb830 ← Clj.asBool condv829
                                                  if condb830 then
                                                    Clj.externalV "Java throw at line None"
                                                  else
                                                    do
                                                      let a0 ← (pure qmexpr)
                                                      let a1 ← (do
                                                        let r ← (pure Value.nil)
                                                        pure Value.nil)
                                                      let a2 ← (pure (Value.long 0))
                                                      let a3 ← (pure (Value.long 0))
                                                      let a4 ← (pure Value.nil)
                                                      let a5 ← (pure tailPosition)
                                                      let a6 ← (pure args_819)
                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                            else
                                              do
                                                let a0 ← (do
                                                  let r ← (pure Value.nil)
                                                  pure Value.nil)
                                                let a1 ← (pure (Value.long 0))
                                                let a2 ← (pure (Value.long 0))
                                                let a3 ← (pure Value.nil)
                                                let a4 ← (pure fexpr)
                                                let a5 ← (pure args_819)
                                                let a6 ← (pure tailPosition)
                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
              else
                do
                  let condv847 ← ((do
                    let andx803 ← ((do
                    let andx799 ← (do
                    let a0 ← (pure (Value.bool false))
                    pure (Value.bool (Clj.truthy a0)))
                    let andp800 ← Clj.asBool andx799
                    if andp800 then
                      (do
                        let andy801 ← (do
                    let x ← (pure fexpr)
                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                    pure (Value.bool b))
                        let andq802 ← Clj.asBool andy801
                        pure (Value.bool andq802))
                    else pure (Value.bool false)))
                    let andp804 ← Clj.asBool andx803
                    if andp804 then
                      (do
                        let andy805 ← (do
                    let a0 ← (pure context)
                    let a1 ← (pure (Value.kw "EVAL"))
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let andq806 ← Clj.asBool andy805
                        pure (Value.bool andq806))
                    else pure (Value.bool false)))
                  let condb848 ← Clj.asBool condv847
                  if condb848 then
                    do
                      let v ← (do
                        let o ← (pure fexpr)
                        Clj.jfield o "var")
                      do
                        let condv853 ← ((do
                          let andx849 ← (do
                          let x ← (do
                            let r ← (pure v)
                            call r "isDynamic" [])
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                          let andp850 ← Clj.asBool andx849
                          if andp850 then
                            (do
                              let andy851 ← (do
                          let x ← (do
                            let a0 ← (do
                              let a0 ← (do
                                let r ← (pure v)
                                pure Value.nil)
                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/redefKey")
                              let a2 ← (pure (Value.bool false))
                              Clj.externalV "unmodeled static: clojure.lang.RT/get")
                            pure (Value.bool (Clj.truthy a0)))
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                              let andq852 ← Clj.asBool andy851
                              pure (Value.bool andq852))
                          else pure (Value.bool false)))
                        let condb854 ← Clj.asBool condv853
                        if condb854 then
                          do
                            let formtag ← (pure Value.nil)
                            do
                              let arglists ← (do
                                let a0 ← (pure Value.nil)
                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                Clj.getV a0 a1)
                              do
                                let arity ← (do
                                  let a0 ← (do
                                    let r ← (pure form)
                                    Clj.nextV r)
                                  Clj.javaCountV a0)
                                do
                                  let sigtag ← (do
                                    let a0 ← (pure arity)
                                    let a1 ← (pure v)
                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/sigTag")
                                  do
                                    let vtag ← (do
                                      let a0 ← (pure Value.nil)
                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/TAG_KEY")
                                      Clj.getV a0 a1)
                                    do
                                      let ret ← (do
                                        let a0 ← (pure v)
                                        let a1 ← (do
                                          let a0 ← (pure form)
                                          Clj.nextV a0)
                                        let a2 ← ((do
                                          let condx857 ← (do
                                          let a0 ← (pure formtag)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let condp858 ← Clj.asBool condx857
                                          if condp858 then
                                            pure formtag
                                          else
                                            (do
                                              let condx855 ← (do
                                              let a0 ← (pure sigtag)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condp856 ← Clj.asBool condx855
                                              if condp856 then
                                                pure sigtag
                                              else
                                                pure vtag)))
                                        let a3 ← (pure tailPosition)
                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                      do
                                        let condv859 ← (do
                                          let a0 ← (pure ret)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb860 ← Clj.asBool condv859
                                        if condb860 then
                                          pure ret
                                        else
                                          do
                                            let condv837 ← ((do
                                              let andx807 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                              pure (Value.bool b))
                                              let andp808 ← Clj.asBool andx807
                                              if andp808 then
                                                (do
                                                  let andy809 ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (pure (Value.kw "EVAL"))
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let andq810 ← Clj.asBool andy809
                                                  pure (Value.bool andq810))
                                              else pure (Value.bool false)))
                                            let condb838 ← Clj.asBool condv837
                                            if condb838 then
                                              do
                                                let v ← (do
                                                  let o ← (pure fexpr)
                                                  Clj.jfield o "var")
                                                do
                                                  let arglists ← (do
                                                    let a0 ← (pure Value.nil)
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                                    Clj.getV a0 a1)
                                                  do
                                                    let arity ← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.javaCountV a0)
                                                    do
                                                      let mut s_839 := (← (do
                                                        let a0 ← (pure arglists)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done4 := false
                                                        while !done4 do
                                                          do
                                                            let condv845 ← (do
                                                              let a0 ← (pure s_839)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb846 ← Clj.asBool condv845
                                                            if condb846 then
                                                              do
                                                                let mut args_840 := (← (do
                                                                  let r ← (pure s_839)
                                                                  Clj.firstV r))
                                                                do
                                                                  let condv841 ← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure args_840)
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure arity)
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let condb842 ← Clj.asBool condv841
                                                                  if condb842 then
                                                                    do
                                                                      let primc ← (pure Value.nil)
                                                                      do
                                                                        let condv843 ← (do
                                                                          let a0 ← (pure primc)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb844 ← Clj.asBool condv843
                                                                        if condb844 then
                                                                          do
                                                                            let meta_ ← (do
                                                                              let a0 ← (do
                                                                                let a0 ← (pure Value.nil)
                                                                                let a1 ← (pure Value.nil)
                                                                                Clj.conjV a0 a1)
                                                                              let a1 ← (pure Value.nil)
                                                                              Clj.conjV a0 a1)
                                                                            do
                                                                              let _ ← (Clj.externalV "Java return inside loop")
                                                                        else
                                                                          do
                                                                            let _ ← (Clj.externalV "Java break")
                                                                  else
                                                                    do
                                                                      s_839 := (← (do
                                                                        let r ← (pure s_839)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                            else
                                                              done4 := true
                                                      do
                                                        let condv835 ← ((do
                                                          let andx815 ← ((do
                                                          let andx811 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                          pure (Value.bool b))
                                                          let andp812 ← Clj.asBool andx811
                                                          if andp812 then
                                                            (do
                                                              let andy813 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure form)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 2))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq814 ← Clj.asBool andy813
                                                              pure (Value.bool andq814))
                                                          else pure (Value.bool false)))
                                                          let andp816 ← Clj.asBool andx815
                                                          if andp816 then
                                                            (do
                                                              let andy817 ← (pure (Value.bool false))
                                                              let andq818 ← Clj.asBool andy817
                                                              pure (Value.bool andq818))
                                                          else pure (Value.bool false)))
                                                        let condb836 ← Clj.asBool condv835
                                                        if condb836 then
                                                          do
                                                            let target ← (do
                                                              let a0 ← (pure context)
                                                              let a1 ← (do
                                                                let a0 ← (pure form)
                                                                Clj.secondV a0)
                                                              Compiler_analyze_2 call [a0, a1])
                                                            Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                                        else
                                                          do
                                                            let mut args_819 := (← (pure (Value.vec [])))
                                                            do
                                                              let mut s_820 := (← (do
                                                                let a0 ← (do
                                                                  let r ← (pure form)
                                                                  Clj.nextV r)
                                                                Clj.seqV a0))
                                                              do
                                                                let mut done3 := false
                                                                while !done3 do
                                                                  do
                                                                    let condv821 ← (do
                                                                      let a0 ← (pure s_820)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb822 ← Clj.asBool condv821
                                                                    if condb822 then
                                                                      do
                                                                        args_819 := (← (do
                                                                          let r ← (pure args_819)
                                                                          let a0 ← (do
                                                                            let a0 ← (pure context)
                                                                            let a1 ← (do
                                                                              let r ← (pure s_820)
                                                                              Clj.firstV r)
                                                                            Compiler_analyze_2 call [a0, a1])
                                                                          Clj.conjV r a0))
                                                                        do
                                                                          s_820 := (← (do
                                                                            let r ← (pure s_820)
                                                                            Clj.nextV r))
                                                                          pure ()
                                                                    else
                                                                      done3 := true
                                                              do
                                                                let condv831 ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                  pure (Value.bool b))
                                                                let condb832 ← Clj.asBool condv831
                                                                if condb832 then
                                                                  do
                                                                    let condv833 ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args_819)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let condb834 ← Clj.asBool condv833
                                                                    if condb834 then
                                                                      pure fexpr
                                                                    else
                                                                      Clj.externalV "Java throw at line None"
                                                                else
                                                                  do
                                                                    let condv823 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                      pure (Value.bool b))
                                                                    let condb824 ← Clj.asBool condv823
                                                                    if condb824 then
                                                                      do
                                                                        let qmexpr ← (pure fexpr)
                                                                        do
                                                                          let condv829 ← ((do
                                                                            let andx825 ← (do
                                                                            let a0 ← (do
                                                                              let o ← (pure qmexpr)
                                                                              Clj.jfield o "kind")
                                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let andp826 ← Clj.asBool andx825
                                                                            if andp826 then
                                                                              (do
                                                                                let andy827 ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args_819)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let andq828 ← Clj.asBool andy827
                                                                                pure (Value.bool andq828))
                                                                            else pure (Value.bool false)))
                                                                          let condb830 ← Clj.asBool condv829
                                                                          if condb830 then
                                                                            Clj.externalV "Java throw at line None"
                                                                          else
                                                                            do
                                                                              let a0 ← (pure qmexpr)
                                                                              let a1 ← (do
                                                                                let r ← (pure Value.nil)
                                                                                pure Value.nil)
                                                                              let a2 ← (pure (Value.long 0))
                                                                              let a3 ← (pure (Value.long 0))
                                                                              let a4 ← (pure Value.nil)
                                                                              let a5 ← (pure tailPosition)
                                                                              let a6 ← (pure args_819)
                                                                              Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                                    else
                                                                      do
                                                                        let a0 ← (do
                                                                          let r ← (pure Value.nil)
                                                                          pure Value.nil)
                                                                        let a1 ← (pure (Value.long 0))
                                                                        let a2 ← (pure (Value.long 0))
                                                                        let a3 ← (pure Value.nil)
                                                                        let a4 ← (pure fexpr)
                                                                        let a5 ← (pure args_819)
                                                                        let a6 ← (pure tailPosition)
                                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                            else
                                              do
                                                let condv835 ← ((do
                                                  let andx815 ← ((do
                                                  let andx811 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                  pure (Value.bool b))
                                                  let andp812 ← Clj.asBool andx811
                                                  if andp812 then
                                                    (do
                                                      let andy813 ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure form)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 2))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let andq814 ← Clj.asBool andy813
                                                      pure (Value.bool andq814))
                                                  else pure (Value.bool false)))
                                                  let andp816 ← Clj.asBool andx815
                                                  if andp816 then
                                                    (do
                                                      let andy817 ← (pure (Value.bool false))
                                                      let andq818 ← Clj.asBool andy817
                                                      pure (Value.bool andq818))
                                                  else pure (Value.bool false)))
                                                let condb836 ← Clj.asBool condv835
                                                if condb836 then
                                                  do
                                                    let target ← (do
                                                      let a0 ← (pure context)
                                                      let a1 ← (do
                                                        let a0 ← (pure form)
                                                        Clj.secondV a0)
                                                      Compiler_analyze_2 call [a0, a1])
                                                    Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                                else
                                                  do
                                                    let mut args_819 := (← (pure (Value.vec [])))
                                                    do
                                                      let mut s_820 := (← (do
                                                        let a0 ← (do
                                                          let r ← (pure form)
                                                          Clj.nextV r)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done3 := false
                                                        while !done3 do
                                                          do
                                                            let condv821 ← (do
                                                              let a0 ← (pure s_820)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb822 ← Clj.asBool condv821
                                                            if condb822 then
                                                              do
                                                                args_819 := (← (do
                                                                  let r ← (pure args_819)
                                                                  let a0 ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (do
                                                                      let r ← (pure s_820)
                                                                      Clj.firstV r)
                                                                    Compiler_analyze_2 call [a0, a1])
                                                                  Clj.conjV r a0))
                                                                do
                                                                  s_820 := (← (do
                                                                    let r ← (pure s_820)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                            else
                                                              done3 := true
                                                      do
                                                        let condv831 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                          pure (Value.bool b))
                                                        let condb832 ← Clj.asBool condv831
                                                        if condb832 then
                                                          do
                                                            let condv833 ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args_819)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let condb834 ← Clj.asBool condv833
                                                            if condb834 then
                                                              pure fexpr
                                                            else
                                                              Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let condv823 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                              pure (Value.bool b))
                                                            let condb824 ← Clj.asBool condv823
                                                            if condb824 then
                                                              do
                                                                let qmexpr ← (pure fexpr)
                                                                do
                                                                  let condv829 ← ((do
                                                                    let andx825 ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure qmexpr)
                                                                      Clj.jfield o "kind")
                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andp826 ← Clj.asBool andx825
                                                                    if andp826 then
                                                                      (do
                                                                        let andy827 ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args_819)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andq828 ← Clj.asBool andy827
                                                                        pure (Value.bool andq828))
                                                                    else pure (Value.bool false)))
                                                                  let condb830 ← Clj.asBool condv829
                                                                  if condb830 then
                                                                    Clj.externalV "Java throw at line None"
                                                                  else
                                                                    do
                                                                      let a0 ← (pure qmexpr)
                                                                      let a1 ← (do
                                                                        let r ← (pure Value.nil)
                                                                        pure Value.nil)
                                                                      let a2 ← (pure (Value.long 0))
                                                                      let a3 ← (pure (Value.long 0))
                                                                      let a4 ← (pure Value.nil)
                                                                      let a5 ← (pure tailPosition)
                                                                      let a6 ← (pure args_819)
                                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                            else
                                                              do
                                                                let a0 ← (do
                                                                  let r ← (pure Value.nil)
                                                                  pure Value.nil)
                                                                let a1 ← (pure (Value.long 0))
                                                                let a2 ← (pure (Value.long 0))
                                                                let a3 ← (pure Value.nil)
                                                                let a4 ← (pure fexpr)
                                                                let a5 ← (pure args_819)
                                                                let a6 ← (pure tailPosition)
                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let condv837 ← ((do
                              let andx807 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                              let andp808 ← Clj.asBool andx807
                              if andp808 then
                                (do
                                  let andy809 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let andq810 ← Clj.asBool andy809
                                  pure (Value.bool andq810))
                              else pure (Value.bool false)))
                            let condb838 ← Clj.asBool condv837
                            if condb838 then
                              do
                                let v ← (do
                                  let o ← (pure fexpr)
                                  Clj.jfield o "var")
                                do
                                  let arglists ← (do
                                    let a0 ← (pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                                    Clj.getV a0 a1)
                                  do
                                    let arity ← (do
                                      let a0 ← (do
                                        let r ← (pure form)
                                        Clj.nextV r)
                                      Clj.javaCountV a0)
                                    do
                                      let mut s_839 := (← (do
                                        let a0 ← (pure arglists)
                                        Clj.seqV a0))
                                      do
                                        let mut done4 := false
                                        while !done4 do
                                          do
                                            let condv845 ← (do
                                              let a0 ← (pure s_839)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb846 ← Clj.asBool condv845
                                            if condb846 then
                                              do
                                                let mut args_840 := (← (do
                                                  let r ← (pure s_839)
                                                  Clj.firstV r))
                                                do
                                                  let condv841 ← (do
                                                    let a0 ← (do
                                                      let r ← (pure args_840)
                                                      Clj.javaCountV r)
                                                    let a1 ← (pure arity)
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb842 ← Clj.asBool condv841
                                                  if condb842 then
                                                    do
                                                      let primc ← (pure Value.nil)
                                                      do
                                                        let condv843 ← (do
                                                          let a0 ← (pure primc)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb844 ← Clj.asBool condv843
                                                        if condb844 then
                                                          do
                                                            let meta_ ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure Value.nil)
                                                                let a1 ← (pure Value.nil)
                                                                Clj.conjV a0 a1)
                                                              let a1 ← (pure Value.nil)
                                                              Clj.conjV a0 a1)
                                                            do
                                                              let _ ← (Clj.externalV "Java return inside loop")
                                                        else
                                                          do
                                                            let _ ← (Clj.externalV "Java break")
                                                  else
                                                    do
                                                      s_839 := (← (do
                                                        let r ← (pure s_839)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              done4 := true
                                      do
                                        let condv835 ← ((do
                                          let andx815 ← ((do
                                          let andx811 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let andp812 ← Clj.asBool andx811
                                          if andp812 then
                                            (do
                                              let andy813 ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq814 ← Clj.asBool andy813
                                              pure (Value.bool andq814))
                                          else pure (Value.bool false)))
                                          let andp816 ← Clj.asBool andx815
                                          if andp816 then
                                            (do
                                              let andy817 ← (pure (Value.bool false))
                                              let andq818 ← Clj.asBool andy817
                                              pure (Value.bool andq818))
                                          else pure (Value.bool false)))
                                        let condb836 ← Clj.asBool condv835
                                        if condb836 then
                                          do
                                            let target ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (do
                                                let a0 ← (pure form)
                                                Clj.secondV a0)
                                              Compiler_analyze_2 call [a0, a1])
                                            Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                        else
                                          do
                                            let mut args_819 := (← (pure (Value.vec [])))
                                            do
                                              let mut s_820 := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done3 := false
                                                while !done3 do
                                                  do
                                                    let condv821 ← (do
                                                      let a0 ← (pure s_820)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb822 ← Clj.asBool condv821
                                                    if condb822 then
                                                      do
                                                        args_819 := (← (do
                                                          let r ← (pure args_819)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s_820)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s_820 := (← (do
                                                            let r ← (pure s_820)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done3 := true
                                              do
                                                let condv831 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let condb832 ← Clj.asBool condv831
                                                if condb832 then
                                                  do
                                                    let condv833 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_819)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let condb834 ← Clj.asBool condv833
                                                    if condb834 then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let condv823 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let condb824 ← Clj.asBool condv823
                                                    if condb824 then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let condv829 ← ((do
                                                            let andx825 ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andp826 ← Clj.asBool andx825
                                                            if andp826 then
                                                              (do
                                                                let andy827 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_819)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andq828 ← Clj.asBool andy827
                                                                pure (Value.bool andq828))
                                                            else pure (Value.bool false)))
                                                          let condb830 ← Clj.asBool condv829
                                                          if condb830 then
                                                            Clj.externalV "Java throw at line None"
                                                          else
                                                            do
                                                              let a0 ← (pure qmexpr)
                                                              let a1 ← (do
                                                                let r ← (pure Value.nil)
                                                                pure Value.nil)
                                                              let a2 ← (pure (Value.long 0))
                                                              let a3 ← (pure (Value.long 0))
                                                              let a4 ← (pure Value.nil)
                                                              let a5 ← (pure tailPosition)
                                                              let a6 ← (pure args_819)
                                                              Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                                    else
                                                      do
                                                        let a0 ← (do
                                                          let r ← (pure Value.nil)
                                                          pure Value.nil)
                                                        let a1 ← (pure (Value.long 0))
                                                        let a2 ← (pure (Value.long 0))
                                                        let a3 ← (pure Value.nil)
                                                        let a4 ← (pure fexpr)
                                                        let a5 ← (pure args_819)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let condv835 ← ((do
                                  let andx815 ← ((do
                                  let andx811 ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                  pure (Value.bool b))
                                  let andp812 ← Clj.asBool andx811
                                  if andp812 then
                                    (do
                                      let andy813 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure form)
                                    Clj.javaCountV a0)
                                  let a1 ← (pure (Value.long 2))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                      let andq814 ← Clj.asBool andy813
                                      pure (Value.bool andq814))
                                  else pure (Value.bool false)))
                                  let andp816 ← Clj.asBool andx815
                                  if andp816 then
                                    (do
                                      let andy817 ← (pure (Value.bool false))
                                      let andq818 ← Clj.asBool andy817
                                      pure (Value.bool andq818))
                                  else pure (Value.bool false)))
                                let condb836 ← Clj.asBool condv835
                                if condb836 then
                                  do
                                    let target ← (do
                                      let a0 ← (pure context)
                                      let a1 ← (do
                                        let a0 ← (pure form)
                                        Clj.secondV a0)
                                      Compiler_analyze_2 call [a0, a1])
                                    Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                else
                                  do
                                    let mut args_819 := (← (pure (Value.vec [])))
                                    do
                                      let mut s_820 := (← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.seqV a0))
                                      do
                                        let mut done3 := false
                                        while !done3 do
                                          do
                                            let condv821 ← (do
                                              let a0 ← (pure s_820)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb822 ← Clj.asBool condv821
                                            if condb822 then
                                              do
                                                args_819 := (← (do
                                                  let r ← (pure args_819)
                                                  let a0 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let r ← (pure s_820)
                                                      Clj.firstV r)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.conjV r a0))
                                                do
                                                  s_820 := (← (do
                                                    let r ← (pure s_820)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
                                              done3 := true
                                      do
                                        let condv831 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                          pure (Value.bool b))
                                        let condb832 ← Clj.asBool condv831
                                        if condb832 then
                                          do
                                            let condv833 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_819)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb834 ← Clj.asBool condv833
                                            if condb834 then
                                              pure fexpr
                                            else
                                              Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv823 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                              pure (Value.bool b))
                                            let condb824 ← Clj.asBool condv823
                                            if condb824 then
                                              do
                                                let qmexpr ← (pure fexpr)
                                                do
                                                  let condv829 ← ((do
                                                    let andx825 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure qmexpr)
                                                      Clj.jfield o "kind")
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andp826 ← Clj.asBool andx825
                                                    if andp826 then
                                                      (do
                                                        let andy827 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_819)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let andq828 ← Clj.asBool andy827
                                                        pure (Value.bool andq828))
                                                    else pure (Value.bool false)))
                                                  let condb830 ← Clj.asBool condv829
                                                  if condb830 then
                                                    Clj.externalV "Java throw at line None"
                                                  else
                                                    do
                                                      let a0 ← (pure qmexpr)
                                                      let a1 ← (do
                                                        let r ← (pure Value.nil)
                                                        pure Value.nil)
                                                      let a2 ← (pure (Value.long 0))
                                                      let a3 ← (pure (Value.long 0))
                                                      let a4 ← (pure Value.nil)
                                                      let a5 ← (pure tailPosition)
                                                      let a6 ← (pure args_819)
                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                            else
                                              do
                                                let a0 ← (do
                                                  let r ← (pure Value.nil)
                                                  pure Value.nil)
                                                let a1 ← (pure (Value.long 0))
                                                let a2 ← (pure (Value.long 0))
                                                let a3 ← (pure Value.nil)
                                                let a4 ← (pure fexpr)
                                                let a5 ← (pure args_819)
                                                let a6 ← (pure tailPosition)
                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                  else
                    do
                      let condv837 ← ((do
                        let andx807 ← (do
                        let x ← (pure fexpr)
                        let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                        pure (Value.bool b))
                        let andp808 ← Clj.asBool andx807
                        if andp808 then
                          (do
                            let andy809 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let andq810 ← Clj.asBool andy809
                            pure (Value.bool andq810))
                        else pure (Value.bool false)))
                      let condb838 ← Clj.asBool condv837
                      if condb838 then
                        do
                          let v ← (do
                            let o ← (pure fexpr)
                            Clj.jfield o "var")
                          do
                            let arglists ← (do
                              let a0 ← (pure Value.nil)
                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/arglistsKey")
                              Clj.getV a0 a1)
                            do
                              let arity ← (do
                                let a0 ← (do
                                  let r ← (pure form)
                                  Clj.nextV r)
                                Clj.javaCountV a0)
                              do
                                let mut s_839 := (← (do
                                  let a0 ← (pure arglists)
                                  Clj.seqV a0))
                                do
                                  let mut done4 := false
                                  while !done4 do
                                    do
                                      let condv845 ← (do
                                        let a0 ← (pure s_839)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb846 ← Clj.asBool condv845
                                      if condb846 then
                                        do
                                          let mut args_840 := (← (do
                                            let r ← (pure s_839)
                                            Clj.firstV r))
                                          do
                                            let condv841 ← (do
                                              let a0 ← (do
                                                let r ← (pure args_840)
                                                Clj.javaCountV r)
                                              let a1 ← (pure arity)
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb842 ← Clj.asBool condv841
                                            if condb842 then
                                              do
                                                let primc ← (pure Value.nil)
                                                do
                                                  let condv843 ← (do
                                                    let a0 ← (pure primc)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb844 ← Clj.asBool condv843
                                                  if condb844 then
                                                    do
                                                      let meta_ ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure Value.nil)
                                                          let a1 ← (pure Value.nil)
                                                          Clj.conjV a0 a1)
                                                        let a1 ← (pure Value.nil)
                                                        Clj.conjV a0 a1)
                                                      do
                                                        let _ ← (Clj.externalV "Java return inside loop")
                                                  else
                                                    do
                                                      let _ ← (Clj.externalV "Java break")
                                            else
                                              do
                                                s_839 := (← (do
                                                  let r ← (pure s_839)
                                                  Clj.nextV r))
                                                pure ()
                                      else
                                        done4 := true
                                do
                                  let condv835 ← ((do
                                    let andx815 ← ((do
                                    let andx811 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                    pure (Value.bool b))
                                    let andp812 ← Clj.asBool andx811
                                    if andp812 then
                                      (do
                                        let andy813 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure form)
                                      Clj.javaCountV a0)
                                    let a1 ← (pure (Value.long 2))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let andq814 ← Clj.asBool andy813
                                        pure (Value.bool andq814))
                                    else pure (Value.bool false)))
                                    let andp816 ← Clj.asBool andx815
                                    if andp816 then
                                      (do
                                        let andy817 ← (pure (Value.bool false))
                                        let andq818 ← Clj.asBool andy817
                                        pure (Value.bool andq818))
                                    else pure (Value.bool false)))
                                  let condb836 ← Clj.asBool condv835
                                  if condb836 then
                                    do
                                      let target ← (do
                                        let a0 ← (pure context)
                                        let a1 ← (do
                                          let a0 ← (pure form)
                                          Clj.secondV a0)
                                        Compiler_analyze_2 call [a0, a1])
                                      Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                                  else
                                    do
                                      let mut args_819 := (← (pure (Value.vec [])))
                                      do
                                        let mut s_820 := (← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.nextV r)
                                          Clj.seqV a0))
                                        do
                                          let mut done3 := false
                                          while !done3 do
                                            do
                                              let condv821 ← (do
                                                let a0 ← (pure s_820)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb822 ← Clj.asBool condv821
                                              if condb822 then
                                                do
                                                  args_819 := (← (do
                                                    let r ← (pure args_819)
                                                    let a0 ← (do
                                                      let a0 ← (pure context)
                                                      let a1 ← (do
                                                        let r ← (pure s_820)
                                                        Clj.firstV r)
                                                      Compiler_analyze_2 call [a0, a1])
                                                    Clj.conjV r a0))
                                                  do
                                                    s_820 := (← (do
                                                      let r ← (pure s_820)
                                                      Clj.nextV r))
                                                    pure ()
                                              else
                                                done3 := true
                                        do
                                          let condv831 ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                            pure (Value.bool b))
                                          let condb832 ← Clj.asBool condv831
                                          if condb832 then
                                            do
                                              let condv833 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure args_819)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 0))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let condb834 ← Clj.asBool condv833
                                              if condb834 then
                                                pure fexpr
                                              else
                                                Clj.externalV "Java throw at line None"
                                          else
                                            do
                                              let condv823 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                pure (Value.bool b))
                                              let condb824 ← Clj.asBool condv823
                                              if condb824 then
                                                do
                                                  let qmexpr ← (pure fexpr)
                                                  do
                                                    let condv829 ← ((do
                                                      let andx825 ← (do
                                                      let a0 ← (do
                                                        let o ← (pure qmexpr)
                                                        Clj.jfield o "kind")
                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let andp826 ← Clj.asBool andx825
                                                      if andp826 then
                                                        (do
                                                          let andy827 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_819)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andq828 ← Clj.asBool andy827
                                                          pure (Value.bool andq828))
                                                      else pure (Value.bool false)))
                                                    let condb830 ← Clj.asBool condv829
                                                    if condb830 then
                                                      Clj.externalV "Java throw at line None"
                                                    else
                                                      do
                                                        let a0 ← (pure qmexpr)
                                                        let a1 ← (do
                                                          let r ← (pure Value.nil)
                                                          pure Value.nil)
                                                        let a2 ← (pure (Value.long 0))
                                                        let a3 ← (pure (Value.long 0))
                                                        let a4 ← (pure Value.nil)
                                                        let a5 ← (pure tailPosition)
                                                        let a6 ← (pure args_819)
                                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                              else
                                                do
                                                  let a0 ← (do
                                                    let r ← (pure Value.nil)
                                                    pure Value.nil)
                                                  let a1 ← (pure (Value.long 0))
                                                  let a2 ← (pure (Value.long 0))
                                                  let a3 ← (pure Value.nil)
                                                  let a4 ← (pure fexpr)
                                                  let a5 ← (pure args_819)
                                                  let a6 ← (pure tailPosition)
                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                      else
                        do
                          let condv835 ← ((do
                            let andx815 ← ((do
                            let andx811 ← (do
                            let x ← (pure fexpr)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                            pure (Value.bool b))
                            let andp812 ← Clj.asBool andx811
                            if andp812 then
                              (do
                                let andy813 ← (do
                            let a0 ← (do
                              let a0 ← (pure form)
                              Clj.javaCountV a0)
                            let a1 ← (pure (Value.long 2))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                                let andq814 ← Clj.asBool andy813
                                pure (Value.bool andq814))
                            else pure (Value.bool false)))
                            let andp816 ← Clj.asBool andx815
                            if andp816 then
                              (do
                                let andy817 ← (pure (Value.bool false))
                                let andq818 ← Clj.asBool andy817
                                pure (Value.bool andq818))
                            else pure (Value.bool false)))
                          let condb836 ← Clj.asBool condv835
                          if condb836 then
                            do
                              let target ← (do
                                let a0 ← (pure context)
                                let a1 ← (do
                                  let a0 ← (pure form)
                                  Clj.secondV a0)
                                Compiler_analyze_2 call [a0, a1])
                              Clj.externalV "unmodeled new: clojure.lang.Compiler.KeywordInvokeExpr"
                          else
                            do
                              let mut args_819 := (← (pure (Value.vec [])))
                              do
                                let mut s_820 := (← (do
                                  let a0 ← (do
                                    let r ← (pure form)
                                    Clj.nextV r)
                                  Clj.seqV a0))
                                do
                                  let mut done3 := false
                                  while !done3 do
                                    do
                                      let condv821 ← (do
                                        let a0 ← (pure s_820)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb822 ← Clj.asBool condv821
                                      if condb822 then
                                        do
                                          args_819 := (← (do
                                            let r ← (pure args_819)
                                            let a0 ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (do
                                                let r ← (pure s_820)
                                                Clj.firstV r)
                                              Compiler_analyze_2 call [a0, a1])
                                            Clj.conjV r a0))
                                          do
                                            s_820 := (← (do
                                              let r ← (pure s_820)
                                              Clj.nextV r))
                                            pure ()
                                      else
                                        done3 := true
                                do
                                  let condv831 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                    pure (Value.bool b))
                                  let condb832 ← Clj.asBool condv831
                                  if condb832 then
                                    do
                                      let condv833 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure args_819)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 0))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                      let condb834 ← Clj.asBool condv833
                                      if condb834 then
                                        pure fexpr
                                      else
                                        Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let condv823 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                        pure (Value.bool b))
                                      let condb824 ← Clj.asBool condv823
                                      if condb824 then
                                        do
                                          let qmexpr ← (pure fexpr)
                                          do
                                            let condv829 ← ((do
                                              let andx825 ← (do
                                              let a0 ← (do
                                                let o ← (pure qmexpr)
                                                Clj.jfield o "kind")
                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andp826 ← Clj.asBool andx825
                                              if andp826 then
                                                (do
                                                  let andy827 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_819)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let andq828 ← Clj.asBool andy827
                                                  pure (Value.bool andq828))
                                              else pure (Value.bool false)))
                                            let condb830 ← Clj.asBool condv829
                                            if condb830 then
                                              Clj.externalV "Java throw at line None"
                                            else
                                              do
                                                let a0 ← (pure qmexpr)
                                                let a1 ← (do
                                                  let r ← (pure Value.nil)
                                                  pure Value.nil)
                                                let a2 ← (pure (Value.long 0))
                                                let a3 ← (pure (Value.long 0))
                                                let a4 ← (pure Value.nil)
                                                let a5 ← (pure tailPosition)
                                                let a6 ← (pure args_819)
                                                Clj.externalV "unmodeled static: clojure.lang.Compiler.InvokeExpr/toHostExpr"
                                      else
                                        do
                                          let a0 ← (do
                                            let r ← (pure Value.nil)
                                            pure Value.nil)
                                          let a1 ← (pure (Value.long 0))
                                          let a2 ← (pure (Value.long 0))
                                          let a3 ← (pure Value.nil)
                                          let a4 ← (pure fexpr)
                                          let a5 ← (pure args_819)
                                          let a6 ← (pure tailPosition)
                                          InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
  partial def InvokeExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.InvokeExpr/eval" args.length)
    else
      do
        let fn ← (do
          let r ← (Clj.jfield this "fexpr")
          call r "eval" [])
        do
          let mut argvs := (← (pure (Value.vec [])))
          do
            let mut i := (← (pure (Value.long 0)))
            do
              let mut done1 := false
              while !done1 do
                do
                  let condv867 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (Clj.jfield this "args")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb868 ← Clj.asBool condv867
                  if condb868 then
                    do
                      argvs := (← (do
                        let r ← (pure argvs)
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
              let r ← (pure fn)
              let a0 ← (do
                let a0 ← (do
                  let a0 ← (pure argvs)
                  pure a0)
                Clj.seqV a0)
              Clj.xInvokeAnalyzed r a0
  partial def FnExpr_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.FnExpr/parse" args.length)
    else
      let mut context := args.getD 0 Value.nil
      let mut form := args.getD 1 Value.nil
      let mut name := args.getD 2 Value.nil
      do
        let origForm ← (pure form)
        do
          let mut fn := (← (do
            let a0 ← (pure Value.nil)
            FnExpr_new call [a0]))
          do
            let condv3065 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "LETFN_EXPRESSION"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb3066 ← Clj.asBool condv3065
            if condb3066 then
              do
                do
                  let v ← (pure (Value.bool true))
                  fn := (← (Clj.jset fn "letfn" v))
                do
                  context := (← (pure (Value.kw "EXPRESSION")))
                  pure ()
            else
              pure ()
            do
              let retkey ← (pure (Value.kw "kw"))
              do
                let rettag ← (do
                  let a0 ← (pure Value.nil)
                  let a1 ← (pure retkey)
                  Clj.getV a0 a1)
                do
                  do
                    let v ← (pure form)
                    fn := (← (Clj.jset fn "src" v))
                  do
                    let enclosingMethod ← (Clj.ARun.getMethod)
                    do
                      do
                        let v ← (do
                          let a0 ← (pure enclosingMethod)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        fn := (← (Clj.jset fn "hasEnclosingMethod" v))
                      do
                        let condv4168 ← (do
                          let a0 ← (do
                            let r ← (do
                              let r ← (pure form)
                              Clj.firstV r)
                            pure Value.nil)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb4169 ← Clj.asBool condv4168
                        if condb4169 then
                          do
                            do
                              let v ← (do
                                let a0 ← (do
                                  let a0 ← (pure Value.nil)
                                  let a1 ← (pure (Value.kw "kw"))
                                  Clj.getV a0 a1)
                                pure (Value.bool (Clj.truthy a0)))
                              fn := (← (Clj.jset fn "onceOnly" v))
                            pure ()
                        else
                          pure ()
                        do
                          let basename ← (do
                            let a0 ← ((do
                              let condx4170 ← (do
                              let a0 ← (pure enclosingMethod)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let condp4171 ← Clj.asBool condx4170
                              if condp4171 then
                                do
                                  let o ← (do
                                    let o ← (pure enclosingMethod)
                                    Clj.jfield o "objx")
                                  Clj.jfield o "name"
                              else
                                do
                                  let a0 ← (do
                                    let r ← (do
                                      let o ← (Clj.ARun.getCurrentNS)
                                      Clj.jfield o "name")
                                    pure (Clj.symbolField r "name"))
                                  pure a0))
                            let a1 ← (pure (Value.str "$"))
                            let x := a0
                            let y := a1
                            let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                            let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                            Clj.strConcat xs ys)
                          do
                            let mut nm_4172 := (← (pure Value.nil))
                            do
                              let condv4719 ← (do
                                let x ← (do
                                  let a0 ← (pure form)
                                  Clj.secondV a0)
                                let b ← Clj.isInstance x "clojure.lang.Symbol"
                                pure (Value.bool b))
                              let condb4720 ← Clj.asBool condv4719
                              if condb4720 then
                                do
                                  nm_4172 := (← (do
                                    let a0 ← (pure form)
                                    Clj.secondV a0))
                                  do
                                    name := (← (do
                                      let a0 ← (do
                                        let a0 ← (do
                                          let r ← (pure nm_4172)
                                          pure (Clj.symbolField r "name"))
                                        let a1 ← (pure (Value.str "__"))
                                        let x := a0
                                        let y := a1
                                        let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                                        let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                                        Clj.strConcat xs ys)
                                      let a1 ← (pure (Value.long 0))
                                      let x := a0
                                      let y := a1
                                      let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                                      let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                                      Clj.strConcat xs ys))
                                    pure ()
                              else
                                do
                                  let condv4721 ← (do
                                    let a0 ← (pure name)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                  let condb4722 ← Clj.asBool condv4721
                                  if condb4722 then
                                    do
                                      name := (← (do
                                        let a0 ← (pure (Value.str "fn__"))
                                        let a1 ← (pure (Value.long 0))
                                        let x := a0
                                        let y := a1
                                        let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                                        let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                                        Clj.strConcat xs ys))
                                      pure ()
                                  else
                                    do
                                      let condv4723 ← (do
                                        let a0 ← (pure enclosingMethod)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb4724 ← Clj.asBool condv4723
                                      if condb4724 then
                                        do
                                          do
                                            let v ← (do
                                              let a0 ← (pure (Value.str "__"))
                                              let a1 ← (pure (Value.long 0))
                                              let x := a0
                                              let y := a1
                                              let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                                              let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                                              Clj.strConcat xs ys)
                                            name := (← (Clj.strConcat name v))
                                          pure ()
                                      else
                                        pure ()
                                      pure ()
                                  pure ()
                              do
                                let simpleName ← (do
                                  let r ← (do
                                    let a0 ← (pure name)
                                    pure a0)
                                  let a0 ← (pure (Value.str "."))
                                  let a1 ← (pure (Value.str "_DOT_"))
                                  Clj.strReplaceV r a0 a1)
                                do
                                  do
                                    let v ← (do
                                      let a0 ← (pure basename)
                                      let a1 ← (pure simpleName)
                                      let x := a0
                                      let y := a1
                                      let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                                      let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                                      Clj.strConcat xs ys)
                                    fn := (← (Clj.jset fn "name" v))
                                  do
                                    do
                                      let v ← (do
                                        let r ← (do
                                          let o ← (pure fn)
                                          Clj.jfield o "name")
                                        let a0 ← (pure (Value.long 46))
                                        let a1 ← (pure (Value.long 47))
                                        Clj.strReplaceV r a0 a1)
                                      fn := (← (Clj.jset fn "internalName" v))
                                    do
                                      do
                                        let v ← (pure Value.nil)
                                        fn := (← (Clj.jset fn "objtype" v))
                                      do
                                        let prims ← (pure (Value.vec []))
                                        do
                                          let _ ← (do
                                            let a0 ← (do
                                              let a0 ← (pure Value.nil)
                                              let a1 ← (pure (Value.vec []))
                                              let a2 ← (pure Value.nil)
                                              let a3 ← (pure (Value.mapv []))
                                              let a4 ← (pure Value.nil)
                                              let a5 ← (pure (Value.mapv []))
                                              let a6 ← (pure Value.nil)
                                              let a7 ← (pure (Value.mapv []))
                                              let a8 ← (pure Value.nil)
                                              let a9 ← (pure (Value.vec []))
                                              let a10 ← (pure Value.nil)
                                              let a11 ← (pure (Value.vec []))
                                              let a12 ← (pure Value.nil)
                                              let a13 ← (pure Value.nil)
                                              pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5), (a6, a7), (a8, a9), (a10, a11), (a12, a13)]))
                                            Clj.ARun.pushBindingsV a0)
                                          do
                                            let condv4997 ← (do
                                              let a0 ← (pure nm_4172)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb4998 ← Clj.asBool condv4997
                                            if condb4998 then
                                              do
                                                do
                                                  let v ← (do
                                                    let r ← (pure nm_4172)
                                                    pure (Clj.symbolField r "name"))
                                                  fn := (← (Clj.jset fn "thisName" v))
                                                do
                                                  form := (← (do
                                                    let a0 ← (pure (Value.sym "fn*"))
                                                    let a1 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure form)
                                                        Clj.nextV a0)
                                                      Clj.nextV a0)
                                                    Clj.consV a0 a1))
                                                  pure ()
                                            else
                                              pure ()
                                            do
                                              let condv5134 ← (do
                                                let x ← (do
                                                  let a0 ← (pure form)
                                                  Clj.secondV a0)
                                                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                pure (Value.bool b))
                                              let condb5135 ← Clj.asBool condv5134
                                              if condb5135 then
                                                do
                                                  form := (← (do
                                                    let a0 ← (pure (Value.sym "fn*"))
                                                    let a1 ← (do
                                                      let a0 ← (pure form)
                                                      Clj.nextV a0)
                                                    Clj.listV [a0, a1]))
                                                  pure ()
                                              else
                                                pure ()
                                              do
                                                do
                                                  let v ← (pure (Value.long 0))
                                                  fn := (← (Clj.jset fn "line" v))
                                                do
                                                  do
                                                    let v ← (pure (Value.long 0))
                                                    fn := (← (Clj.jset fn "column" v))
                                                  do
                                                    let mut methodArray_5136 := (← (do
                                                      let n ← (do
                                                        let a0 ← (pure (Value.long 20))
                                                        let a1 ← (pure (Value.long 1))
                                                        Clj.intAdd a0 a1)
                                                      let i ← Clj.asLong n
                                                      pure (Clj.jarrayNew i.toNat)))
                                                    do
                                                      let mut variadicMethod_5137 := (← (pure Value.nil))
                                                      do
                                                        let mut usesThis_5138 := (← (pure (Value.bool false)))
                                                        do
                                                          let mut s_5139 := (← (do
                                                            let a0 ← (pure form)
                                                            Clj.nextV a0))
                                                          do
                                                            let mut done218 := false
                                                            while !done218 do
                                                              do
                                                                let condv5158 ← (do
                                                                  let a0 ← (pure s_5139)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb5159 ← Clj.asBool condv5158
                                                                if condb5159 then
                                                                  do
                                                                    let f ← (do
                                                                      let a0 ← (pure fn)
                                                                      let a1 ← (do
                                                                        let a0 ← (pure s_5139)
                                                                        Clj.firstV a0)
                                                                      let a2 ← (pure rettag)
                                                                      FnMethod_parse call [a0, a1, a2])
                                                                    do
                                                                      let condv5148 ← (do
                                                                        let o ← (pure f)
                                                                        Clj.jfield o "usesThis")
                                                                      let condb5149 ← Clj.asBool condv5148
                                                                      if condb5149 then
                                                                        do
                                                                          usesThis_5138 := (← (pure (Value.bool true)))
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let condv5152 ← (do
                                                                          let r ← (pure f)
                                                                          let p ← Clj.jfield r "restParm"
                                                                          pure (Value.bool (!Clj.identicalV p Value.nil)))
                                                                        let condb5153 ← Clj.asBool condv5152
                                                                        if condb5153 then
                                                                          do
                                                                            let condv5154 ← (do
                                                                              let a0 ← (pure variadicMethod_5137)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb5155 ← Clj.asBool condv5154
                                                                            if condb5155 then
                                                                              do
                                                                                variadicMethod_5137 := (← (pure f))
                                                                                do
                                                                                  let condv5150 ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "prim")
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let condb5151 ← Clj.asBool condv5150
                                                                                  if condb5151 then
                                                                                    do
                                                                                      let _ ← (do
                                                                                        let r ← (pure prims)
                                                                                        let a0 ← (do
                                                                                          let o ← (pure f)
                                                                                          Clj.jfield o "prim")
                                                                                        Clj.conjV r a0)
                                                                                      pure ()
                                                                                  else
                                                                                    pure ()
                                                                                  do
                                                                                    s_5139 := (← (do
                                                                                      let a0 ← (pure s_5139)
                                                                                      Clj.nextV a0))
                                                                                    pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                        else
                                                                          do
                                                                            let condv5156 ← (do
                                                                              let a0 ← (do
                                                                                let a ← (pure methodArray_5136)
                                                                                let i ← (do
                                                                                  let r ← (do
                                                                                    let o ← (pure f)
                                                                                    Clj.jfield o "reqParms")
                                                                                  Clj.javaCountV r)
                                                                                Clj.jarrayGet a i)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb5157 ← Clj.asBool condv5156
                                                                            if condb5157 then
                                                                              do
                                                                                methodArray_5136 := (← (do
                                                                                  let a ← (pure methodArray_5136)
                                                                                  let i ← (do
                                                                                    let r ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "reqParms")
                                                                                    Clj.javaCountV r)
                                                                                  let v ← (pure f)
                                                                                  Clj.jarraySet a i v))
                                                                                do
                                                                                  let condv5150 ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "prim")
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let condb5151 ← Clj.asBool condv5150
                                                                                  if condb5151 then
                                                                                    do
                                                                                      let _ ← (do
                                                                                        let r ← (pure prims)
                                                                                        let a0 ← (do
                                                                                          let o ← (pure f)
                                                                                          Clj.jfield o "prim")
                                                                                        Clj.conjV r a0)
                                                                                      pure ()
                                                                                  else
                                                                                    pure ()
                                                                                  do
                                                                                    s_5139 := (← (do
                                                                                      let a0 ← (pure s_5139)
                                                                                      Clj.nextV a0))
                                                                                    pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  done218 := true
                                                          do
                                                            let condv5264 ← (do
                                                              let a0 ← (pure variadicMethod_5137)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb5265 ← Clj.asBool condv5264
                                                            if condb5265 then
                                                              do
                                                                let mut i_5266 := (← (do
                                                                  let a0 ← (do
                                                                    let r ← (do
                                                                      let o ← (pure variadicMethod_5137)
                                                                      Clj.jfield o "reqParms")
                                                                    Clj.javaCountV r)
                                                                  let a1 ← (pure (Value.long 1))
                                                                  Clj.intAdd a0 a1))
                                                                do
                                                                  let mut done224 := false
                                                                  while !done224 do
                                                                    do
                                                                      let condv5269 ← (do
                                                                        let a0 ← (pure i_5266)
                                                                        let a1 ← (pure (Value.long 20))
                                                                        Clj.lte a0 a1)
                                                                      let condb5270 ← Clj.asBool condv5269
                                                                      if condb5270 then
                                                                        do
                                                                          let condv5267 ← (do
                                                                            let a0 ← (do
                                                                              let a ← (pure methodArray_5136)
                                                                              let i ← (pure i_5266)
                                                                              Clj.jarrayGet a i)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let condb5268 ← Clj.asBool condv5267
                                                                          if condb5268 then
                                                                            do
                                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                                          else
                                                                            do
                                                                              i_5266 := (← (Clj.intAdd i_5266 (Value.long 1)))
                                                                              pure ()
                                                                      else
                                                                        done224 := true
                                                                do
                                                                  do
                                                                    let v ← ((do
                                                                      let andx5164 ← ((do
                                                                      let andx5160 ← (do
                                                                      let x ← (do
                                                                        let o ← (pure fn)
                                                                        Clj.jfield o "hasEnclosingMethod")
                                                                      let b ← Clj.asBool x
                                                                      pure (Value.bool (!b)))
                                                                      let andp5161 ← Clj.asBool andx5160
                                                                      if andp5161 then
                                                                        (do
                                                                          let andy5162 ← (do
                                                                      let a0 ← (do
                                                                        let r ← (do
                                                                          let o ← (pure fn)
                                                                          Clj.jfield o "closes")
                                                                        Clj.javaCountV r)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andq5163 ← Clj.asBool andy5162
                                                                          pure (Value.bool andq5163))
                                                                      else pure (Value.bool false)))
                                                                      let andp5165 ← Clj.asBool andx5164
                                                                      if andp5165 then
                                                                        (do
                                                                          let andy5166 ← (do
                                                                      let x ← (pure usesThis_5138)
                                                                      let b ← Clj.asBool x
                                                                      pure (Value.bool (!b)))
                                                                          let andq5167 ← Clj.asBool andy5166
                                                                          pure (Value.bool andq5167))
                                                                      else pure (Value.bool false)))
                                                                    fn := (← (Clj.jset fn "canBeDirect" v))
                                                                  do
                                                                    let mut methods_5168 := (← (pure Value.nil))
                                                                    do
                                                                      let mut i_5169 := (← (pure (Value.long 0)))
                                                                      do
                                                                        let mut done219 := false
                                                                        while !done219 do
                                                                          do
                                                                            let condv5172 ← (do
                                                                              let a0 ← (pure i_5169)
                                                                              let a1 ← (do
                                                                                let o ← (pure methodArray_5136)
                                                                                Clj.jarrayLength o)
                                                                              Clj.lt a0 a1)
                                                                            let condb5173 ← Clj.asBool condv5172
                                                                            if condb5173 then
                                                                              do
                                                                                let condv5170 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (pure methodArray_5136)
                                                                                    let i ← (pure i_5169)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let condb5171 ← Clj.asBool condv5170
                                                                                if condb5171 then
                                                                                  do
                                                                                    methods_5168 := (← (do
                                                                                      let a0 ← (pure methods_5168)
                                                                                      let a1 ← (do
                                                                                        let a ← (pure methodArray_5136)
                                                                                        let i ← (pure i_5169)
                                                                                        Clj.jarrayGet a i)
                                                                                      Clj.conjV a0 a1))
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                                                                do
                                                                                  i_5169 := (← (Clj.intAdd i_5169 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              done219 := true
                                                                      do
                                                                        let condv5218 ← (do
                                                                          let a0 ← (pure variadicMethod_5137)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb5219 ← Clj.asBool condv5218
                                                                        if condb5219 then
                                                                          do
                                                                            methods_5168 := (← (do
                                                                              let a0 ← (pure methods_5168)
                                                                              let a1 ← (pure variadicMethod_5137)
                                                                              Clj.conjV a0 a1))
                                                                            pure ()
                                                                        else
                                                                          pure ()
                                                                        do
                                                                          let condv5239 ← (do
                                                                            let o ← (pure fn)
                                                                            Clj.jfield o "canBeDirect")
                                                                          let condb5240 ← Clj.asBool condv5239
                                                                          if condb5240 then
                                                                            do
                                                                              do
                                                                                let srcv ← (pure methods_5168)
                                                                                let xs223 ← Clj.seqList srcv
                                                                                let mut idx223 := 0
                                                                                while idx223 < xs223.length do
                                                                                  do
                                                                                    let fm := xs223.getD idx223 Value.nil
                                                                                    do
                                                                                      let condv5241 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure fm)
                                                                                          Clj.jfield o "locals")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                      let condb5242 ← Clj.asBool condv5241
                                                                                      if condb5242 then
                                                                                        do
                                                                                          do
                                                                                            let srcv ← (do
                                                                                              let a0 ← (do
                                                                                                let o ← (pure fm)
                                                                                                Clj.jfield o "locals")
                                                                                              Clj.externalV "unmodeled static: clojure.lang.RT/keys")
                                                                                            let xs222 ← Clj.seqList srcv
                                                                                            let mut idx222 := 0
                                                                                            while idx222 < xs222.length do
                                                                                              do
                                                                                                let mut lb := xs222.getD idx222 Value.nil
                                                                                                do
                                                                                                  let condv5243 ← (do
                                                                                                    let o ← (pure lb)
                                                                                                    Clj.jfield o "isArg")
                                                                                                  let condb5244 ← Clj.asBool condv5243
                                                                                                  if condb5244 then
                                                                                                    do
                                                                                                      do
                                                                                                        let v ← (pure (Value.long 1))
                                                                                                        lb := (← (Clj.jset lb "idx" v))
                                                                                                      pure ()
                                                                                                  else
                                                                                                    pure ()
                                                                                                  pure ()
                                                                                                idx222 := idx222 + 1
                                                                                          pure ()
                                                                                      else
                                                                                        pure ()
                                                                                      pure ()
                                                                                    idx223 := idx223 + 1
                                                                              pure ()
                                                                          else
                                                                            pure ()
                                                                          do
                                                                            do
                                                                              let v ← (pure methods_5168)
                                                                              fn := (← (Clj.jset fn "methods" v))
                                                                            do
                                                                              do
                                                                                let v ← (pure variadicMethod_5137)
                                                                                fn := (← (Clj.jset fn "variadicMethod" v))
                                                                              do
                                                                                do
                                                                                  let v ← (do
                                                                                    let r ← (pure Value.nil)
                                                                                    pure Value.nil)
                                                                                  fn := (← (Clj.jset fn "keywords" v))
                                                                                do
                                                                                  do
                                                                                    let v ← (do
                                                                                      let r ← (pure Value.nil)
                                                                                      pure Value.nil)
                                                                                    fn := (← (Clj.jset fn "vars" v))
                                                                                  do
                                                                                    do
                                                                                      let v ← (do
                                                                                        let r ← (pure Value.nil)
                                                                                        pure Value.nil)
                                                                                      fn := (← (Clj.jset fn "constants" v))
                                                                                    do
                                                                                      do
                                                                                        let v ← (do
                                                                                          let r ← (pure Value.nil)
                                                                                          pure Value.nil)
                                                                                        fn := (← (Clj.jset fn "keywordCallsites" v))
                                                                                      do
                                                                                        do
                                                                                          let v ← (do
                                                                                            let r ← (pure Value.nil)
                                                                                            pure Value.nil)
                                                                                          fn := (← (Clj.jset fn "protocolCallsites" v))
                                                                                        do
                                                                                          do
                                                                                            let v ← (pure (Value.long 0))
                                                                                            fn := (← (Clj.jset fn "constantsID" v))
                                                                                          do
                                                                                            do
                                                                                              let v ← (do
                                                                                                let a0 ← (do
                                                                                                  let r ← (pure prims)
                                                                                                  Clj.javaCountV r)
                                                                                                let a1 ← (pure (Value.long 0))
                                                                                                Clj.gt a0 a1)
                                                                                              fn := (← (Clj.jset fn "hasPrimSigs" v))
                                                                                            do
                                                                                              let mut fmeta_5245 := (← (pure Value.nil))
                                                                                              do
                                                                                                let condv5254 ← (do
                                                                                                  let a0 ← (pure fmeta_5245)
                                                                                                  let a1 ← (pure Value.nil)
                                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                                let condb5255 ← Clj.asBool condv5254
                                                                                                if condb5255 then
                                                                                                  do
                                                                                                    fmeta_5245 := (← (do
                                                                                                      let r ← (do
                                                                                                        let r ← (do
                                                                                                          let r ← (do
                                                                                                            let r ← (pure fmeta_5245)
                                                                                                            let a0 ← (pure (Value.kw "line"))
                                                                                                            call r "without" [a0])
                                                                                                          let a0 ← (pure (Value.kw "column"))
                                                                                                          call r "without" [a0])
                                                                                                        let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/FILE_KEY")
                                                                                                        call r "without" [a0])
                                                                                                      let a0 ← (pure retkey)
                                                                                                      call r "without" [a0]))
                                                                                                    pure ()
                                                                                                else
                                                                                                  pure ()
                                                                                                do
                                                                                                  do
                                                                                                    let v ← (do
                                                                                                      let a0 ← (do
                                                                                                        let a0 ← (pure fmeta_5245)
                                                                                                        Clj.javaCountV a0)
                                                                                                      let a1 ← (pure (Value.long 0))
                                                                                                      Clj.gt a0 a1)
                                                                                                    fn := (← (Clj.jset fn "hasMeta" v))
                                                                                                  do
                                                                                                    let _ ← (do
                                                                                                      let r ← (pure fn)
                                                                                                      pure r)
                                                                                                    do
                                                                                                      let _ ← (do
                                                                                                        let r ← (pure fn)
                                                                                                        pure r)
                                                                                                      do
                                                                                                        let condv5260 ← (do
                                                                                                          let o ← (pure fn)
                                                                                                          Clj.jfield o "hasMeta")
                                                                                                        let condb5261 ← Clj.asBool condv5260
                                                                                                        if condb5261 then
                                                                                                          do
                                                                                                            let a0 ← (pure fn)
                                                                                                            let a1 ← (do
                                                                                                              let a0 ← ((do
                                                                                                                let condx5262 ← (do
                                                                                                                let a0 ← (pure context)
                                                                                                                let a1 ← (pure (Value.kw "EVAL"))
                                                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                                let condp5263 ← Clj.asBool condx5262
                                                                                                                if condp5263 then
                                                                                                                  pure context
                                                                                                                else
                                                                                                                  pure (Value.kw "EXPRESSION")))
                                                                                                              let a1 ← (pure fmeta_5245)
                                                                                                              MapExpr_parse call [a0, a1])
                                                                                                            MetaExpr_new call [a0, a1]
                                                                                                        else
                                                                                                          pure fn
                                                            else
                                                              do
                                                                do
                                                                  let v ← ((do
                                                                    let andx5164 ← ((do
                                                                    let andx5160 ← (do
                                                                    let x ← (do
                                                                      let o ← (pure fn)
                                                                      Clj.jfield o "hasEnclosingMethod")
                                                                    let b ← Clj.asBool x
                                                                    pure (Value.bool (!b)))
                                                                    let andp5161 ← Clj.asBool andx5160
                                                                    if andp5161 then
                                                                      (do
                                                                        let andy5162 ← (do
                                                                    let a0 ← (do
                                                                      let r ← (do
                                                                        let o ← (pure fn)
                                                                        Clj.jfield o "closes")
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andq5163 ← Clj.asBool andy5162
                                                                        pure (Value.bool andq5163))
                                                                    else pure (Value.bool false)))
                                                                    let andp5165 ← Clj.asBool andx5164
                                                                    if andp5165 then
                                                                      (do
                                                                        let andy5166 ← (do
                                                                    let x ← (pure usesThis_5138)
                                                                    let b ← Clj.asBool x
                                                                    pure (Value.bool (!b)))
                                                                        let andq5167 ← Clj.asBool andy5166
                                                                        pure (Value.bool andq5167))
                                                                    else pure (Value.bool false)))
                                                                  fn := (← (Clj.jset fn "canBeDirect" v))
                                                                do
                                                                  let mut methods_5168 := (← (pure Value.nil))
                                                                  do
                                                                    let mut i_5169 := (← (pure (Value.long 0)))
                                                                    do
                                                                      let mut done219 := false
                                                                      while !done219 do
                                                                        do
                                                                          let condv5172 ← (do
                                                                            let a0 ← (pure i_5169)
                                                                            let a1 ← (do
                                                                              let o ← (pure methodArray_5136)
                                                                              Clj.jarrayLength o)
                                                                            Clj.lt a0 a1)
                                                                          let condb5173 ← Clj.asBool condv5172
                                                                          if condb5173 then
                                                                            do
                                                                              let condv5170 ← (do
                                                                                let a0 ← (do
                                                                                  let a ← (pure methodArray_5136)
                                                                                  let i ← (pure i_5169)
                                                                                  Clj.jarrayGet a i)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let condb5171 ← Clj.asBool condv5170
                                                                              if condb5171 then
                                                                                do
                                                                                  methods_5168 := (← (do
                                                                                    let a0 ← (pure methods_5168)
                                                                                    let a1 ← (do
                                                                                      let a ← (pure methodArray_5136)
                                                                                      let i ← (pure i_5169)
                                                                                      Clj.jarrayGet a i)
                                                                                    Clj.conjV a0 a1))
                                                                                  pure ()
                                                                              else
                                                                                pure ()
                                                                              do
                                                                                i_5169 := (← (Clj.intAdd i_5169 (Value.long 1)))
                                                                                pure ()
                                                                          else
                                                                            done219 := true
                                                                    do
                                                                      let condv5218 ← (do
                                                                        let a0 ← (pure variadicMethod_5137)
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let condb5219 ← Clj.asBool condv5218
                                                                      if condb5219 then
                                                                        do
                                                                          methods_5168 := (← (do
                                                                            let a0 ← (pure methods_5168)
                                                                            let a1 ← (pure variadicMethod_5137)
                                                                            Clj.conjV a0 a1))
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let condv5239 ← (do
                                                                          let o ← (pure fn)
                                                                          Clj.jfield o "canBeDirect")
                                                                        let condb5240 ← Clj.asBool condv5239
                                                                        if condb5240 then
                                                                          do
                                                                            do
                                                                              let srcv ← (pure methods_5168)
                                                                              let xs223 ← Clj.seqList srcv
                                                                              let mut idx223 := 0
                                                                              while idx223 < xs223.length do
                                                                                do
                                                                                  let fm := xs223.getD idx223 Value.nil
                                                                                  do
                                                                                    let condv5241 ← (do
                                                                                      let a0 ← (do
                                                                                        let o ← (pure fm)
                                                                                        Clj.jfield o "locals")
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb5242 ← Clj.asBool condv5241
                                                                                    if condb5242 then
                                                                                      do
                                                                                        do
                                                                                          let srcv ← (do
                                                                                            let a0 ← (do
                                                                                              let o ← (pure fm)
                                                                                              Clj.jfield o "locals")
                                                                                            Clj.externalV "unmodeled static: clojure.lang.RT/keys")
                                                                                          let xs222 ← Clj.seqList srcv
                                                                                          let mut idx222 := 0
                                                                                          while idx222 < xs222.length do
                                                                                            do
                                                                                              let mut lb := xs222.getD idx222 Value.nil
                                                                                              do
                                                                                                let condv5243 ← (do
                                                                                                  let o ← (pure lb)
                                                                                                  Clj.jfield o "isArg")
                                                                                                let condb5244 ← Clj.asBool condv5243
                                                                                                if condb5244 then
                                                                                                  do
                                                                                                    do
                                                                                                      let v ← (pure (Value.long 1))
                                                                                                      lb := (← (Clj.jset lb "idx" v))
                                                                                                    pure ()
                                                                                                else
                                                                                                  pure ()
                                                                                                pure ()
                                                                                              idx222 := idx222 + 1
                                                                                        pure ()
                                                                                    else
                                                                                      pure ()
                                                                                    pure ()
                                                                                  idx223 := idx223 + 1
                                                                            pure ()
                                                                        else
                                                                          pure ()
                                                                        do
                                                                          do
                                                                            let v ← (pure methods_5168)
                                                                            fn := (← (Clj.jset fn "methods" v))
                                                                          do
                                                                            do
                                                                              let v ← (pure variadicMethod_5137)
                                                                              fn := (← (Clj.jset fn "variadicMethod" v))
                                                                            do
                                                                              do
                                                                                let v ← (do
                                                                                  let r ← (pure Value.nil)
                                                                                  pure Value.nil)
                                                                                fn := (← (Clj.jset fn "keywords" v))
                                                                              do
                                                                                do
                                                                                  let v ← (do
                                                                                    let r ← (pure Value.nil)
                                                                                    pure Value.nil)
                                                                                  fn := (← (Clj.jset fn "vars" v))
                                                                                do
                                                                                  do
                                                                                    let v ← (do
                                                                                      let r ← (pure Value.nil)
                                                                                      pure Value.nil)
                                                                                    fn := (← (Clj.jset fn "constants" v))
                                                                                  do
                                                                                    do
                                                                                      let v ← (do
                                                                                        let r ← (pure Value.nil)
                                                                                        pure Value.nil)
                                                                                      fn := (← (Clj.jset fn "keywordCallsites" v))
                                                                                    do
                                                                                      do
                                                                                        let v ← (do
                                                                                          let r ← (pure Value.nil)
                                                                                          pure Value.nil)
                                                                                        fn := (← (Clj.jset fn "protocolCallsites" v))
                                                                                      do
                                                                                        do
                                                                                          let v ← (pure (Value.long 0))
                                                                                          fn := (← (Clj.jset fn "constantsID" v))
                                                                                        do
                                                                                          do
                                                                                            let v ← (do
                                                                                              let a0 ← (do
                                                                                                let r ← (pure prims)
                                                                                                Clj.javaCountV r)
                                                                                              let a1 ← (pure (Value.long 0))
                                                                                              Clj.gt a0 a1)
                                                                                            fn := (← (Clj.jset fn "hasPrimSigs" v))
                                                                                          do
                                                                                            let mut fmeta_5245 := (← (pure Value.nil))
                                                                                            do
                                                                                              let condv5254 ← (do
                                                                                                let a0 ← (pure fmeta_5245)
                                                                                                let a1 ← (pure Value.nil)
                                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                              let condb5255 ← Clj.asBool condv5254
                                                                                              if condb5255 then
                                                                                                do
                                                                                                  fmeta_5245 := (← (do
                                                                                                    let r ← (do
                                                                                                      let r ← (do
                                                                                                        let r ← (do
                                                                                                          let r ← (pure fmeta_5245)
                                                                                                          let a0 ← (pure (Value.kw "line"))
                                                                                                          call r "without" [a0])
                                                                                                        let a0 ← (pure (Value.kw "column"))
                                                                                                        call r "without" [a0])
                                                                                                      let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/FILE_KEY")
                                                                                                      call r "without" [a0])
                                                                                                    let a0 ← (pure retkey)
                                                                                                    call r "without" [a0]))
                                                                                                  pure ()
                                                                                              else
                                                                                                pure ()
                                                                                              do
                                                                                                do
                                                                                                  let v ← (do
                                                                                                    let a0 ← (do
                                                                                                      let a0 ← (pure fmeta_5245)
                                                                                                      Clj.javaCountV a0)
                                                                                                    let a1 ← (pure (Value.long 0))
                                                                                                    Clj.gt a0 a1)
                                                                                                  fn := (← (Clj.jset fn "hasMeta" v))
                                                                                                do
                                                                                                  let _ ← (do
                                                                                                    let r ← (pure fn)
                                                                                                    pure r)
                                                                                                  do
                                                                                                    let _ ← (do
                                                                                                      let r ← (pure fn)
                                                                                                      pure r)
                                                                                                    do
                                                                                                      let condv5260 ← (do
                                                                                                        let o ← (pure fn)
                                                                                                        Clj.jfield o "hasMeta")
                                                                                                      let condb5261 ← Clj.asBool condv5260
                                                                                                      if condb5261 then
                                                                                                        do
                                                                                                          let a0 ← (pure fn)
                                                                                                          let a1 ← (do
                                                                                                            let a0 ← ((do
                                                                                                              let condx5262 ← (do
                                                                                                              let a0 ← (pure context)
                                                                                                              let a1 ← (pure (Value.kw "EVAL"))
                                                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                              let condp5263 ← Clj.asBool condx5262
                                                                                                              if condp5263 then
                                                                                                                pure context
                                                                                                              else
                                                                                                                pure (Value.kw "EXPRESSION")))
                                                                                                            let a1 ← (pure fmeta_5245)
                                                                                                            MapExpr_parse call [a0, a1])
                                                                                                          MetaExpr_new call [a0, a1]
                                                                                                      else
                                                                                                        pure fn
  partial def FnMethod_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.FnMethod/parse" args.length)
    else
      let objx := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      let mut rettag := args.getD 2 Value.nil
      do
        let parms ← (do
          let a0 ← (pure form)
          Clj.firstV a0)
        do
          let body ← (do
            let a0 ← (pure form)
            Clj.nextV a0)
          do
            let mut method := (← (do
              let a0 ← (pure objx)
              let a1 ← (Clj.ARun.getMethod)
              FnMethod_new call [a0, a1]))
            do
              do
                let v ← (pure (Value.long 0))
                method := (← (Clj.jset method "line" v))
              do
                do
                  let v ← (pure (Value.long 0))
                  method := (← (Clj.jset method "column" v))
                do
                  let pnode ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                  do
                    do
                      let v ← (pure pnode)
                      method := (← (Clj.jset method "clearRoot" v))
                    do
                      let _ ← (do
                        let a0 ← (do
                          let a0 ← (pure (Value.kw "METHOD"))
                          let a1 ← (pure method)
                          let a2 ← (pure (Value.kw "LOCAL_ENV"))
                          let a3 ← (Clj.ARun.getLocalEnv)
                          let a4 ← (pure (Value.kw "LOOP_LOCALS"))
                          let a5 ← (pure Value.nil)
                          let a6 ← (pure (Value.kw "NEXT_LOCAL_NUM"))
                          let a7 ← (pure (Value.long 0))
                          let a8 ← (pure (Value.kw "CLEAR_PATH"))
                          let a9 ← (pure pnode)
                          let a10 ← (pure (Value.kw "CLEAR_ROOT"))
                          let a11 ← (pure pnode)
                          let a12 ← (pure (Value.kw "CLEAR_SITES"))
                          let a13 ← (pure (Value.mapv []))
                          let a14 ← (pure (Value.kw "METHOD_RETURN_CONTEXT"))
                          let a15 ← (pure (Value.bool true))
                          pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5), (a6, a7), (a8, a9), (a10, a11), (a12, a13), (a14, a15)]))
                        Clj.ARun.pushBindingsV a0)
                      do
                        do
                          let v ← (pure Value.nil)
                          method := (← (Clj.jset method "prim" v))
                        do
                          let condv6425 ← (do
                            let a0 ← (do
                              let o ← (pure method)
                              Clj.jfield o "prim")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb6426 ← Clj.asBool condv6425
                          if condb6426 then
                            do
                              do
                                let v ← (do
                                  let r ← (do
                                    let o ← (pure method)
                                    Clj.jfield o "prim")
                                  let a0 ← (pure (Value.long 46))
                                  let a1 ← (pure (Value.long 47))
                                  Clj.strReplaceV r a0 a1)
                                method := (← (Clj.jset method "prim" v))
                              pure ()
                          else
                            pure ()
                          do
                            let condv7005 ← (do
                              let x ← (pure rettag)
                              let b ← Clj.isInstance x "java.lang.String"
                              pure (Value.bool b))
                            let condb7006 ← Clj.asBool condv7005
                            if condb7006 then
                              do
                                rettag := (← (do
                                  let a0 ← (pure Value.nil)
                                  let a1 ← (pure rettag)
                                  Clj.externalV "unmodeled static: clojure.lang.Symbol/intern"))
                                pure ()
                            else
                              pure ()
                            do
                              let condv7295 ← (do
                                let x ← (do
                                  let x ← (pure rettag)
                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                  pure (Value.bool b))
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb7296 ← Clj.asBool condv7295
                              if condb7296 then
                                do
                                  rettag := (← (pure Value.nil))
                                  pure ()
                              else
                                pure ()
                              do
                                let condv7437 ← (do
                                  let a0 ← (pure rettag)
                                  let a1 ← (pure Value.nil)
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let condb7438 ← Clj.asBool condv7437
                                if condb7438 then
                                  do
                                    let retstr ← (do
                                      let r ← (pure rettag)
                                      pure (Clj.symbolField r "name"))
                                    do
                                      let condv7443 ← (do
                                        let x ← ((do
                                          let andx7439 ← (do
                                          let r ← (pure retstr)
                                          let a0 ← (pure (Value.str "long"))
                                          Clj.equivV r a0)
                                          let andp7440 ← Clj.asBool andx7439
                                          if andp7440 then
                                            pure (Value.bool true)
                                          else
                                            (do
                                              let andy7441 ← (do
                                          let r ← (pure retstr)
                                          let a0 ← (pure (Value.str "double"))
                                          Clj.equivV r a0)
                                              let andq7442 ← Clj.asBool andy7441
                                              pure (Value.bool andq7442))))
                                        let b ← Clj.asBool x
                                        pure (Value.bool (!b)))
                                      let condb7444 ← Clj.asBool condv7443
                                      if condb7444 then
                                        do
                                          rettag := (← (pure Value.nil))
                                          pure ()
                                      else
                                        pure ()
                                      pure ()
                                else
                                  pure ()
                                do
                                  do
                                    let v ← (pure Value.nil)
                                    method := (← (Clj.jset method "retClass" v))
                                  do
                                    let condv7577 ← (pure (Value.bool false))
                                    let condb7578 ← Clj.asBool condv7577
                                    if condb7578 then
                                      do
                                        let condv7583 ← (do
                                          let x ← ((do
                                            let andx7579 ← (do
                                            let a0 ← (do
                                              let o ← (pure method)
                                              Clj.jfield o "retClass")
                                            let a1 ← (pure (Value.str "double"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andp7580 ← Clj.asBool andx7579
                                            if andp7580 then
                                              pure (Value.bool true)
                                            else
                                              (do
                                                let andy7581 ← (do
                                            let a0 ← (do
                                              let o ← (pure method)
                                              Clj.jfield o "retClass")
                                            let a1 ← (pure (Value.str "long"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let andq7582 ← Clj.asBool andy7581
                                                pure (Value.bool andq7582))))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                        let condb7584 ← Clj.asBool condv7583
                                        if condb7584 then
                                          Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv7510 ← (do
                                              let a0 ← (do
                                                let o ← (pure objx)
                                                Clj.jfield o "thisName")
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb7511 ← Clj.asBool condv7510
                                            if condb7511 then
                                              do
                                                let _ ← (do
                                                  let a0 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure objx)
                                                      Clj.jfield o "thisName")
                                                    Clj.externalV "unmodeled static: clojure.lang.Symbol/intern")
                                                  let a1 ← (pure Value.nil)
                                                  let a2 ← (pure Value.nil)
                                                  let a3 ← (pure (Value.bool false))
                                                  Clj.ARun.registerLocalV a0 a1 a2 a3)
                                                pure ()
                                            else
                                              do
                                                let _ ← (Clj.ARun.getAndIncLocalNum)
                                                pure ()
                                            do
                                              let mut state_7512 := (← (pure (Value.kw "REQ")))
                                              do
                                                let mut argLocals_7513 := (← (pure (Value.vec [])))
                                                do
                                                  let argtypes ← (pure (Value.vec []))
                                                  do
                                                    let argclasses ← (pure (Value.vec []))
                                                    do
                                                      let mut i_7514 := (← (pure (Value.long 0)))
                                                      do
                                                        let mut done63 := false
                                                        while !done63 do
                                                          do
                                                            let condv7562 ← (do
                                                              let a0 ← (pure i_7514)
                                                              let a1 ← (do
                                                                let r ← (pure parms)
                                                                Clj.javaCountV r)
                                                              Clj.lt a0 a1)
                                                            let condb7563 ← Clj.asBool condv7562
                                                            if condb7563 then
                                                              do
                                                                let condv7560 ← (do
                                                                  let x ← (do
                                                                    let x ← (do
                                                                      let r ← (pure parms)
                                                                      let a0 ← (pure i_7514)
                                                                      Clj.vectorNthV r a0)
                                                                    let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool x
                                                                  pure (Value.bool (!b)))
                                                                let condb7561 ← Clj.asBool condv7560
                                                                if condb7561 then
                                                                  do
                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  do
                                                                    let p ← (do
                                                                      let r ← (pure parms)
                                                                      let a0 ← (pure i_7514)
                                                                      Clj.vectorNthV r a0)
                                                                    do
                                                                      let condv7558 ← (do
                                                                        let a0 ← (do
                                                                          let r ← (pure p)
                                                                          pure (Clj.symbolField r "ns"))
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let condb7559 ← Clj.asBool condv7558
                                                                      if condb7559 then
                                                                        do
                                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                                      else
                                                                        do
                                                                          let condv7515 ← (do
                                                                            let r ← (pure p)
                                                                            let a0 ← (pure (Value.sym "&"))
                                                                            Clj.equivV r a0)
                                                                          let condb7516 ← Clj.asBool condv7515
                                                                          if condb7516 then
                                                                            do
                                                                              let condv7517 ← (do
                                                                                let a0 ← (pure state_7512)
                                                                                let a1 ← (pure (Value.kw "REQ"))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let condb7518 ← Clj.asBool condv7517
                                                                              if condb7518 then
                                                                                do
                                                                                  state_7512 := (← (pure (Value.kw "REST")))
                                                                                  do
                                                                                    i_7514 := (← (Clj.intAdd i_7514 (Value.long 1)))
                                                                                    pure ()
                                                                              else
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                          else
                                                                            do
                                                                              let mut pc_7519 := (← (pure Value.nil))
                                                                              do
                                                                                let condv7556 ← ((do
                                                                                  let andx7524 ← (pure (Value.bool false))
                                                                                  let andp7525 ← Clj.asBool andx7524
                                                                                  if andp7525 then
                                                                                    (do
                                                                                      let andy7526 ← (do
                                                                                  let x ← ((do
                                                                                    let andx7520 ← (do
                                                                                    let a0 ← (pure pc_7519)
                                                                                    let a1 ← (pure (Value.str "double"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7521 ← Clj.asBool andx7520
                                                                                    if andp7521 then
                                                                                      pure (Value.bool true)
                                                                                    else
                                                                                      (do
                                                                                        let andy7522 ← (do
                                                                                    let a0 ← (pure pc_7519)
                                                                                    let a1 ← (pure (Value.str "long"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andq7523 ← Clj.asBool andy7522
                                                                                        pure (Value.bool andq7523))))
                                                                                  let b ← Clj.asBool x
                                                                                  pure (Value.bool (!b)))
                                                                                      let andq7527 ← Clj.asBool andy7526
                                                                                      pure (Value.bool andq7527))
                                                                                  else pure (Value.bool false)))
                                                                                let condb7557 ← Clj.asBool condv7556
                                                                                if condb7557 then
                                                                                  do
                                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                                else
                                                                                  do
                                                                                    let condv7554 ← ((do
                                                                                      let andx7528 ← (do
                                                                                      let a0 ← (pure state_7512)
                                                                                      let a1 ← (pure (Value.kw "REST"))
                                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andp7529 ← Clj.asBool andx7528
                                                                                      if andp7529 then
                                                                                        (do
                                                                                          let andy7530 ← (do
                                                                                      let a0 ← (pure Value.nil)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                          let andq7531 ← Clj.asBool andy7530
                                                                                          pure (Value.bool andq7531))
                                                                                      else pure (Value.bool false)))
                                                                                    let condb7555 ← Clj.asBool condv7554
                                                                                    if condb7555 then
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                                    else
                                                                                      do
                                                                                        let condv7552 ← ((do
                                                                                          let andx7532 ← (do
                                                                                          let a0 ← (pure state_7512)
                                                                                          let a1 ← (pure (Value.kw "REST"))
                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let andp7533 ← Clj.asBool andx7532
                                                                                          if andp7533 then
                                                                                            (do
                                                                                              let andy7534 ← (do
                                                                                          let a0 ← (do
                                                                                            let o ← (pure method)
                                                                                            Clj.jfield o "prim")
                                                                                          let a1 ← (pure Value.nil)
                                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                              let andq7535 ← Clj.asBool andy7534
                                                                                              pure (Value.bool andq7535))
                                                                                          else pure (Value.bool false)))
                                                                                        let condb7553 ← Clj.asBool condv7552
                                                                                        if condb7553 then
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                        else
                                                                                          do
                                                                                            let condv7543 ← (do
                                                                                              let a0 ← (pure state_7512)
                                                                                              let a1 ← (pure (Value.kw "REST"))
                                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let condb7544 ← Clj.asBool condv7543
                                                                                            if condb7544 then
                                                                                              do
                                                                                                pc_7519 := (← (pure (Value.str "clojure.lang.ISeq")))
                                                                                                pure ()
                                                                                            else
                                                                                              pure ()
                                                                                            do
                                                                                              let _ ← (do
                                                                                                let r ← (pure argtypes)
                                                                                                let a0 ← (pure Value.nil)
                                                                                                Clj.conjV r a0)
                                                                                              do
                                                                                                let _ ← (do
                                                                                                  let r ← (pure argclasses)
                                                                                                  let a0 ← (pure pc_7519)
                                                                                                  Clj.conjV r a0)
                                                                                                do
                                                                                                  let lb ← ((do
                                                                                                    let condx7547 ← (pure (Value.bool false))
                                                                                                    let condp7548 ← Clj.asBool condx7547
                                                                                                    if condp7548 then
                                                                                                      do
                                                                                                        let a0 ← (pure p)
                                                                                                        let a1 ← (pure Value.nil)
                                                                                                        let a2 ← (Clj.externalV "unmodeled new: clojure.lang.Compiler.MethodParamExpr")
                                                                                                        let a3 ← (pure (Value.bool true))
                                                                                                        Clj.ARun.registerLocalV a0 a1 a2 a3
                                                                                                    else
                                                                                                      do
                                                                                                        let a0 ← (pure p)
                                                                                                        let a1 ← ((do
                                                                                                          let condx7545 ← (do
                                                                                                          let a0 ← (pure state_7512)
                                                                                                          let a1 ← (pure (Value.kw "REST"))
                                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                          let condp7546 ← Clj.asBool condx7545
                                                                                                          if condp7546 then
                                                                                                            Clj.externalV "unmodeled static field: clojure.lang.Compiler/ISEQ"
                                                                                                          else
                                                                                                            pure Value.nil))
                                                                                                        let a2 ← (pure Value.nil)
                                                                                                        let a3 ← (pure (Value.bool true))
                                                                                                        Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                                                                  do
                                                                                                    argLocals_7513 := (← (do
                                                                                                      let r ← (pure argLocals_7513)
                                                                                                      let a0 ← (pure lb)
                                                                                                      Clj.conjV r a0))
                                                                                                    do
                                                                                                      let switchv7549 ← (pure state_7512)
                                                                                                      let labelv7550 ← (pure (Value.kw "REST"))
                                                                                                      let labelv7551 ← (pure (Value.kw "REQ"))
                                                                                                      if Clj.identicalV switchv7549 labelv7551 then
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (do
                                                                                                              let r ← (do
                                                                                                                let o ← (pure method)
                                                                                                                Clj.jfield o "reqParms")
                                                                                                              let a0 ← (pure lb)
                                                                                                              Clj.conjV r a0)
                                                                                                            method := (← (Clj.jset method "reqParms" v))
                                                                                                          pure ()
                                                                                                      else
                                                                                                        if Clj.identicalV switchv7549 labelv7550 then
                                                                                                          do
                                                                                                            do
                                                                                                              let v ← (pure lb)
                                                                                                              method := (← (Clj.jset method "restParm" v))
                                                                                                            do
                                                                                                              state_7512 := (← (pure (Value.kw "DONE")))
                                                                                                              pure ()
                                                                                                        else
                                                                                                          if false then
                                                                                                            do
                                                                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                                                                          else
                                                                                                            do
                                                                                                              i_7514 := (← (Clj.intAdd i_7514 (Value.long 1)))
                                                                                                              pure ()
                                                                                                      do
                                                                                                        i_7514 := (← (Clj.intAdd i_7514 (Value.long 1)))
                                                                                                        pure ()
                                                            else
                                                              done63 := true
                                                      do
                                                        let condv7575 ← (do
                                                          let a0 ← (do
                                                            let r ← (do
                                                              let o ← (pure method)
                                                              Clj.jfield o "reqParms")
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure (Value.long 20))
                                                          Clj.gt a0 a1)
                                                        let condb7576 ← Clj.asBool condv7575
                                                        if condb7576 then
                                                          Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let _ ← (do
                                                              let a0 ← (pure argLocals_7513)
                                                              pure Value.nil)
                                                            do
                                                              do
                                                                let v ← (pure argLocals_7513)
                                                                method := (← (Clj.jset method "argLocals" v))
                                                              do
                                                                do
                                                                  let v ← (do
                                                                    let r ← (pure argtypes)
                                                                    Clj.toArrayV r)
                                                                  method := (← (Clj.jset method "argtypes" v))
                                                                do
                                                                  do
                                                                    let v ← (do
                                                                      let r ← (pure argclasses)
                                                                      Clj.toArrayV r)
                                                                    method := (← (Clj.jset method "argclasses" v))
                                                                  do
                                                                    let condv7564 ← (do
                                                                      let a0 ← (do
                                                                        let o ← (pure method)
                                                                        Clj.jfield o "prim")
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb7565 ← Clj.asBool condv7564
                                                                    if condb7565 then
                                                                      do
                                                                        let mut i_7566 := (← (pure (Value.long 0)))
                                                                        do
                                                                          let mut done64 := false
                                                                          while !done64 do
                                                                            do
                                                                              let condv7573 ← (do
                                                                                let a0 ← (pure i_7566)
                                                                                let a1 ← (do
                                                                                  let o ← (do
                                                                                    let o ← (pure method)
                                                                                    Clj.jfield o "argclasses")
                                                                                  Clj.jarrayLength o)
                                                                                Clj.lt a0 a1)
                                                                              let condb7574 ← Clj.asBool condv7573
                                                                              if condb7574 then
                                                                                do
                                                                                  let condv7571 ← ((do
                                                                                    let andx7567 ← (do
                                                                                    let a0 ← (do
                                                                                      let a ← (do
                                                                                        let o ← (pure method)
                                                                                        Clj.jfield o "argclasses")
                                                                                      let i ← (pure i_7566)
                                                                                      Clj.jarrayGet a i)
                                                                                    let a1 ← (pure (Value.str "long"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7568 ← Clj.asBool andx7567
                                                                                    if andp7568 then
                                                                                      pure (Value.bool true)
                                                                                    else
                                                                                      (do
                                                                                        let andy7569 ← (do
                                                                                    let a0 ← (do
                                                                                      let a ← (do
                                                                                        let o ← (pure method)
                                                                                        Clj.jfield o "argclasses")
                                                                                      let i ← (pure i_7566)
                                                                                      Clj.jarrayGet a i)
                                                                                    let a1 ← (pure (Value.str "double"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andq7570 ← Clj.asBool andy7569
                                                                                        pure (Value.bool andq7570))))
                                                                                  let condb7572 ← Clj.asBool condv7571
                                                                                  if condb7572 then
                                                                                    do
                                                                                      let _ ← (Clj.ARun.getAndIncLocalNum)
                                                                                      pure ()
                                                                                  else
                                                                                    pure ()
                                                                                  do
                                                                                    i_7566 := (← (Clj.intAdd i_7566 (Value.long 1)))
                                                                                    pure ()
                                                                              else
                                                                                done64 := true
                                                                        pure ()
                                                                    else
                                                                      pure ()
                                                                    do
                                                                      do
                                                                        let v ← (do
                                                                          let r ← (do
                                                                            BodyExprParser_new call [])
                                                                          let a0 ← (pure (Value.kw "RETURN"))
                                                                          let a1 ← (pure body)
                                                                          call r "parse" [a0, a1])
                                                                        method := (← (Clj.jset method "body" v))
                                                                      pure method
                                    else
                                      do
                                        do
                                          let v ← (pure (Value.str "java.lang.Object"))
                                          method := (← (Clj.jset method "retClass" v))
                                        do
                                          let condv7510 ← (do
                                            let a0 ← (do
                                              let o ← (pure objx)
                                              Clj.jfield o "thisName")
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let condb7511 ← Clj.asBool condv7510
                                          if condb7511 then
                                            do
                                              let _ ← (do
                                                let a0 ← (do
                                                  let a0 ← (do
                                                    let o ← (pure objx)
                                                    Clj.jfield o "thisName")
                                                  Clj.externalV "unmodeled static: clojure.lang.Symbol/intern")
                                                let a1 ← (pure Value.nil)
                                                let a2 ← (pure Value.nil)
                                                let a3 ← (pure (Value.bool false))
                                                Clj.ARun.registerLocalV a0 a1 a2 a3)
                                              pure ()
                                          else
                                            do
                                              let _ ← (Clj.ARun.getAndIncLocalNum)
                                              pure ()
                                          do
                                            let mut state_7512 := (← (pure (Value.kw "REQ")))
                                            do
                                              let mut argLocals_7513 := (← (pure (Value.vec [])))
                                              do
                                                let argtypes ← (pure (Value.vec []))
                                                do
                                                  let argclasses ← (pure (Value.vec []))
                                                  do
                                                    let mut i_7514 := (← (pure (Value.long 0)))
                                                    do
                                                      let mut done63 := false
                                                      while !done63 do
                                                        do
                                                          let condv7562 ← (do
                                                            let a0 ← (pure i_7514)
                                                            let a1 ← (do
                                                              let r ← (pure parms)
                                                              Clj.javaCountV r)
                                                            Clj.lt a0 a1)
                                                          let condb7563 ← Clj.asBool condv7562
                                                          if condb7563 then
                                                            do
                                                              let condv7560 ← (do
                                                                let x ← (do
                                                                  let x ← (do
                                                                    let r ← (pure parms)
                                                                    let a0 ← (pure i_7514)
                                                                    Clj.vectorNthV r a0)
                                                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                  pure (Value.bool b))
                                                                let b ← Clj.asBool x
                                                                pure (Value.bool (!b)))
                                                              let condb7561 ← Clj.asBool condv7560
                                                              if condb7561 then
                                                                do
                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                              else
                                                                do
                                                                  let p ← (do
                                                                    let r ← (pure parms)
                                                                    let a0 ← (pure i_7514)
                                                                    Clj.vectorNthV r a0)
                                                                  do
                                                                    let condv7558 ← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure p)
                                                                        pure (Clj.symbolField r "ns"))
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb7559 ← Clj.asBool condv7558
                                                                    if condb7559 then
                                                                      do
                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                    else
                                                                      do
                                                                        let condv7515 ← (do
                                                                          let r ← (pure p)
                                                                          let a0 ← (pure (Value.sym "&"))
                                                                          Clj.equivV r a0)
                                                                        let condb7516 ← Clj.asBool condv7515
                                                                        if condb7516 then
                                                                          do
                                                                            let condv7517 ← (do
                                                                              let a0 ← (pure state_7512)
                                                                              let a1 ← (pure (Value.kw "REQ"))
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb7518 ← Clj.asBool condv7517
                                                                            if condb7518 then
                                                                              do
                                                                                state_7512 := (← (pure (Value.kw "REST")))
                                                                                do
                                                                                  i_7514 := (← (Clj.intAdd i_7514 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                        else
                                                                          do
                                                                            let mut pc_7519 := (← (pure Value.nil))
                                                                            do
                                                                              let condv7556 ← ((do
                                                                                let andx7524 ← (pure (Value.bool false))
                                                                                let andp7525 ← Clj.asBool andx7524
                                                                                if andp7525 then
                                                                                  (do
                                                                                    let andy7526 ← (do
                                                                                let x ← ((do
                                                                                  let andx7520 ← (do
                                                                                  let a0 ← (pure pc_7519)
                                                                                  let a1 ← (pure (Value.str "double"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp7521 ← Clj.asBool andx7520
                                                                                  if andp7521 then
                                                                                    pure (Value.bool true)
                                                                                  else
                                                                                    (do
                                                                                      let andy7522 ← (do
                                                                                  let a0 ← (pure pc_7519)
                                                                                  let a1 ← (pure (Value.str "long"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq7523 ← Clj.asBool andy7522
                                                                                      pure (Value.bool andq7523))))
                                                                                let b ← Clj.asBool x
                                                                                pure (Value.bool (!b)))
                                                                                    let andq7527 ← Clj.asBool andy7526
                                                                                    pure (Value.bool andq7527))
                                                                                else pure (Value.bool false)))
                                                                              let condb7557 ← Clj.asBool condv7556
                                                                              if condb7557 then
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                              else
                                                                                do
                                                                                  let condv7554 ← ((do
                                                                                    let andx7528 ← (do
                                                                                    let a0 ← (pure state_7512)
                                                                                    let a1 ← (pure (Value.kw "REST"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7529 ← Clj.asBool andx7528
                                                                                    if andp7529 then
                                                                                      (do
                                                                                        let andy7530 ← (do
                                                                                    let a0 ← (pure Value.nil)
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                        let andq7531 ← Clj.asBool andy7530
                                                                                        pure (Value.bool andq7531))
                                                                                    else pure (Value.bool false)))
                                                                                  let condb7555 ← Clj.asBool condv7554
                                                                                  if condb7555 then
                                                                                    do
                                                                                      let _ ← (Clj.externalV "Java throw at line None")
                                                                                  else
                                                                                    do
                                                                                      let condv7552 ← ((do
                                                                                        let andx7532 ← (do
                                                                                        let a0 ← (pure state_7512)
                                                                                        let a1 ← (pure (Value.kw "REST"))
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andp7533 ← Clj.asBool andx7532
                                                                                        if andp7533 then
                                                                                          (do
                                                                                            let andy7534 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure method)
                                                                                          Clj.jfield o "prim")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                            let andq7535 ← Clj.asBool andy7534
                                                                                            pure (Value.bool andq7535))
                                                                                        else pure (Value.bool false)))
                                                                                      let condb7553 ← Clj.asBool condv7552
                                                                                      if condb7553 then
                                                                                        do
                                                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                                                      else
                                                                                        do
                                                                                          let condv7543 ← (do
                                                                                            let a0 ← (pure state_7512)
                                                                                            let a1 ← (pure (Value.kw "REST"))
                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let condb7544 ← Clj.asBool condv7543
                                                                                          if condb7544 then
                                                                                            do
                                                                                              pc_7519 := (← (pure (Value.str "clojure.lang.ISeq")))
                                                                                              pure ()
                                                                                          else
                                                                                            pure ()
                                                                                          do
                                                                                            let _ ← (do
                                                                                              let r ← (pure argtypes)
                                                                                              let a0 ← (pure Value.nil)
                                                                                              Clj.conjV r a0)
                                                                                            do
                                                                                              let _ ← (do
                                                                                                let r ← (pure argclasses)
                                                                                                let a0 ← (pure pc_7519)
                                                                                                Clj.conjV r a0)
                                                                                              do
                                                                                                let lb ← ((do
                                                                                                  let condx7547 ← (pure (Value.bool false))
                                                                                                  let condp7548 ← Clj.asBool condx7547
                                                                                                  if condp7548 then
                                                                                                    do
                                                                                                      let a0 ← (pure p)
                                                                                                      let a1 ← (pure Value.nil)
                                                                                                      let a2 ← (Clj.externalV "unmodeled new: clojure.lang.Compiler.MethodParamExpr")
                                                                                                      let a3 ← (pure (Value.bool true))
                                                                                                      Clj.ARun.registerLocalV a0 a1 a2 a3
                                                                                                  else
                                                                                                    do
                                                                                                      let a0 ← (pure p)
                                                                                                      let a1 ← ((do
                                                                                                        let condx7545 ← (do
                                                                                                        let a0 ← (pure state_7512)
                                                                                                        let a1 ← (pure (Value.kw "REST"))
                                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                        let condp7546 ← Clj.asBool condx7545
                                                                                                        if condp7546 then
                                                                                                          Clj.externalV "unmodeled static field: clojure.lang.Compiler/ISEQ"
                                                                                                        else
                                                                                                          pure Value.nil))
                                                                                                      let a2 ← (pure Value.nil)
                                                                                                      let a3 ← (pure (Value.bool true))
                                                                                                      Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                                                                do
                                                                                                  argLocals_7513 := (← (do
                                                                                                    let r ← (pure argLocals_7513)
                                                                                                    let a0 ← (pure lb)
                                                                                                    Clj.conjV r a0))
                                                                                                  do
                                                                                                    let switchv7549 ← (pure state_7512)
                                                                                                    let labelv7550 ← (pure (Value.kw "REST"))
                                                                                                    let labelv7551 ← (pure (Value.kw "REQ"))
                                                                                                    if Clj.identicalV switchv7549 labelv7551 then
                                                                                                      do
                                                                                                        do
                                                                                                          let v ← (do
                                                                                                            let r ← (do
                                                                                                              let o ← (pure method)
                                                                                                              Clj.jfield o "reqParms")
                                                                                                            let a0 ← (pure lb)
                                                                                                            Clj.conjV r a0)
                                                                                                          method := (← (Clj.jset method "reqParms" v))
                                                                                                        pure ()
                                                                                                    else
                                                                                                      if Clj.identicalV switchv7549 labelv7550 then
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (pure lb)
                                                                                                            method := (← (Clj.jset method "restParm" v))
                                                                                                          do
                                                                                                            state_7512 := (← (pure (Value.kw "DONE")))
                                                                                                            pure ()
                                                                                                      else
                                                                                                        if false then
                                                                                                          do
                                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                                        else
                                                                                                          do
                                                                                                            i_7514 := (← (Clj.intAdd i_7514 (Value.long 1)))
                                                                                                            pure ()
                                                                                                    do
                                                                                                      i_7514 := (← (Clj.intAdd i_7514 (Value.long 1)))
                                                                                                      pure ()
                                                          else
                                                            done63 := true
                                                    do
                                                      let condv7575 ← (do
                                                        let a0 ← (do
                                                          let r ← (do
                                                            let o ← (pure method)
                                                            Clj.jfield o "reqParms")
                                                          Clj.javaCountV r)
                                                        let a1 ← (pure (Value.long 20))
                                                        Clj.gt a0 a1)
                                                      let condb7576 ← Clj.asBool condv7575
                                                      if condb7576 then
                                                        Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let _ ← (do
                                                            let a0 ← (pure argLocals_7513)
                                                            pure Value.nil)
                                                          do
                                                            do
                                                              let v ← (pure argLocals_7513)
                                                              method := (← (Clj.jset method "argLocals" v))
                                                            do
                                                              do
                                                                let v ← (do
                                                                  let r ← (pure argtypes)
                                                                  Clj.toArrayV r)
                                                                method := (← (Clj.jset method "argtypes" v))
                                                              do
                                                                do
                                                                  let v ← (do
                                                                    let r ← (pure argclasses)
                                                                    Clj.toArrayV r)
                                                                  method := (← (Clj.jset method "argclasses" v))
                                                                do
                                                                  let condv7564 ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure method)
                                                                      Clj.jfield o "prim")
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb7565 ← Clj.asBool condv7564
                                                                  if condb7565 then
                                                                    do
                                                                      let mut i_7566 := (← (pure (Value.long 0)))
                                                                      do
                                                                        let mut done64 := false
                                                                        while !done64 do
                                                                          do
                                                                            let condv7573 ← (do
                                                                              let a0 ← (pure i_7566)
                                                                              let a1 ← (do
                                                                                let o ← (do
                                                                                  let o ← (pure method)
                                                                                  Clj.jfield o "argclasses")
                                                                                Clj.jarrayLength o)
                                                                              Clj.lt a0 a1)
                                                                            let condb7574 ← Clj.asBool condv7573
                                                                            if condb7574 then
                                                                              do
                                                                                let condv7571 ← ((do
                                                                                  let andx7567 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (do
                                                                                      let o ← (pure method)
                                                                                      Clj.jfield o "argclasses")
                                                                                    let i ← (pure i_7566)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure (Value.str "long"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp7568 ← Clj.asBool andx7567
                                                                                  if andp7568 then
                                                                                    pure (Value.bool true)
                                                                                  else
                                                                                    (do
                                                                                      let andy7569 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (do
                                                                                      let o ← (pure method)
                                                                                      Clj.jfield o "argclasses")
                                                                                    let i ← (pure i_7566)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure (Value.str "double"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq7570 ← Clj.asBool andy7569
                                                                                      pure (Value.bool andq7570))))
                                                                                let condb7572 ← Clj.asBool condv7571
                                                                                if condb7572 then
                                                                                  do
                                                                                    let _ ← (Clj.ARun.getAndIncLocalNum)
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                                                                do
                                                                                  i_7566 := (← (Clj.intAdd i_7566 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              done64 := true
                                                                      pure ()
                                                                  else
                                                                    pure ()
                                                                  do
                                                                    do
                                                                      let v ← (do
                                                                        let r ← (do
                                                                          BodyExprParser_new call [])
                                                                        let a0 ← (pure (Value.kw "RETURN"))
                                                                        let a1 ← (pure body)
                                                                        call r "parse" [a0, a1])
                                                                      method := (← (Clj.jset method "body" v))
                                                                    pure method
  partial def BodyExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.BodyExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let frms := args.getD 1 Value.nil
      do
        let mut forms := (← (pure frms))
        do
          let condv7599 ← (do
            let a0 ← (do
              let a0 ← (pure forms)
              Clj.firstV a0)
            let a1 ← (pure (Value.sym "do"))
            Clj.equivV a0 a1)
          let condb7600 ← Clj.asBool condv7599
          if condb7600 then
            do
              forms := (← (do
                let a0 ← (pure forms)
                Clj.nextV a0))
              pure ()
          else
            pure ()
          do
            let mut exprs_7601 := (← (pure (Value.vec [])))
            do
              do
                let mut done2 := false
                while !done2 do
                  do
                    let condv7612 ← (do
                      let a0 ← (pure forms)
                      let a1 ← (pure Value.nil)
                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let condb7613 ← Clj.asBool condv7612
                    if condb7613 then
                      do
                        let e ← ((do
                          let condx7610 ← ((do
                          let andx7606 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let andp7607 ← Clj.asBool andx7606
                          if andp7607 then
                            (do
                              let andy7608 ← ((do
                          let andx7602 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "STATEMENT"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7603 ← Clj.asBool andx7602
                          if andp7603 then
                            pure (Value.bool true)
                          else
                            (do
                              let andy7604 ← (do
                          let a0 ← (do
                            let r ← (pure forms)
                            Clj.nextV r)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andq7605 ← Clj.asBool andy7604
                              pure (Value.bool andq7605))))
                              let andq7609 ← Clj.asBool andy7608
                              pure (Value.bool andq7609))
                          else pure (Value.bool false)))
                          let condp7611 ← Clj.asBool condx7610
                          if condp7611 then
                            do
                              let a0 ← (pure (Value.kw "STATEMENT"))
                              let a1 ← (do
                                let r ← (pure forms)
                                Clj.firstV r)
                              Compiler_analyze_2 call [a0, a1]
                          else
                            do
                              let a0 ← (pure context)
                              let a1 ← (do
                                let r ← (pure forms)
                                Clj.firstV r)
                              Compiler_analyze_2 call [a0, a1]))
                        do
                          exprs_7601 := (← (do
                            let r ← (pure exprs_7601)
                            let a0 ← (pure e)
                            Clj.conjV r a0))
                          do
                            forms := (← (do
                              let r ← (pure forms)
                              Clj.nextV r))
                            pure ()
                    else
                      done2 := true
              do
                let condv7614 ← (do
                  let a0 ← (do
                    let r ← (pure exprs_7601)
                    Clj.javaCountV r)
                  let a1 ← (pure (Value.long 0))
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb7615 ← Clj.asBool condv7614
                if condb7615 then
                  do
                    exprs_7601 := (← (do
                      let r ← (pure exprs_7601)
                      let a0 ← (pure (Value.jobj "clojure.lang.Compiler.NilExpr" []))
                      Clj.conjV r a0))
                    pure ()
                else
                  pure ()
                do
                  let a0 ← (pure exprs_7601)
                  BodyExpr_new call [a0]
  partial def BodyExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.BodyExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let mut i := (← (pure (Value.long 0)))
        do
          let mut done1 := false
          while !done1 do
            do
              let condv7616 ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let a0 ← (do
                    let r ← (Clj.jfield this "exprs")
                    Clj.javaCountV r)
                  let a1 ← (pure (Value.long 1))
                  Clj.intSub a0 a1)
                Clj.lt a0 a1)
              let condb7617 ← Clj.asBool condv7616
              if condb7617 then
                do
                  let e ← (do
                    let r ← (Clj.jfield this "exprs")
                    let a0 ← (pure i)
                    Clj.vectorNthV r a0)
                  do
                    let _ ← (do
                      let r ← (pure e)
                      let a0 ← (pure (Value.kw "STATEMENT"))
                      let a1 ← (pure objx)
                      let a2 ← (pure gen)
                      call r "emit" [a0, a1, a2])
                    do
                      i := (← (Clj.intAdd i (Value.long 1)))
                      pure ()
              else
                done1 := true
        do
          let last ← (do
            let r ← (Clj.jfield this "exprs")
            let a0 ← (do
              let a0 ← (do
                let r ← (Clj.jfield this "exprs")
                Clj.javaCountV r)
              let a1 ← (pure (Value.long 1))
              Clj.intSub a0 a1)
            Clj.vectorNthV r a0)
          do
            let _ ← (do
              let r ← (pure last)
              let a0 ← (pure context)
              let a1 ← (pure objx)
              let a2 ← (pure gen)
              call r "emit" [a0, a1, a2])
            pure Value.nil
  partial def BodyExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.BodyExpr/eval" args.length)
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
  partial def BindingInit_binding (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.BindingInit/binding" args.length)
    else
      Clj.jfield this "binding"
  partial def BindingInit_init (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.BindingInit/init" args.length)
    else
      Clj.jfield this "init"
  partial def LetFnExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.LetFnExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let frm := args.getD 1 Value.nil
      do
        let form ← (pure frm)
        do
          let condv7632 ← (do
            let x ← (do
              let x ← (do
                let a0 ← (pure form)
                Clj.secondV a0)
              let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
              pure (Value.bool b))
            let b ← Clj.asBool x
            pure (Value.bool (!b)))
          let condb7633 ← Clj.asBool condv7632
          if condb7633 then
            Clj.externalV "Java throw at line None"
          else
            do
              let bindings ← (do
                let a0 ← (pure form)
                Clj.secondV a0)
              do
                let condv7630 ← (do
                  let a0 ← (do
                    let a0 ← (do
                      let r ← (pure bindings)
                      Clj.javaCountV r)
                    let a1 ← (pure (Value.long 2))
                    Clj.intRem a0 a1)
                  let a1 ← (pure (Value.long 0))
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                let condb7631 ← Clj.asBool condv7630
                if condb7631 then
                  Clj.externalV "Java throw at line None"
                else
                  do
                    let body ← (do
                      let a0 ← (do
                        let a0 ← (pure form)
                        Clj.nextV a0)
                      Clj.nextV a0)
                    do
                      let condv7628 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                      let condb7629 ← Clj.asBool condv7628
                      if condb7629 then
                        do
                          let a0 ← (pure context)
                          let a1 ← (do
                            let a0 ← (do
                              let a0 ← (pure (Value.sym "fn*"))
                              let a1 ← (pure (Value.vec []))
                              let a2 ← (pure form)
                              Clj.listV [a0, a1, a2])
                            Clj.listV [a0])
                          Compiler_analyze_2 call [a0, a1]
                      else
                        do
                          let dynamicBindings ← (do
                            let a0 ← (pure (Value.kw "LOCAL_ENV"))
                            let a1 ← (Clj.ARun.getLocalEnv)
                            let a2 ← (pure (Value.kw "NEXT_LOCAL_NUM"))
                            let a3 ← (Clj.ARun.getNextLocal)
                            pure (Value.mapv [(a0, a1), (a2, a3)]))
                          do
                            let _ ← (do
                              let a0 ← (pure dynamicBindings)
                              Clj.ARun.pushBindingsV a0)
                            do
                              let mut lbs := (← (pure (Value.vec [])))
                              do
                                let mut i := (← (pure (Value.long 0)))
                                do
                                  let mut done1 := false
                                  while !done1 do
                                    do
                                      let condv7622 ← (do
                                        let a0 ← (pure i)
                                        let a1 ← (do
                                          let r ← (pure bindings)
                                          Clj.javaCountV r)
                                        Clj.lt a0 a1)
                                      let condb7623 ← Clj.asBool condv7622
                                      if condb7623 then
                                        do
                                          let condv7620 ← (do
                                            let x ← (do
                                              let x ← (do
                                                let r ← (pure bindings)
                                                let a0 ← (pure i)
                                                Clj.vectorNthV r a0)
                                              let b ← Clj.isInstance x "clojure.lang.Symbol"
                                              pure (Value.bool b))
                                            let b ← Clj.asBool x
                                            pure (Value.bool (!b)))
                                          let condb7621 ← Clj.asBool condv7620
                                          if condb7621 then
                                            do
                                              let _ ← (Clj.externalV "Java throw at line None")
                                          else
                                            do
                                              let sym ← (do
                                                let r ← (pure bindings)
                                                let a0 ← (pure i)
                                                Clj.vectorNthV r a0)
                                              do
                                                let condv7618 ← (do
                                                  let a0 ← (do
                                                    let r ← (pure sym)
                                                    pure (Clj.symbolField r "ns"))
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let condb7619 ← Clj.asBool condv7618
                                                if condb7619 then
                                                  do
                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                else
                                                  do
                                                    let mut lb := (← (do
                                                      let a0 ← (pure sym)
                                                      let a1 ← (pure Value.nil)
                                                      let a2 ← (pure Value.nil)
                                                      let a3 ← (pure (Value.bool false))
                                                      Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                    do
                                                      do
                                                        let v ← (pure (Value.bool false))
                                                        lb := (← (Clj.jset lb "canBeCleared" v))
                                                      do
                                                        lbs := (← (do
                                                          let r ← (pure lbs)
                                                          let a0 ← (pure lb)
                                                          Clj.conjV r a0))
                                                        do
                                                          do
                                                            let v ← (pure (Value.long 2))
                                                            i := (← (Clj.intAdd i v))
                                                          pure ()
                                      else
                                        done1 := true
                                do
                                  let mut bindingInits := (← (pure (Value.vec [])))
                                  do
                                    let mut i_7624 := (← (pure (Value.long 0)))
                                    do
                                      let mut done2 := false
                                      while !done2 do
                                        do
                                          let condv7626 ← (do
                                            let a0 ← (pure i_7624)
                                            let a1 ← (do
                                              let r ← (pure bindings)
                                              Clj.javaCountV r)
                                            Clj.lt a0 a1)
                                          let condb7627 ← Clj.asBool condv7626
                                          if condb7627 then
                                            do
                                              let sym ← (do
                                                let r ← (pure bindings)
                                                let a0 ← (pure i_7624)
                                                Clj.vectorNthV r a0)
                                              do
                                                let init ← (do
                                                  let a0 ← (pure (Value.kw "LETFN_EXPRESSION"))
                                                  let a1 ← (do
                                                    let r ← (pure bindings)
                                                    let a0 ← (do
                                                      let a0 ← (pure i_7624)
                                                      let a1 ← (pure (Value.long 1))
                                                      Clj.intAdd a0 a1)
                                                    Clj.vectorNthV r a0)
                                                  let a2 ← (do
                                                    let r ← (pure sym)
                                                    pure (Clj.symbolField r "name"))
                                                  Compiler_analyze_3 call [a0, a1, a2])
                                                do
                                                  let mut lb_7625 := (← (do
                                                    let r ← (pure lbs)
                                                    let a0 ← (do
                                                      let a0 ← (pure i_7624)
                                                      let a1 ← (pure (Value.long 2))
                                                      Clj.intDiv a0 a1)
                                                    Clj.vectorNthV r a0))
                                                  do
                                                    do
                                                      let v ← (pure init)
                                                      lb_7625 := (← (Clj.jset lb_7625 "init" v))
                                                    do
                                                      let bi ← (do
                                                        let a0 ← (pure lb_7625)
                                                        let a1 ← (pure init)
                                                        BindingInit_new call [a0, a1])
                                                      do
                                                        bindingInits := (← (do
                                                          let r ← (pure bindingInits)
                                                          let a0 ← (pure bi)
                                                          Clj.conjV r a0))
                                                        do
                                                          do
                                                            let v ← (pure (Value.long 2))
                                                            i_7624 := (← (Clj.intAdd i_7624 v))
                                                          pure ()
                                          else
                                            done2 := true
                                    do
                                      let a0 ← (pure bindingInits)
                                      let a1 ← (do
                                        let r ← (do
                                          BodyExprParser_new call [])
                                        let a0 ← (pure context)
                                        let a1 ← (pure body)
                                        call r "parse" [a0, a1])
                                      LetFnExpr_new call [a0, a1]
  partial def LetFnExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.LetFnExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let mut i := (← (pure (Value.long 0)))
        do
          let mut done1 := false
          while !done1 do
            do
              let condv7634 ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let r ← (Clj.jfield this "bindingInits")
                  Clj.javaCountV r)
                Clj.lt a0 a1)
              let condb7635 ← Clj.asBool condv7634
              if condb7635 then
                do
                  let bi ← (do
                    let r ← (Clj.jfield this "bindingInits")
                    let a0 ← (pure i)
                    Clj.vectorNthV r a0)
                  do
                    let _ ← (do
                      let a0 ← (pure (Value.str "ACONST_NULL"))
                      Clj.ARun.asmInvoke "visitInsn" [a0])
                    do
                      let _ ← (do
                        let a0 ← (do
                          let r ← (pure (Value.str "java.lang.Object"))
                          let a0 ← (pure (Value.str "ISTORE"))
                          let t := Clj.valueString r
                          let op := Clj.valueString a0
                          pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                        let a1 ← (do
                          let o ← (do
                            let o ← (pure bi)
                            Clj.jfield o "binding")
                          Clj.jfield o "idx")
                        Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                      do
                        i := (← (Clj.intAdd i (Value.long 1)))
                        pure ()
              else
                done1 := true
        do
          let mut lbset := (← (pure (Value.setv [])))
          do
            let mut i_7636 := (← (pure (Value.long 0)))
            do
              let mut done2 := false
              while !done2 do
                do
                  let condv7637 ← (do
                    let a0 ← (pure i_7636)
                    let a1 ← (do
                      let r ← (Clj.jfield this "bindingInits")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb7638 ← Clj.asBool condv7637
                  if condb7638 then
                    do
                      let bi ← (do
                        let r ← (Clj.jfield this "bindingInits")
                        let a0 ← (pure i_7636)
                        Clj.vectorNthV r a0)
                      do
                        lbset := (← (do
                          let r ← (pure lbset)
                          let a0 ← (do
                            let o ← (pure bi)
                            Clj.jfield o "binding")
                          Clj.conjV r a0))
                        do
                          let _ ← (do
                            let r ← (do
                              let o ← (pure bi)
                              Clj.jfield o "init")
                            let a0 ← (pure (Value.kw "EXPRESSION"))
                            let a1 ← (pure objx)
                            let a2 ← (pure gen)
                            call r "emit" [a0, a1, a2])
                          do
                            let _ ← (do
                              let a0 ← (do
                                let r ← (pure (Value.str "java.lang.Object"))
                                let a0 ← (pure (Value.str "ISTORE"))
                                let t := Clj.valueString r
                                let op := Clj.valueString a0
                                pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                              let a1 ← (do
                                let o ← (do
                                  let o ← (pure bi)
                                  Clj.jfield o "binding")
                                Clj.jfield o "idx")
                              Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                            do
                              i_7636 := (← (Clj.intAdd i_7636 (Value.long 1)))
                              pure ()
                  else
                    done2 := true
            do
              let mut i_7639 := (← (pure (Value.long 0)))
              do
                let mut done3 := false
                while !done3 do
                  do
                    let condv7640 ← (do
                      let a0 ← (pure i_7639)
                      let a1 ← (do
                        let r ← (Clj.jfield this "bindingInits")
                        Clj.javaCountV r)
                      Clj.lt a0 a1)
                    let condb7641 ← Clj.asBool condv7640
                    if condb7641 then
                      do
                        let bi ← (do
                          let r ← (Clj.jfield this "bindingInits")
                          let a0 ← (pure i_7639)
                          Clj.vectorNthV r a0)
                        do
                          let fe ← (do
                            let o ← (pure bi)
                            Clj.jfield o "init")
                          do
                            let _ ← (do
                              let a0 ← (do
                                let r ← (pure (Value.str "java.lang.Object"))
                                let a0 ← (pure (Value.str "ILOAD"))
                                let t := Clj.valueString r
                                let op := Clj.valueString a0
                                pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                              let a1 ← (do
                                let o ← (do
                                  let o ← (pure bi)
                                  Clj.jfield o "binding")
                                Clj.jfield o "idx")
                              Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                            do
                              let _ ← (do
                                let a0 ← (pure gen)
                                let a1 ← (pure objx)
                                let a2 ← (pure lbset)
                                Clj.ARun.asmInvoke "emitLetFnInits" [])
                              do
                                i_7639 := (← (Clj.intAdd i_7639 (Value.long 1)))
                                pure ()
                    else
                      done3 := true
              do
                let loopLabel ← (do
                  Clj.ARun.asmInvoke "mark" [])
                do
                  let _ ← (do
                    let r ← (Clj.jfield this "body")
                    let a0 ← (pure context)
                    let a1 ← (pure objx)
                    let a2 ← (pure gen)
                    call r "emit" [a0, a1, a2])
                  do
                    let end_ ← (do
                      Clj.ARun.asmInvoke "mark" [])
                    do
                      let mut bis := (← (do
                        let r ← (Clj.jfield this "bindingInits")
                        Clj.seqV r))
                      do
                        let mut done4 := false
                        while !done4 do
                          do
                            let condv7648 ← (do
                              let a0 ← (pure bis)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let condb7649 ← Clj.asBool condv7648
                            if condb7649 then
                              do
                                let bi ← (do
                                  let r ← (pure bis)
                                  Clj.firstV r)
                                do
                                  let mut lname := (← (do
                                    let o ← (do
                                      let o ← (pure bi)
                                      Clj.jfield o "binding")
                                    Clj.jfield o "name"))
                                  do
                                    let condv7644 ← (do
                                      let r ← (pure lname)
                                      let a0 ← (pure (Value.str "__auto__"))
                                      let s := Clj.valueString r
                                      let t := Clj.valueString a0
                                      pure (Value.bool (s.endsWith t)))
                                    let condb7645 ← Clj.asBool condv7644
                                    if condb7645 then
                                      do
                                        do
                                          let v ← (pure (Value.long 0))
                                          lname := (← (Clj.strConcat lname v))
                                        pure ()
                                    else
                                      pure ()
                                    do
                                      let primc ← (pure Value.nil)
                                      do
                                        let condv7646 ← (do
                                          let a0 ← (pure primc)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb7647 ← Clj.asBool condv7646
                                        if condb7647 then
                                          do
                                            let _ ← (do
                                              let a0 ← (pure lname)
                                              let a1 ← (do
                                                let a0 ← (pure primc)
                                                Clj.externalV "unmodeled static: clojure.asm.Type/getDescriptor")
                                              let a2 ← (pure Value.nil)
                                              let a3 ← (pure loopLabel)
                                              let a4 ← (pure end_)
                                              let a5 ← (do
                                                let o ← (do
                                                  let o ← (pure bi)
                                                  Clj.jfield o "binding")
                                                Clj.jfield o "idx")
                                              Clj.ARun.asmInvoke "visitLocalVariable" [a0, a1, a2, a3, a4, a5])
                                            pure ()
                                        else
                                          do
                                            let _ ← (do
                                              let a0 ← (pure lname)
                                              let a1 ← (pure (Value.str "Ljava/lang/Object;"))
                                              let a2 ← (pure Value.nil)
                                              let a3 ← (pure loopLabel)
                                              let a4 ← (pure end_)
                                              let a5 ← (do
                                                let o ← (do
                                                  let o ← (pure bi)
                                                  Clj.jfield o "binding")
                                                Clj.jfield o "idx")
                                              Clj.ARun.asmInvoke "visitLocalVariable" [a0, a1, a2, a3, a4, a5])
                                            pure ()
                                        do
                                          bis := (← (do
                                            let r ← (pure bis)
                                            Clj.nextV r))
                                          pure ()
                            else
                              done4 := true
                      pure Value.nil
  partial def LetExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.LetExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let frm := args.getD 1 Value.nil
      do
        let form ← (pure frm)
        do
          let isLoop ← (do
            let r ← (do
              let a0 ← (pure form)
              Clj.firstV a0)
            let a0 ← (pure (Value.sym "loop*"))
            Clj.equivV r a0)
          do
            let condv7799 ← (do
              let x ← (do
                let x ← (do
                  let a0 ← (pure form)
                  Clj.secondV a0)
                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                pure (Value.bool b))
              let b ← Clj.asBool x
              pure (Value.bool (!b)))
            let condb7800 ← Clj.asBool condv7799
            if condb7800 then
              Clj.externalV "Java throw at line None"
            else
              do
                let bindings ← (do
                  let a0 ← (pure form)
                  Clj.secondV a0)
                do
                  let condv7797 ← (do
                    let a0 ← (do
                      let a0 ← (do
                        let r ← (pure bindings)
                        Clj.javaCountV r)
                      let a1 ← (pure (Value.long 2))
                      Clj.intRem a0 a1)
                    let a1 ← (pure (Value.long 0))
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let condb7798 ← Clj.asBool condv7797
                  if condb7798 then
                    Clj.externalV "Java throw at line None"
                  else
                    do
                      let body ← (do
                        let a0 ← (do
                          let a0 ← (pure form)
                          Clj.nextV a0)
                        Clj.nextV a0)
                      do
                        let condv7795 ← ((do
                          let andx7654 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7655 ← Clj.asBool andx7654
                          if andp7655 then
                            pure (Value.bool true)
                          else
                            (do
                              let andy7656 ← ((do
                          let andx7650 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EXPRESSION"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7651 ← Clj.asBool andx7650
                          if andp7651 then
                            (do
                              let andy7652 ← (pure isLoop)
                              let andq7653 ← Clj.asBool andy7652
                              pure (Value.bool andq7653))
                          else pure (Value.bool false)))
                              let andq7657 ← Clj.asBool andy7656
                              pure (Value.bool andq7657))))
                        let condb7796 ← Clj.asBool condv7795
                        if condb7796 then
                          do
                            let a0 ← (pure context)
                            let a1 ← (do
                              let a0 ← (do
                                let a0 ← (pure (Value.sym "fn*"))
                                let a1 ← (pure (Value.vec []))
                                let a2 ← (pure form)
                                Clj.listV [a0, a1, a2])
                              Clj.listV [a0])
                            Compiler_analyze_2 call [a0, a1]
                        else
                          do
                            let mut method := (← (Clj.ARun.getMethod))
                            do
                              let backupMethodLocals ← (do
                                let o ← (pure method)
                                Clj.jfield o "locals")
                              do
                                let backupMethodIndexLocals ← (do
                                  let o ← (pure method)
                                  Clj.jfield o "indexlocals")
                                do
                                  let mut recurMismatches := (← (pure (Value.vec [])))
                                  do
                                    let mut i := (← (pure (Value.long 0)))
                                    do
                                      let mut done1 := false
                                      while !done1 do
                                        do
                                          let condv7658 ← (do
                                            let a0 ← (pure i)
                                            let a1 ← (do
                                              let a0 ← (do
                                                let r ← (pure bindings)
                                                Clj.javaCountV r)
                                              let a1 ← (pure (Value.long 2))
                                              Clj.intDiv a0 a1)
                                            Clj.lt a0 a1)
                                          let condb7659 ← Clj.asBool condv7658
                                          if condb7659 then
                                            do
                                              recurMismatches := (← (do
                                                let r ← (pure recurMismatches)
                                                let a0 ← (pure (Value.bool false))
                                                Clj.conjV r a0))
                                              do
                                                i := (← (Clj.intAdd i (Value.long 1)))
                                                pure ()
                                          else
                                            done1 := true
                                    do
                                      do
                                        let mut done2 := false
                                        let mut result2 := Value.nil
                                        while !done2 do
                                          do
                                            let condv7793 ← (pure (Value.bool true))
                                            let condb7794 ← Clj.asBool condv7793
                                            if !done2 && condb7794 then
                                              do
                                                let mut dynamicBindings := (← (do
                                                  let a0 ← (pure (Value.kw "LOCAL_ENV"))
                                                  let a1 ← (Clj.ARun.getLocalEnv)
                                                  let a2 ← (pure (Value.kw "NEXT_LOCAL_NUM"))
                                                  let a3 ← (Clj.ARun.getNextLocal)
                                                  pure (Value.mapv [(a0, a1), (a2, a3)])))
                                                do
                                                  do
                                                    let v ← (pure backupMethodLocals)
                                                    method := (← (Clj.jset method "locals" v))
                                                  do
                                                    do
                                                      let v ← (pure backupMethodIndexLocals)
                                                      method := (← (Clj.jset method "indexlocals" v))
                                                    do
                                                      let looproot ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                                                      do
                                                        let clearroot ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                                                        do
                                                          let clearpath ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                                                          do
                                                            let condv7723 ← (pure isLoop)
                                                            let condb7724 ← Clj.asBool condv7723
                                                            if condb7724 then
                                                              do
                                                                dynamicBindings := (← (do
                                                                  let r ← (pure dynamicBindings)
                                                                  let a0 ← (pure (Value.kw "LOOP_LOCALS"))
                                                                  let a1 ← (pure Value.nil)
                                                                  Clj.assocV r a0 a1))
                                                                pure ()
                                                            else
                                                              pure ()
                                                            do
                                                              let _ ← (do
                                                                let a0 ← (pure dynamicBindings)
                                                                Clj.ARun.pushBindingsV a0)
                                                              do
                                                                let mut bindingInits_7725 := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut loopLocals_7726 := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut i_7727 := (← (pure (Value.long 0)))
                                                                    do
                                                                      let mut done4 := false
                                                                      while !done4 do
                                                                        do
                                                                          let condv7761 ← (do
                                                                            let a0 ← (pure i_7727)
                                                                            let a1 ← (do
                                                                              let r ← (pure bindings)
                                                                              Clj.javaCountV r)
                                                                            Clj.lt a0 a1)
                                                                          let condb7762 ← Clj.asBool condv7761
                                                                          if condb7762 then
                                                                            do
                                                                              let condv7759 ← (do
                                                                                let x ← (do
                                                                                  let x ← (do
                                                                                    let r ← (pure bindings)
                                                                                    let a0 ← (pure i_7727)
                                                                                    Clj.vectorNthV r a0)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                                  pure (Value.bool b))
                                                                                let b ← Clj.asBool x
                                                                                pure (Value.bool (!b)))
                                                                              let condb7760 ← Clj.asBool condv7759
                                                                              if condb7760 then
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                              else
                                                                                do
                                                                                  let sym ← (do
                                                                                    let r ← (pure bindings)
                                                                                    let a0 ← (pure i_7727)
                                                                                    Clj.vectorNthV r a0)
                                                                                  do
                                                                                    let condv7757 ← (do
                                                                                      let a0 ← (do
                                                                                        let r ← (pure sym)
                                                                                        pure (Clj.symbolField r "ns"))
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb7758 ← Clj.asBool condv7757
                                                                                    if condb7758 then
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                                    else
                                                                                      do
                                                                                        let condv7755 ← (do
                                                                                          let r ← (pure sym)
                                                                                          let a0 ← (pure (Value.sym "&"))
                                                                                          Clj.equivV r a0)
                                                                                        let condb7756 ← Clj.asBool condv7755
                                                                                        if condb7756 then
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                        else
                                                                                          do
                                                                                            let mut init_7728 := (← (do
                                                                                              let a0 ← (pure (Value.kw "EXPRESSION"))
                                                                                              let a1 ← (do
                                                                                                let r ← (pure bindings)
                                                                                                let a0 ← (do
                                                                                                  let a0 ← (pure i_7727)
                                                                                                  let a1 ← (pure (Value.long 1))
                                                                                                  Clj.intAdd a0 a1)
                                                                                                Clj.vectorNthV r a0)
                                                                                              let a2 ← (do
                                                                                                let r ← (pure sym)
                                                                                                pure (Clj.symbolField r "name"))
                                                                                              Compiler_analyze_3 call [a0, a1, a2]))
                                                                                            do
                                                                                              let condv7735 ← (pure isLoop)
                                                                                              let condb7736 ← Clj.asBool condv7735
                                                                                              if condb7736 then
                                                                                                do
                                                                                                  let condv7741 ← ((do
                                                                                                    let andx7737 ← (do
                                                                                                    let a0 ← (pure recurMismatches)
                                                                                                    let a1 ← (pure Value.nil)
                                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                                    let andp7738 ← Clj.asBool andx7737
                                                                                                    if andp7738 then
                                                                                                      (do
                                                                                                        let andy7739 ← (do
                                                                                                    let a0 ← (do
                                                                                                      let r ← (pure recurMismatches)
                                                                                                      let a0 ← (do
                                                                                                        let a0 ← (pure i_7727)
                                                                                                        let a1 ← (pure (Value.long 2))
                                                                                                        Clj.intDiv a0 a1)
                                                                                                      Clj.vectorNthV r a0)
                                                                                                    pure (Value.bool (Clj.truthy a0)))
                                                                                                        let andq7740 ← Clj.asBool andy7739
                                                                                                        pure (Value.bool andq7740))
                                                                                                    else pure (Value.bool false)))
                                                                                                  let condb7742 ← Clj.asBool condv7741
                                                                                                  if condb7742 then
                                                                                                    do
                                                                                                      init_7728 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                      do
                                                                                                        let condv7743 ← (do
                                                                                                          let a0 ← (do
                                                                                                            let r ← (Clj.externalV "unmodeled static field: clojure.lang.RT/WARN_ON_REFLECTION")
                                                                                                            pure Value.nil)
                                                                                                          pure (Value.bool (Clj.truthy a0)))
                                                                                                        let condb7744 ← Clj.asBool condv7743
                                                                                                        if condb7744 then
                                                                                                          do
                                                                                                            let _ ← (do
                                                                                                              let r ← (do
                                                                                                                Clj.externalV "unmodeled static: clojure.lang.RT/errPrintWriter")
                                                                                                              let a0 ← (do
                                                                                                                let a0 ← (pure (Value.str "Auto-boxing loop arg: "))
                                                                                                                let a1 ← (pure sym)
                                                                                                                let x := a0
                                                                                                                let y := a1
                                                                                                                let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                                                                                                                let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                                                                                                                Clj.strConcat xs ys)
                                                                                                              call r "println" [a0])
                                                                                                            pure ()
                                                                                                        else
                                                                                                          pure ()
                                                                                                        pure ()
                                                                                                  else
                                                                                                    do
                                                                                                      let condv7745 ← (do
                                                                                                        let a0 ← (pure Value.nil)
                                                                                                        let a1 ← (pure (Value.str "int"))
                                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                      let condb7746 ← Clj.asBool condv7745
                                                                                                      if condb7746 then
                                                                                                        do
                                                                                                          init_7728 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                          pure ()
                                                                                                      else
                                                                                                        do
                                                                                                          let condv7747 ← (do
                                                                                                            let a0 ← (pure Value.nil)
                                                                                                            let a1 ← (pure (Value.str "float"))
                                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                          let condb7748 ← Clj.asBool condv7747
                                                                                                          if condb7748 then
                                                                                                            do
                                                                                                              init_7728 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                              pure ()
                                                                                                          else
                                                                                                            pure ()
                                                                                                          pure ()
                                                                                                      pure ()
                                                                                                  pure ()
                                                                                              else
                                                                                                pure ()
                                                                                              do
                                                                                                let condv7751 ← (pure isLoop)
                                                                                                let condb7752 ← Clj.asBool condv7751
                                                                                                if condb7752 then
                                                                                                  do
                                                                                                    let _ ← (do
                                                                                                      let a0 ← (do
                                                                                                        let a0 ← (pure (Value.kw "CLEAR_PATH"))
                                                                                                        let a1 ← (pure clearpath)
                                                                                                        let a2 ← (pure (Value.kw "CLEAR_ROOT"))
                                                                                                        let a3 ← (pure clearroot)
                                                                                                        let a4 ← (pure Value.nil)
                                                                                                        let a5 ← (pure Value.nil)
                                                                                                        pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5)]))
                                                                                                      Clj.ARun.pushBindingsV a0)
                                                                                                    pure ()
                                                                                                else
                                                                                                  pure ()
                                                                                                do
                                                                                                  let lb ← (do
                                                                                                    let a0 ← (pure sym)
                                                                                                    let a1 ← (pure Value.nil)
                                                                                                    let a2 ← (pure init_7728)
                                                                                                    let a3 ← (pure (Value.bool false))
                                                                                                    Clj.ARun.registerLocalV a0 a1 a2 a3)
                                                                                                  do
                                                                                                    let bi ← (do
                                                                                                      let a0 ← (pure lb)
                                                                                                      let a1 ← (pure init_7728)
                                                                                                      BindingInit_new call [a0, a1])
                                                                                                    do
                                                                                                      bindingInits_7725 := (← (do
                                                                                                        let r ← (pure bindingInits_7725)
                                                                                                        let a0 ← (pure bi)
                                                                                                        Clj.conjV r a0))
                                                                                                      do
                                                                                                        let condv7753 ← (pure isLoop)
                                                                                                        let condb7754 ← Clj.asBool condv7753
                                                                                                        if condb7754 then
                                                                                                          do
                                                                                                            loopLocals_7726 := (← (do
                                                                                                              let r ← (pure loopLocals_7726)
                                                                                                              let a0 ← (pure lb)
                                                                                                              Clj.conjV r a0))
                                                                                                            pure ()
                                                                                                        else
                                                                                                          pure ()
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (pure (Value.long 2))
                                                                                                            i_7727 := (← (Clj.intAdd i_7727 v))
                                                                                                          pure ()
                                                                          else
                                                                            done4 := true
                                                                    do
                                                                      let condv7777 ← (pure isLoop)
                                                                      let condb7778 ← Clj.asBool condv7777
                                                                      if condb7778 then
                                                                        do
                                                                          let _ ← (do
                                                                            let a0 ← (pure loopLocals_7726)
                                                                            pure Value.nil)
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let mut bodyExpr_7779 := Value.nil
                                                                        do
                                                                          let mut moreMismatches_7780 := (← (pure (Value.bool false)))
                                                                          do
                                                                            let condv7785 ← (pure isLoop)
                                                                            let condb7786 ← Clj.asBool condv7785
                                                                            if condb7786 then
                                                                              do
                                                                                let methodReturnContext ← ((do
                                                                                  let condx7787 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (pure (Value.kw "RETURN"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let condp7788 ← Clj.asBool condx7787
                                                                                  if condp7788 then
                                                                                    do
                                                                                      let r ← (pure (Value.kw "METHOD_RETURN_CONTEXT"))
                                                                                      pure Value.nil
                                                                                  else
                                                                                    pure Value.nil))
                                                                                do
                                                                                  let _ ← (do
                                                                                    let a0 ← (do
                                                                                      let a0 ← (pure (Value.kw "CLEAR_PATH"))
                                                                                      let a1 ← (pure clearpath)
                                                                                      let a2 ← (pure (Value.kw "CLEAR_ROOT"))
                                                                                      let a3 ← (pure clearroot)
                                                                                      let a4 ← (pure Value.nil)
                                                                                      let a5 ← (pure Value.nil)
                                                                                      let a6 ← (pure (Value.kw "METHOD_RETURN_CONTEXT"))
                                                                                      let a7 ← (pure methodReturnContext)
                                                                                      pure (Value.mapv [(a0, a1), (a2, a3), (a4, a5), (a6, a7)]))
                                                                                    Clj.ARun.pushBindingsV a0)
                                                                                  pure ()
                                                                            else
                                                                              pure ()
                                                                            do
                                                                              bodyExpr_7779 := (← (do
                                                                                let r ← (do
                                                                                  BodyExprParser_new call [])
                                                                                let a0 ← ((do
                                                                                  let condx7789 ← (pure isLoop)
                                                                                  let condp7790 ← Clj.asBool condx7789
                                                                                  if condp7790 then
                                                                                    pure (Value.kw "RETURN")
                                                                                  else
                                                                                    pure context))
                                                                                let a1 ← (pure body)
                                                                                call r "parse" [a0, a1]))
                                                                              do
                                                                                let condv7791 ← (do
                                                                                  let x ← (pure moreMismatches_7780)
                                                                                  let b ← Clj.asBool x
                                                                                  pure (Value.bool (!b)))
                                                                                let condb7792 ← Clj.asBool condv7791
                                                                                if condb7792 then
                                                                                  do
                                                                                    result2 := (← (do
                                                                                      let a0 ← (pure bindingInits_7725)
                                                                                      let a1 ← (pure bodyExpr_7779)
                                                                                      let a2 ← (pure isLoop)
                                                                                      LetExpr_new call [a0, a1, a2]))
                                                                                    done2 := true
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                            else
                                              done2 := true
                                      if done2 then pure result2 else pure Value.nil
  partial def LetExpr_doEmit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 4 then
      ARun.err (.arity "clojure.lang.Compiler.LetExpr/doEmit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      let emitUnboxed := args.getD 3 Value.nil
      do
        let bindingLabels ← (pure (Value.mapv []))
        do
          let mut i := (← (pure (Value.long 0)))
          do
            let mut done1 := false
            while !done1 do
              do
                let condv7817 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "bindingInits")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb7818 ← Clj.asBool condv7817
                if condb7818 then
                  do
                    let bi ← (do
                      let r ← (Clj.jfield this "bindingInits")
                      let a0 ← (pure i)
                      Clj.vectorNthV r a0)
                    do
                      let primc ← (pure Value.nil)
                      do
                        let condv7801 ← (do
                          let a0 ← (pure primc)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb7802 ← Clj.asBool condv7801
                        if condb7802 then
                          do
                            let _ ← (do
                              let r ← (do
                                let o ← (pure bi)
                                Clj.jfield o "init")
                              let a0 ← (pure (Value.kw "EXPRESSION"))
                              let a1 ← (pure objx)
                              let a2 ← (pure gen)
                              call r "emitUnboxed" [a0, a1, a2])
                            do
                              let _ ← (do
                                let a0 ← (do
                                  let r ← (pure Value.nil)
                                  let a0 ← (pure (Value.str "ISTORE"))
                                  let t := Clj.valueString r
                                  let op := Clj.valueString a0
                                  pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                                let a1 ← (do
                                  let o ← (do
                                    let o ← (pure bi)
                                    Clj.jfield o "binding")
                                  Clj.jfield o "idx")
                                Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                              pure ()
                        else
                          do
                            let bindingClass ← (pure Value.nil)
                            do
                              let condv7809 ← (do
                                let x ← (pure (Value.bool false))
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb7810 ← Clj.asBool condv7809
                              if condb7810 then
                                do
                                  let _ ← (do
                                    let r ← (do
                                      let o ← (pure bi)
                                      Clj.jfield o "init")
                                    let a0 ← (pure (Value.kw "EXPRESSION"))
                                    let a1 ← (pure objx)
                                    let a2 ← (pure gen)
                                    call r "emit" [a0, a1, a2])
                                  pure ()
                              else
                                pure ()
                              do
                                let condv7815 ← ((do
                                  let andx7811 ← (do
                                  let x ← (do
                                    let o ← (do
                                      let o ← (pure bi)
                                      Clj.jfield o "binding")
                                    Clj.jfield o "used")
                                  let b ← Clj.asBool x
                                  pure (Value.bool (!b)))
                                  let andp7812 ← Clj.asBool andx7811
                                  if andp7812 then
                                    (do
                                      let andy7813 ← (do
                                  let o ← (do
                                    let o ← (pure bi)
                                    Clj.jfield o "binding")
                                  Clj.jfield o "canBeCleared")
                                      let andq7814 ← Clj.asBool andy7813
                                      pure (Value.bool andq7814))
                                  else pure (Value.bool false)))
                                let condb7816 ← Clj.asBool condv7815
                                if condb7816 then
                                  do
                                    let _ ← (do
                                      Clj.ARun.asmInvoke "pop" [])
                                    pure ()
                                else
                                  do
                                    let _ ← (do
                                      let a0 ← (do
                                        let r ← (pure (Value.str "java.lang.Object"))
                                        let a0 ← (pure (Value.str "ISTORE"))
                                        let t := Clj.valueString r
                                        let op := Clj.valueString a0
                                        pure (if t == "java.lang.Object" then (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE") else Value.str "ISTORE"))
                                      let a1 ← (do
                                        let o ← (do
                                          let o ← (pure bi)
                                          Clj.jfield o "binding")
                                        Clj.jfield o "idx")
                                      Clj.ARun.asmInvoke "visitVarInsn" [a0, a1])
                                    pure ()
                                pure ()
                        do
                          let _ ← (do
                            let r ← (pure bindingLabels)
                            let a0 ← (pure bi)
                            let a1 ← (do
                              Clj.ARun.asmInvoke "mark" [])
                            Clj.assocV r a0 a1)
                          do
                            i := (← (Clj.intAdd i (Value.long 1)))
                            pure ()
                else
                  done1 := true
          do
            let loopLabel ← (do
              Clj.ARun.asmInvoke "mark" [])
            do
              let condv7827 ← (Clj.jfield this "isLoop")
              let condb7828 ← Clj.asBool condv7827
              if condb7828 then
                do
                  let _ ← (do
                    let a0 ← (do
                      let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/LOOP_LABEL")
                      let a1 ← (pure loopLabel)
                      pure (Value.mapv [(a0, a1)]))
                    Clj.ARun.pushBindingsV a0)
                  do
                    let condv7829 ← (pure emitUnboxed)
                    let condb7830 ← Clj.asBool condv7829
                    if condb7830 then
                      do
                        let _ ← (do
                          let r ← (Clj.jfield this "body")
                          let a0 ← (pure context)
                          let a1 ← (pure objx)
                          let a2 ← (pure gen)
                          call r "emitUnboxed" [a0, a1, a2])
                        pure ()
                    else
                      do
                        let _ ← (do
                          let r ← (Clj.jfield this "body")
                          let a0 ← (pure context)
                          let a1 ← (pure objx)
                          let a2 ← (pure gen)
                          call r "emit" [a0, a1, a2])
                        pure ()
                    pure ()
              else
                do
                  let condv7831 ← (pure emitUnboxed)
                  let condb7832 ← Clj.asBool condv7831
                  if condb7832 then
                    do
                      let _ ← (do
                        let r ← (Clj.jfield this "body")
                        let a0 ← (pure context)
                        let a1 ← (pure objx)
                        let a2 ← (pure gen)
                        call r "emitUnboxed" [a0, a1, a2])
                      pure ()
                  else
                    do
                      let _ ← (do
                        let r ← (Clj.jfield this "body")
                        let a0 ← (pure context)
                        let a1 ← (pure objx)
                        let a2 ← (pure gen)
                        call r "emit" [a0, a1, a2])
                      pure ()
                  pure ()
              do
                let end_ ← (do
                  Clj.ARun.asmInvoke "mark" [])
                do
                  let mut bis_7833 := (← (do
                    let r ← (Clj.jfield this "bindingInits")
                    Clj.seqV r))
                  do
                    let mut done3 := false
                    while !done3 do
                      do
                        let condv7841 ← (do
                          let a0 ← (pure bis_7833)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb7842 ← Clj.asBool condv7841
                        if condb7842 then
                          do
                            let bi ← (do
                              let r ← (pure bis_7833)
                              Clj.firstV r)
                            do
                              let mut lname_7834 := (← (do
                                let o ← (do
                                  let o ← (pure bi)
                                  Clj.jfield o "binding")
                                Clj.jfield o "name"))
                              do
                                let condv7837 ← (do
                                  let r ← (pure lname_7834)
                                  let a0 ← (pure (Value.str "__auto__"))
                                  let s := Clj.valueString r
                                  let t := Clj.valueString a0
                                  pure (Value.bool (s.endsWith t)))
                                let condb7838 ← Clj.asBool condv7837
                                if condb7838 then
                                  do
                                    do
                                      let v ← (pure (Value.long 0))
                                      lname_7834 := (← (Clj.strConcat lname_7834 v))
                                    pure ()
                                else
                                  pure ()
                                do
                                  let primc ← (pure Value.nil)
                                  do
                                    let condv7839 ← (do
                                      let a0 ← (pure primc)
                                      let a1 ← (pure Value.nil)
                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                    let condb7840 ← Clj.asBool condv7839
                                    if condb7840 then
                                      do
                                        let _ ← (do
                                          let a0 ← (pure lname_7834)
                                          let a1 ← (do
                                            let a0 ← (pure primc)
                                            Clj.externalV "unmodeled static: clojure.asm.Type/getDescriptor")
                                          let a2 ← (pure Value.nil)
                                          let a3 ← (do
                                            let r ← (pure bindingLabels)
                                            let a0 ← (pure bi)
                                            Clj.getV r a0)
                                          let a4 ← (pure end_)
                                          let a5 ← (do
                                            let o ← (do
                                              let o ← (pure bi)
                                              Clj.jfield o "binding")
                                            Clj.jfield o "idx")
                                          Clj.ARun.asmInvoke "visitLocalVariable" [a0, a1, a2, a3, a4, a5])
                                        pure ()
                                    else
                                      do
                                        let _ ← (do
                                          let a0 ← (pure lname_7834)
                                          let a1 ← (pure (Value.str "Ljava/lang/Object;"))
                                          let a2 ← (pure Value.nil)
                                          let a3 ← (do
                                            let r ← (pure bindingLabels)
                                            let a0 ← (pure bi)
                                            Clj.getV r a0)
                                          let a4 ← (pure end_)
                                          let a5 ← (do
                                            let o ← (do
                                              let o ← (pure bi)
                                              Clj.jfield o "binding")
                                            Clj.jfield o "idx")
                                          Clj.ARun.asmInvoke "visitLocalVariable" [a0, a1, a2, a3, a4, a5])
                                        pure ()
                                    do
                                      bis_7833 := (← (do
                                        let r ← (pure bis_7833)
                                        Clj.nextV r))
                                      pure ()
                        else
                          done3 := true
                  pure Value.nil
  partial def LetExpr_emit (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler.LetExpr/emit" args.length)
    else
      let context := args.getD 0 Value.nil
      let objx := args.getD 1 Value.nil
      let gen := args.getD 2 Value.nil
      do
        let _ ← (do
          let r ← (pure this)
          let a0 ← (pure context)
          let a1 ← (pure objx)
          let a2 ← (pure gen)
          let a3 ← (pure (Value.bool false))
          call r "doEmit" [a0, a1, a2, a3])
        pure Value.nil
  partial def Compiler_analyze_3 (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler/analyze" args.length)
    else
      let context := args.getD 0 Value.nil
      let mut form := args.getD 1 Value.nil
      let name := args.getD 2 Value.nil
      do
        let condv7887 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "clojure.lang.LazySeq"
          pure (Value.bool b))
        let condb7888 ← Clj.asBool condv7887
        if condb7888 then
          do
            let mform ← (pure form)
            do
              form := (← (do
                let a0 ← (pure form)
                Clj.seqV a0))
              do
                let condv7889 ← (do
                  let a0 ← (pure form)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb7890 ← Clj.asBool condv7889
                if condb7890 then
                  do
                    form := (← (pure (Value.lst [])))
                    pure ()
                else
                  pure ()
                do
                  form := (← (do
                    let r ← (pure form)
                    pure r))
                  pure ()
        else
          pure ()
        do
          let condv7930 ← (do
            let a0 ← (pure form)
            let a1 ← (pure Value.nil)
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb7931 ← Clj.asBool condv7930
          if condb7931 then
            pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
          else
            do
              let condv7932 ← (do
                let a0 ← (pure form)
                let a1 ← (pure (Value.bool true))
                pure (Value.bool (Clj.identicalV a0 a1)))
              let condb7933 ← Clj.asBool condv7932
              if condb7933 then
                pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
              else
                do
                  let condv7934 ← (do
                    let a0 ← (pure form)
                    let a1 ← (pure (Value.bool false))
                    pure (Value.bool (Clj.identicalV a0 a1)))
                  let condb7935 ← Clj.asBool condv7934
                  if condb7935 then
                    pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                  else
                    do
                      let fclass ← (do
                        let r ← (pure form)
                        pure (Clj.classOfV r))
                      do
                        let condv7891 ← (do
                          let a0 ← (pure fclass)
                          let a1 ← (pure (Value.str "clojure.lang.Symbol"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let condb7892 ← Clj.asBool condv7891
                        if condb7892 then
                          do
                            let a0 ← (pure form)
                            Compiler_analyzeSymbol call [a0]
                        else
                          do
                            let condv7893 ← (do
                              let a0 ← (pure fclass)
                              let a1 ← (pure (Value.str "clojure.lang.Keyword"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let condb7894 ← Clj.asBool condv7893
                            if condb7894 then
                              do
                                let a0 ← (pure form)
                                KeywordExpr_new call [a0]
                            else
                              do
                                let condv7895 ← (do
                                  let x ← (pure form)
                                  let b ← Clj.isInstance x "java.lang.Number"
                                  pure (Value.bool b))
                                let condb7896 ← Clj.asBool condv7895
                                if condb7896 then
                                  do
                                    let a0 ← (pure form)
                                    NumberExpr_parse call [a0]
                                else
                                  do
                                    let condv7897 ← (do
                                      let a0 ← (pure fclass)
                                      let a1 ← (pure (Value.str "java.lang.String"))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                    let condb7898 ← Clj.asBool condv7897
                                    if condb7898 then
                                      do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          pure r)
                                        StringExpr_new call [a0]
                                    else
                                      do
                                        let condv7911 ← ((do
                                          let andx7907 ← ((do
                                          let andx7903 ← ((do
                                          let andx7899 ← (do
                                          let x ← (pure form)
                                          let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                          pure (Value.bool b))
                                          let andp7900 ← Clj.asBool andx7899
                                          if andp7900 then
                                            (do
                                              let andy7901 ← (do
                                          let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IRecord"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                              let andq7902 ← Clj.asBool andy7901
                                              pure (Value.bool andq7902))
                                          else pure (Value.bool false)))
                                          let andp7904 ← Clj.asBool andx7903
                                          if andp7904 then
                                            (do
                                              let andy7905 ← (do
                                          let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IType"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                              let andq7906 ← Clj.asBool andy7905
                                              pure (Value.bool andq7906))
                                          else pure (Value.bool false)))
                                          let andp7908 ← Clj.asBool andx7907
                                          if andp7908 then
                                            (do
                                              let andy7909 ← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.javaCountV r)
                                          let a1 ← (pure (Value.long 0))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq7910 ← Clj.asBool andy7909
                                              pure (Value.bool andq7910))
                                          else pure (Value.bool false)))
                                        let condb7912 ← Clj.asBool condv7911
                                        if condb7912 then
                                          do
                                            let mut ret_7913 := (← (do
                                              let a0 ← (pure form)
                                              EmptyExpr_new call [a0]))
                                            do
                                              let condv7914 ← (do
                                                let a0 ← (pure Value.nil)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb7915 ← Clj.asBool condv7914
                                              if condb7915 then
                                                do
                                                  ret_7913 := (← (do
                                                    let a0 ← (pure ret_7913)
                                                    let a1 ← (do
                                                      let a0 ← ((do
                                                        let condx7916 ← (do
                                                        let a0 ← (pure context)
                                                        let a1 ← (pure (Value.kw "EVAL"))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condp7917 ← Clj.asBool condx7916
                                                        if condp7917 then
                                                          pure context
                                                        else
                                                          pure (Value.kw "EXPRESSION")))
                                                      let a1 ← (do
                                                        let r ← (pure form)
                                                        pure Value.nil)
                                                      MapExpr_parse call [a0, a1])
                                                    MetaExpr_new call [a0, a1]))
                                                  pure ()
                                              else
                                                pure ()
                                              pure ret_7913
                                        else
                                          do
                                            let condv7918 ← (do
                                              let x ← (pure form)
                                              let b ← Clj.isInstance x "clojure.lang.ISeq"
                                              pure (Value.bool b))
                                            let condb7919 ← Clj.asBool condv7918
                                            if condb7919 then
                                              do
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                let a2 ← (pure name)
                                                Compiler_analyzeSeq call [a0, a1, a2]
                                            else
                                              do
                                                let condv7920 ← (do
                                                  let x ← (pure form)
                                                  let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                  pure (Value.bool b))
                                                let condb7921 ← Clj.asBool condv7920
                                                if condb7921 then
                                                  do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure form)
                                                    VectorExpr_parse call [a0, a1]
                                                else
                                                  do
                                                    let condv7922 ← (do
                                                      let x ← (pure form)
                                                      let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                      pure (Value.bool b))
                                                    let condb7923 ← Clj.asBool condv7922
                                                    if condb7923 then
                                                      do
                                                        let a0 ← (pure form)
                                                        ConstantExpr_new call [a0]
                                                    else
                                                      do
                                                        let condv7924 ← (do
                                                          let x ← (pure form)
                                                          let b ← Clj.isInstance x "clojure.lang.IType"
                                                          pure (Value.bool b))
                                                        let condb7925 ← Clj.asBool condv7924
                                                        if condb7925 then
                                                          do
                                                            let a0 ← (pure form)
                                                            ConstantExpr_new call [a0]
                                                        else
                                                          do
                                                            let condv7926 ← (do
                                                              let x ← (pure form)
                                                              let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                                                              pure (Value.bool b))
                                                            let condb7927 ← Clj.asBool condv7926
                                                            if condb7927 then
                                                              do
                                                                let a0 ← (pure context)
                                                                let a1 ← (pure form)
                                                                MapExpr_parse call [a0, a1]
                                                            else
                                                              do
                                                                let condv7928 ← (do
                                                                  let x ← (pure form)
                                                                  let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                                                                  pure (Value.bool b))
                                                                let condb7929 ← Clj.asBool condv7928
                                                                if condb7929 then
                                                                  do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (pure form)
                                                                    SetExpr_parse call [a0, a1]
                                                                else
                                                                  do
                                                                    let a0 ← (pure form)
                                                                    ConstantExpr_new call [a0]
  partial def Compiler_analyzeSeq (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler/analyzeSeq" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      let name := args.getD 2 Value.nil
      do
        let mut line := (← (pure (Value.long 0)))
        do
          let mut column := (← (pure (Value.long 0)))
          do
            let condv7972 ← ((do
              let andx7936 ← (do
              let a0 ← (pure Value.nil)
              let a1 ← (pure Value.nil)
              pure (Value.bool ((!Clj.identicalV a0 a1))))
              let andp7937 ← Clj.asBool andx7936
              if andp7937 then
                (do
                  let andy7938 ← (do
              let r ← (pure Value.nil)
              let a0 ← (pure (Value.kw "line"))
              Clj.containsV r a0)
                  let andq7939 ← Clj.asBool andy7938
                  pure (Value.bool andq7939))
              else pure (Value.bool false)))
            let condb7973 ← Clj.asBool condv7972
            if condb7973 then
              do
                line := (← (do
                  let r ← (pure Value.nil)
                  let a0 ← (pure (Value.kw "line"))
                  call r "valAt" [a0]))
                pure ()
            else
              pure ()
            do
              let condv7992 ← ((do
                let andx7974 ← (do
                let a0 ← (pure Value.nil)
                let a1 ← (pure Value.nil)
                pure (Value.bool ((!Clj.identicalV a0 a1))))
                let andp7975 ← Clj.asBool andx7974
                if andp7975 then
                  (do
                    let andy7976 ← (do
                let r ← (pure Value.nil)
                let a0 ← (pure (Value.kw "column"))
                Clj.containsV r a0)
                    let andq7977 ← Clj.asBool andy7976
                    pure (Value.bool andq7977))
                else pure (Value.bool false)))
              let condb7993 ← Clj.asBool condv7992
              if condb7993 then
                do
                  column := (← (do
                    let r ← (pure Value.nil)
                    let a0 ← (pure (Value.kw "column"))
                    call r "valAt" [a0]))
                  pure ()
              else
                pure ()
              do
                let _ ← (do
                  let a0 ← (do
                    let a0 ← (pure (Value.kw "line"))
                    let a1 ← (pure line)
                    let a2 ← (pure (Value.kw "column"))
                    let a3 ← (pure column)
                    pure (Value.mapv [(a0, a1), (a2, a3)]))
                  Clj.ARun.pushBindingsV a0)
                do
                  let mut op_7994 := (← (pure Value.nil))
                  do
                    let me ← (do
                      let a0 ← (pure form)
                      Compiler_macroexpand1 call [a0])
                    do
                      let condv8006 ← (do
                        let a0 ← (pure me)
                        let a1 ← (pure form)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb8007 ← Clj.asBool condv8006
                      if condb8007 then
                        do
                          let a0 ← (pure context)
                          let a1 ← (pure me)
                          let a2 ← (pure name)
                          Compiler_analyze_3 call [a0, a1, a2]
                      else
                        do
                          op_7994 := (← (do
                            let a0 ← (pure form)
                            Clj.firstV a0))
                          do
                            let condv8004 ← (do
                              let a0 ← (pure op_7994)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let condb8005 ← Clj.asBool condv8004
                            if condb8005 then
                              Clj.externalV "Java throw at line None"
                            else
                              do
                                let inline ← (pure Value.nil)
                                do
                                  let condv8000 ← (do
                                    let a0 ← (pure inline)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb8001 ← Clj.asBool condv8000
                                  if condb8001 then
                                    do
                                      let iform ← (do
                                        let r ← (pure inline)
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.nextV a0)
                                        Clj.xInvokeAnalyzed r a0)
                                      do
                                        let condv8002 ← (do
                                          let a0 ← (pure iform)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb8003 ← Clj.asBool condv8002
                                        if condb8003 then
                                          do
                                            let a0 ← (pure context)
                                            let a1 ← (do
                                              let a0 ← (pure form)
                                              let a1 ← (pure iform)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag")
                                            Compiler_analyze_2 call [a0, a1]
                                        else
                                          do
                                            let mut p_7995 := Value.nil
                                            do
                                              let condv7996 ← (do
                                                let r ← (pure op_7994)
                                                let a0 ← (pure (Value.sym "fn*"))
                                                Clj.equivV r a0)
                                              let condb7997 ← Clj.asBool condv7996
                                              if condb7997 then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure form)
                                                  let a2 ← (pure name)
                                                  FnExpr_parse call [a0, a1, a2]
                                              else
                                                do
                                                  p_7995 := (← (do
                                                    let a0 ← (pure op_7994)
                                                    match a0 with
                                                      | .sym "quote" => ConstantExprParser_new call []
                                                      | .sym "do" => BodyExprParser_new call []
                                                      | .sym "let*" => LetExprParser_new call []
                                                      | .sym "loop*" => LetExprParser_new call []
                                                      | .sym "if" => IfExprParser_new call []
                                                      | .sym "monitor-enter" => MonitorEnterExprParser_new call []
                                                      | .sym "monitor-exit" => MonitorExitExprParser_new call []
                                                      | .sym "throw" => ThrowExprParser_new call []
                                                      | .sym "try" => TryExprParser_new call []
                                                      | .sym "letfn*" => LetFnExprParser_new call []
                                                      | _ => pure Value.nil))
                                                  let condv7998 ← (do
                                                    let a0 ← (pure p_7995)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb7999 ← Clj.asBool condv7998
                                                  if condb7999 then
                                                    do
                                                      let r ← (pure p_7995)
                                                      let a0 ← (pure context)
                                                      let a1 ← (pure form)
                                                      call r "parse" [a0, a1]
                                                  else
                                                    do
                                                      let a0 ← (pure context)
                                                      let a1 ← (pure form)
                                                      InvokeExpr_parse call [a0, a1]
                                  else
                                    do
                                      let mut p_7995 := Value.nil
                                      do
                                        let condv7996 ← (do
                                          let r ← (pure op_7994)
                                          let a0 ← (pure (Value.sym "fn*"))
                                          Clj.equivV r a0)
                                        let condb7997 ← Clj.asBool condv7996
                                        if condb7997 then
                                          do
                                            let a0 ← (pure context)
                                            let a1 ← (pure form)
                                            let a2 ← (pure name)
                                            FnExpr_parse call [a0, a1, a2]
                                        else
                                          do
                                            p_7995 := (← (do
                                              let a0 ← (pure op_7994)
                                              match a0 with
                                                | .sym "quote" => ConstantExprParser_new call []
                                                | .sym "do" => BodyExprParser_new call []
                                                | .sym "let*" => LetExprParser_new call []
                                                | .sym "loop*" => LetExprParser_new call []
                                                | .sym "if" => IfExprParser_new call []
                                                | .sym "monitor-enter" => MonitorEnterExprParser_new call []
                                                | .sym "monitor-exit" => MonitorExitExprParser_new call []
                                                | .sym "throw" => ThrowExprParser_new call []
                                                | .sym "try" => TryExprParser_new call []
                                                | .sym "letfn*" => LetFnExprParser_new call []
                                                | _ => pure Value.nil))
                                            let condv7998 ← (do
                                              let a0 ← (pure p_7995)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb7999 ← Clj.asBool condv7998
                                            if condb7999 then
                                              do
                                                let r ← (pure p_7995)
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                call r "parse" [a0, a1]
                                            else
                                              do
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                InvokeExpr_parse call [a0, a1]
  partial def Compiler_resolveIn (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler/resolveIn" args.length)
    else
      let n := args.getD 0 Value.nil
      let sym := args.getD 1 Value.nil
      let allowPrivate := args.getD 2 Value.nil
      do
        let condv8008 ← (do
          let a0 ← (do
            let r ← (pure sym)
            pure (Clj.symbolField r "ns"))
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
        let condb8009 ← Clj.asBool condv8008
        if condb8009 then
          do
            let ns ← (do
              let a0 ← (pure n)
              let a1 ← (pure sym)
              Clj.externalV "unmodeled static: clojure.lang.Compiler/namespaceFor")
            do
              let condv8022 ← (do
                let a0 ← (pure ns)
                let a1 ← (pure Value.nil)
                pure (Value.bool (Clj.identicalV a0 a1)))
              let condb8023 ← Clj.asBool condv8022
              if condb8023 then
                do
                  let ac ← (do
                    let a0 ← (pure sym)
                    Clj.externalV "unmodeled static: clojure.lang.Compiler.HostExpr/maybeArrayClass")
                  do
                    let condv8024 ← (do
                      let a0 ← (pure ac)
                      let a1 ← (pure Value.nil)
                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let condb8025 ← Clj.asBool condv8024
                    if condb8025 then
                      pure ac
                    else
                      Clj.externalV "Java throw at line None"
              else
                do
                  let v ← (do
                    let r ← (pure ns)
                    let a0 ← (do
                      let a0 ← (do
                        let r ← (pure sym)
                        pure (Clj.symbolField r "name"))
                      Clj.externalV "unmodeled static: clojure.lang.Symbol/intern")
                    Clj.ARun.nsGetMappingV r a0)
                  do
                    let condv8010 ← (do
                      let a0 ← (pure v)
                      let a1 ← (pure Value.nil)
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb8011 ← Clj.asBool condv8010
                    if condb8011 then
                      Clj.externalV "Java throw at line None"
                    else
                      do
                        let condv8020 ← ((do
                          let andx8016 ← ((do
                          let andx8012 ← (do
                          let a0 ← (do
                            let o ← (pure v)
                            Clj.jfield o "ns")
                          let a1 ← (Clj.ARun.getCurrentNS)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let andp8013 ← Clj.asBool andx8012
                          if andp8013 then
                            (do
                              let andy8014 ← (do
                          let x ← (do
                            let r ← (pure v)
                            let p ← Clj.jfield r "isPublic"
                            pure (match p with | .bool b => Value.bool b | _ => Value.bool true))
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                              let andq8015 ← Clj.asBool andy8014
                              pure (Value.bool andq8015))
                          else pure (Value.bool false)))
                          let andp8017 ← Clj.asBool andx8016
                          if andp8017 then
                            (do
                              let andy8018 ← (do
                          let x ← (pure allowPrivate)
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                              let andq8019 ← Clj.asBool andy8018
                              pure (Value.bool andq8019))
                          else pure (Value.bool false)))
                        let condb8021 ← Clj.asBool condv8020
                        if condb8021 then
                          Clj.externalV "Java throw at line None"
                        else
                          pure v
        else
          do
            let condv8030 ← ((do
              let andx8026 ← (do
              let a0 ← (do
                let r ← (do
                  let r ← (pure sym)
                  pure (Clj.symbolField r "name"))
                let a0 ← (pure (Value.long 46))
                let i ← Clj.asLong a0
                pure (Value.long (Clj.stringIndexOfChar (Clj.valueString r) i)))
              let a1 ← (pure (Value.long 0))
              Clj.gt a0 a1)
              let andp8027 ← Clj.asBool andx8026
              if andp8027 then
                pure (Value.bool true)
              else
                (do
                  let andy8028 ← (do
              let a0 ← (do
                let r ← (do
                  let r ← (pure sym)
                  pure (Clj.symbolField r "name"))
                let a0 ← (pure (Value.long 0))
                let i ← Clj.asLong a0
                pure (Value.long (Clj.stringCharAt (Clj.valueString r) i)))
              let a1 ← (pure (Value.long 91))
              pure (Value.bool (Clj.identicalV a0 a1)))
                  let andq8029 ← Clj.asBool andy8028
                  pure (Value.bool andq8029))))
            let condb8031 ← Clj.asBool condv8030
            if condb8031 then
              do
                let a0 ← (do
                  let r ← (pure sym)
                  pure (Clj.symbolField r "name"))
                Clj.externalV "unmodeled static: clojure.lang.RT/classForName"
            else
              do
                let condv8032 ← (do
                  let r ← (pure sym)
                  let a0 ← (pure (Value.sym "ns"))
                  Clj.equivV r a0)
                let condb8033 ← Clj.asBool condv8032
                if condb8033 then
                  Clj.externalV "unmodeled static field: clojure.lang.RT/NS_VAR"
                else
                  do
                    let condv8034 ← (do
                      let r ← (pure sym)
                      let a0 ← (pure (Value.sym "in-ns"))
                      Clj.equivV r a0)
                    let condb8035 ← Clj.asBool condv8034
                    if condb8035 then
                      Clj.externalV "unmodeled static field: clojure.lang.RT/IN_NS_VAR"
                    else
                      do
                        let condv8040 ← (do
                          let a0 ← (pure sym)
                          let a1 ← (do
                            let r ← (pure (Value.jobj "clojure.lang.Var" []))
                            Clj.jfield r "root")
                          Clj.equivV a0 a1)
                        let condb8041 ← Clj.asBool condv8040
                        if condb8041 then
                          do
                            let r ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/COMPILE_STUB_CLASS")
                            Clj.jfield r "root"
                        else
                          do
                            let o ← (do
                              let r ← (pure n)
                              let a0 ← (pure sym)
                              Clj.ARun.nsGetMappingV r a0)
                            do
                              let condv8036 ← (do
                                let a0 ← (pure o)
                                let a1 ← (pure Value.nil)
                                pure (Value.bool (Clj.identicalV a0 a1)))
                              let condb8037 ← Clj.asBool condv8036
                              if condb8037 then
                                do
                                  let condv8038 ← (do
                                    let a0 ← (do
                                      let r ← (Clj.externalV "unmodeled static field: clojure.lang.RT/ALLOW_UNRESOLVED_VARS")
                                      pure Value.nil)
                                    pure (Value.bool (Clj.truthy a0)))
                                  let condb8039 ← Clj.asBool condv8038
                                  if condb8039 then
                                    pure sym
                                  else
                                    Clj.externalV "Java throw at line None"
                              else
                                pure o
  partial def Compiler_analyze_2 (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler/analyze" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let a0 ← (pure context)
        let a1 ← (pure form)
        let a2 ← (pure Value.nil)
        Compiler_analyze_3 call [a0, a1, a2]
  partial def Compiler_isSpecial (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler/isSpecial" args.length)
    else
      let sym := args.getD 0 Value.nil
      do
        let r ← (pure (Value.mapv [(Value.sym "quote", Value.nil), (Value.sym "do", Value.nil), (Value.sym "if", Value.nil), (Value.sym "let*", Value.nil), (Value.sym "loop*", Value.nil), (Value.sym "fn*", Value.nil), (Value.sym "def", Value.nil), (Value.sym "var", Value.nil), (Value.sym "set!", Value.nil), (Value.sym "new", Value.nil), (Value.sym ".", Value.nil), (Value.sym "throw", Value.nil), (Value.sym "try", Value.nil), (Value.sym "monitor-enter", Value.nil), (Value.sym "monitor-exit", Value.nil), (Value.sym "import", Value.nil), (Value.sym "reify", Value.nil), (Value.sym "deftype*", Value.nil), (Value.sym "case*", Value.nil), (Value.sym "letfn*", Value.nil), (Value.sym "recur", Value.nil)]))
        let a0 ← (pure sym)
        Clj.containsV r a0
  partial def Compiler_isMacro (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler/isMacro" args.length)
    else
      let op := args.getD 0 Value.nil
      do
        let condv8066 ← ((do
          let andx8042 ← (do
          let x ← (pure op)
          let b ← Clj.isInstance x "clojure.lang.Symbol"
          pure (Value.bool b))
          let andp8043 ← Clj.asBool andx8042
          if andp8043 then
            (do
              let andy8044 ← (do
          let a0 ← (do
            let a0 ← (pure op)
            Clj.ARun.referenceLocalV a0)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
              let andq8045 ← Clj.asBool andy8044
              pure (Value.bool andq8045))
          else pure (Value.bool false)))
        let condb8067 ← Clj.asBool condv8066
        if condb8067 then
          pure Value.nil
        else
          do
            let condv8050 ← ((do
              let andx8046 ← (do
              let x ← (pure op)
              let b ← Clj.isInstance x "clojure.lang.Symbol"
              pure (Value.bool b))
              let andp8047 ← Clj.asBool andx8046
              if andp8047 then
                pure (Value.bool true)
              else
                (do
                  let andy8048 ← (do
              let x ← (pure op)
              let b ← Clj.isInstance x "clojure.lang.Var"
              pure (Value.bool b))
                  let andq8049 ← Clj.asBool andy8048
                  pure (Value.bool andq8049))))
            let condb8051 ← Clj.asBool condv8050
            if condb8051 then
              do
                let v ← ((do
                  let condx8052 ← (do
                  let x ← (pure op)
                  let b ← Clj.isInstance x "clojure.lang.Var"
                  pure (Value.bool b))
                  let condp8053 ← Clj.asBool condx8052
                  if condp8053 then
                    pure op
                  else
                    do
                      let a0 ← (pure op)
                      let a1 ← (pure (Value.bool false))
                      let a2 ← (pure (Value.bool false))
                      Clj.ARun.lookupVarV a0))
                do
                  let condv8058 ← ((do
                    let andx8054 ← (do
                    let a0 ← (pure v)
                    let a1 ← (pure Value.nil)
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let andp8055 ← Clj.asBool andx8054
                    if andp8055 then
                      (do
                        let andy8056 ← (do
                    let r ← (pure v)
                    Clj.jfield r "macro")
                        let andq8057 ← Clj.asBool andy8056
                        pure (Value.bool andq8057))
                    else pure (Value.bool false)))
                  let condb8059 ← Clj.asBool condv8058
                  if condb8059 then
                    do
                      let condv8064 ← ((do
                        let andx8060 ← (do
                        let a0 ← (do
                          let o ← (pure v)
                          Clj.jfield o "ns")
                        let a1 ← (Clj.ARun.getCurrentNS)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let andp8061 ← Clj.asBool andx8060
                        if andp8061 then
                          (do
                            let andy8062 ← (do
                        let x ← (do
                          let r ← (pure v)
                          let p ← Clj.jfield r "isPublic"
                          pure (match p with | .bool b => Value.bool b | _ => Value.bool true))
                        let b ← Clj.asBool x
                        pure (Value.bool (!b)))
                            let andq8063 ← Clj.asBool andy8062
                            pure (Value.bool andq8063))
                        else pure (Value.bool false)))
                      let condb8065 ← Clj.asBool condv8064
                      if condb8065 then
                        Clj.externalV "Java throw at line None"
                      else
                        pure v
                  else
                    pure Value.nil
            else
              pure Value.nil
  partial def Compiler_macroexpand1 (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler/macroexpand1" args.length)
    else
      let x := args.getD 0 Value.nil
      do
        let condv8068 ← (do
          let x ← (pure x)
          let b ← Clj.isInstance x "clojure.lang.ISeq"
          pure (Value.bool b))
        let condb8069 ← Clj.asBool condv8068
        if condb8069 then
          do
            let form ← (pure x)
            do
              let op ← (do
                let a0 ← (pure form)
                Clj.firstV a0)
              do
                let condv8092 ← (do
                  let a0 ← (pure op)
                  Compiler_isSpecial call [a0])
                let condb8093 ← Clj.asBool condv8092
                if condb8093 then
                  pure x
                else
                  do
                    let v ← (do
                      let a0 ← (pure op)
                      Compiler_isMacro call [a0])
                    do
                      let condv8070 ← (do
                        let a0 ← (pure v)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb8071 ← Clj.asBool condv8070
                      if condb8071 then
                        do
                          let _ ← (pure Value.nil)
                          do
                            let args ← (do
                              let a0 ← (pure form)
                              let a1 ← (do
                                let a0 ← (Clj.ARun.getLocalEnv)
                                let a1 ← (do
                                  let r ← (pure form)
                                  Clj.nextV r)
                                Clj.consV a0 a1)
                              Clj.consV a0 a1)
                            do
                              let mut exp := (← (do
                                let r ← (pure v)
                                let a0 ← (pure args)
                                Clj.xInvokeAnalyzed r a0))
                              do
                                let tag ← (pure Value.nil)
                                do
                                  let condv8076 ← ((do
                                    let andx8072 ← (do
                                    let a0 ← (pure tag)
                                    pure (Value.bool (Clj.truthy a0)))
                                    let andp8073 ← Clj.asBool andx8072
                                    if andp8073 then
                                      (do
                                        let andy8074 ← (do
                                    let x ← (do
                                      let r ← (pure tag)
                                      let a0 ← (pure Value.nil)
                                      Clj.equivV r a0)
                                    let b ← Clj.asBool x
                                    pure (Value.bool (!b)))
                                        let andq8075 ← Clj.asBool andy8074
                                        pure (Value.bool andq8075))
                                    else pure (Value.bool false)))
                                  let condb8077 ← Clj.asBool condv8076
                                  if condb8077 then
                                    do
                                      exp := (← (do
                                        let r ← (do
                                          let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/IDENTITY")
                                          let a1 ← (pure exp)
                                          Clj.listV [a0, a1])
                                        pure r))
                                      pure ()
                                  else
                                    pure ()
                                  pure exp
                      else
                        do
                          let condv8078 ← (do
                            let x ← (pure op)
                            let b ← Clj.isInstance x "clojure.lang.Symbol"
                            pure (Value.bool b))
                          let condb8079 ← Clj.asBool condv8078
                          if condb8079 then
                            do
                              let sym ← (pure op)
                              do
                                let sname ← (do
                                  let r ← (pure sym)
                                  pure (Clj.symbolField r "name"))
                                do
                                  let condv8084 ← ((do
                                    let andx8080 ← (do
                                    let a0 ← (do
                                      let r ← (do
                                        let r ← (pure sym)
                                        pure (Clj.symbolField r "name"))
                                      let a0 ← (pure (Value.long 0))
                                      let i ← Clj.asLong a0
                                      pure (Value.long (Clj.stringCharAt (Clj.valueString r) i)))
                                    let a1 ← (pure (Value.long 46))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let andp8081 ← Clj.asBool andx8080
                                    if andp8081 then
                                      (do
                                        let andy8082 ← (do
                                    let a0 ← (do
                                      let r ← (pure sym)
                                      pure (Clj.symbolField r "ns"))
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let andq8083 ← Clj.asBool andy8082
                                        pure (Value.bool andq8083))
                                    else pure (Value.bool false)))
                                  let condb8085 ← Clj.asBool condv8084
                                  if condb8085 then
                                    do
                                      let condv8088 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.externalV "unmodeled static: clojure.lang.RT/length")
                                        let a1 ← (pure (Value.long 2))
                                        Clj.lt a0 a1)
                                      let condb8089 ← Clj.asBool condv8088
                                      if condb8089 then
                                        Clj.externalV "Java throw at line None"
                                      else
                                        do
                                          let meth ← (do
                                            let a0 ← (do
                                              let r ← (pure sname)
                                              let a0 ← (pure (Value.long 1))
                                              call r "substring" [a0])
                                            Clj.externalV "unmodeled static: clojure.lang.Symbol/intern")
                                          do
                                            let mut target := (← (do
                                              let a0 ← (pure form)
                                              Clj.secondV a0))
                                            do
                                              let condv8086 ← (do
                                                let a0 ← (pure Value.nil)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb8087 ← Clj.asBool condv8086
                                              if condb8087 then
                                                do
                                                  target := (← (do
                                                    let r ← (do
                                                      let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/IDENTITY")
                                                      let a1 ← (pure target)
                                                      Clj.listV [a0, a1])
                                                    pure r))
                                                  pure ()
                                              else
                                                pure ()
                                              do
                                                let a0 ← (pure form)
                                                let a1 ← (do
                                                  let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/DOT")
                                                  let a1 ← (pure target)
                                                  let a2 ← (pure meth)
                                                  let a3 ← (do
                                                    let r ← (do
                                                      let r ← (pure form)
                                                      Clj.nextV r)
                                                    Clj.nextV r)
                                                  Clj.externalV "unmodeled static: clojure.lang.RT/listStar")
                                                Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag"
                                  else
                                    do
                                      let idx ← (do
                                        let r ← (pure sname)
                                        let a0 ← (pure (Value.long 46))
                                        let i ← Clj.asLong a0
                                        pure (Value.long (Clj.stringLastIndexOf (Clj.valueString r) i)))
                                      do
                                        let condv8090 ← (do
                                          let a0 ← (pure idx)
                                          let a1 ← (do
                                            let a0 ← (do
                                              let r ← (pure sname)
                                              Clj.javaCountV r)
                                            let a1 ← (pure (Value.long 1))
                                            Clj.intSub a0 a1)
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                        let condb8091 ← Clj.asBool condv8090
                                        if condb8091 then
                                          do
                                            let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/NEW")
                                            let a1 ← (do
                                              let a0 ← (do
                                                let r ← (pure sname)
                                                let a0 ← (pure (Value.long 0))
                                                let a1 ← (pure idx)
                                                call r "substring" [a0, a1])
                                              Clj.externalV "unmodeled static: clojure.lang.Symbol/intern")
                                            let a2 ← (do
                                              let r ← (pure form)
                                              Clj.nextV r)
                                            Clj.externalV "unmodeled static: clojure.lang.RT/listStar"
                                        else
                                          pure x
                          else
                            pure x
        else
          pure x
  partial def Compiler_macroexpand (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler/macroexpand" args.length)
    else
      let form := args.getD 0 Value.nil
      do
        let exf ← (do
          let a0 ← (pure form)
          Compiler_macroexpand1 call [a0])
        do
          let condv8094 ← (do
            let a0 ← (pure exf)
            let a1 ← (pure form)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb8095 ← Clj.asBool condv8094
          if condb8095 then
            do
              let a0 ← (pure exf)
              Compiler_macroexpand call [a0]
          else
            pure form
  partial def Compiler_analyzeSymbol (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler/analyzeSymbol" args.length)
    else
      let sym := args.getD 0 Value.nil
      do
        let tag ← (pure Value.nil)
        do
          let condv8106 ← (do
            let a0 ← (do
              let r ← (pure sym)
              pure (Clj.symbolField r "ns"))
            let a1 ← (pure Value.nil)
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb8107 ← Clj.asBool condv8106
          if condb8107 then
            do
              let b ← (do
                let a0 ← (pure sym)
                Clj.ARun.referenceLocalV a0)
              do
                let condv8108 ← (do
                  let a0 ← (pure b)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                let condb8109 ← Clj.asBool condv8108
                if condb8109 then
                  do
                    let a0 ← (pure b)
                    let a1 ← (pure tag)
                    pure (Value.jobj "clojure.lang.Compiler.LocalBindingExpr" [("b", a0), ("tag", a1)])
                else
                  do
                    let o ← (do
                      let a0 ← (pure sym)
                      Compiler_resolve call [a0])
                    do
                      let condv8096 ← (do
                        let x ← (pure o)
                        let b ← Clj.isInstance x "clojure.lang.Var"
                        pure (Value.bool b))
                      let condb8097 ← Clj.asBool condv8096
                      if condb8097 then
                        do
                          let v ← (pure o)
                          do
                            let condv8100 ← (do
                              let a0 ← (do
                                let a0 ← (pure v)
                                Compiler_isMacro call [a0])
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let condb8101 ← Clj.asBool condv8100
                            if condb8101 then
                              Clj.externalV "Java throw at line None"
                            else
                              do
                                let condv8098 ← (do
                                  let a0 ← (do
                                    let a0 ← (do
                                      let r ← (pure v)
                                      pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                    Clj.getV a0 a1)
                                  pure (Value.bool (Clj.truthy a0)))
                                let condb8099 ← Clj.asBool condv8098
                                if condb8099 then
                                  do
                                    let a0 ← (pure (Value.kw "EXPRESSION"))
                                    let a1 ← (do
                                      let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/QUOTE")
                                      let a1 ← (do
                                        let r ← (pure v)
                                        Clj.jfield r "root")
                                      Clj.listV [a0, a1])
                                    Compiler_analyze_2 call [a0, a1]
                                else
                                  do
                                    let _ ← (do
                                      let a0 ← (pure v)
                                      Clj.externalV "unmodeled static: clojure.lang.Compiler/registerVar")
                                    Clj.externalV "unmodeled new: clojure.lang.Compiler.VarExpr"
                      else
                        do
                          let condv8102 ← (do
                            let x ← (pure o)
                            let b ← Clj.isInstance x "java.lang.Class"
                            pure (Value.bool b))
                          let condb8103 ← Clj.asBool condv8102
                          if condb8103 then
                            do
                              let a0 ← (pure o)
                              ConstantExpr_new call [a0]
                          else
                            do
                              let condv8104 ← (do
                                let x ← (pure o)
                                let b ← Clj.isInstance x "clojure.lang.Symbol"
                                pure (Value.bool b))
                              let condb8105 ← Clj.asBool condv8104
                              if condb8105 then
                                Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                              else
                                Clj.externalV "Java throw at line None"
          else
            do
              let condv8114 ← ((do
                let andx8110 ← (do
                let a0 ← (do
                  let a0 ← (pure sym)
                  Clj.externalV "unmodeled static: clojure.lang.Compiler/namespaceFor")
                let a1 ← (pure Value.nil)
                pure (Value.bool (Clj.identicalV a0 a1)))
                let andp8111 ← Clj.asBool andx8110
                if andp8111 then
                  (do
                    let andy8112 ← (do
                let x ← (do
                  let a0 ← (do
                    let r ← (pure sym)
                    pure (Clj.symbolField r "name"))
                  Clj.externalV "unmodeled static: clojure.lang.Util/isPosDigit")
                let b ← Clj.asBool x
                pure (Value.bool (!b)))
                    let andq8113 ← Clj.asBool andy8112
                    pure (Value.bool andq8113))
                else pure (Value.bool false)))
              let condb8115 ← Clj.asBool condv8114
              if condb8115 then
                do
                  let nsSym ← (do
                    let a0 ← (do
                      let r ← (pure sym)
                      pure (Clj.symbolField r "ns"))
                    Clj.externalV "unmodeled static: clojure.lang.Symbol/intern")
                  do
                    let c ← (pure Value.nil)
                    do
                      let condv8116 ← (do
                        let a0 ← (pure c)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb8117 ← Clj.asBool condv8116
                      if condb8117 then
                        do
                          let condv8118 ← (do
                            let a0 ← (do
                              let a0 ← (pure c)
                              let a1 ← (do
                                let r ← (pure sym)
                                pure (Clj.symbolField r "name"))
                              let a2 ← (pure (Value.bool true))
                              Clj.externalV "unmodeled static: clojure.lang.Reflector/getField")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb8119 ← Clj.asBool condv8118
                          if condb8119 then
                            do
                              let maybeOverloads ← (do
                                let a0 ← (pure c)
                                let a1 ← (do
                                  let r ← (pure sym)
                                  pure (Clj.symbolField r "name"))
                                let a2 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/STATIC")
                                Clj.externalV "unmodeled static: clojure.lang.Compiler.QualifiedMethodExpr/methodOverloads")
                              do
                                let condv8120 ← (do
                                  let r ← (pure maybeOverloads)
                                  Clj.listEmptyV r)
                                let condb8121 ← Clj.asBool condv8120
                                if condb8121 then
                                  Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticFieldExpr"
                                else
                                  Clj.externalV "unmodeled new: clojure.lang.Compiler.QualifiedMethodExpr"
                          else
                            Clj.externalV "unmodeled new: clojure.lang.Compiler.QualifiedMethodExpr"
                      else
                        do
                          let o ← (do
                            let a0 ← (pure sym)
                            Compiler_resolve call [a0])
                          do
                            let condv8096 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "clojure.lang.Var"
                              pure (Value.bool b))
                            let condb8097 ← Clj.asBool condv8096
                            if condb8097 then
                              do
                                let v ← (pure o)
                                do
                                  let condv8100 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure v)
                                      Compiler_isMacro call [a0])
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb8101 ← Clj.asBool condv8100
                                  if condb8101 then
                                    Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let condv8098 ← (do
                                        let a0 ← (do
                                          let a0 ← (do
                                            let r ← (pure v)
                                            pure Value.nil)
                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                          Clj.getV a0 a1)
                                        pure (Value.bool (Clj.truthy a0)))
                                      let condb8099 ← Clj.asBool condv8098
                                      if condb8099 then
                                        do
                                          let a0 ← (pure (Value.kw "EXPRESSION"))
                                          let a1 ← (do
                                            let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/QUOTE")
                                            let a1 ← (do
                                              let r ← (pure v)
                                              Clj.jfield r "root")
                                            Clj.listV [a0, a1])
                                          Compiler_analyze_2 call [a0, a1]
                                      else
                                        do
                                          let _ ← (do
                                            let a0 ← (pure v)
                                            Clj.externalV "unmodeled static: clojure.lang.Compiler/registerVar")
                                          Clj.externalV "unmodeled new: clojure.lang.Compiler.VarExpr"
                            else
                              do
                                let condv8102 ← (do
                                  let x ← (pure o)
                                  let b ← Clj.isInstance x "java.lang.Class"
                                  pure (Value.bool b))
                                let condb8103 ← Clj.asBool condv8102
                                if condb8103 then
                                  do
                                    let a0 ← (pure o)
                                    ConstantExpr_new call [a0]
                                else
                                  do
                                    let condv8104 ← (do
                                      let x ← (pure o)
                                      let b ← Clj.isInstance x "clojure.lang.Symbol"
                                      pure (Value.bool b))
                                    let condb8105 ← Clj.asBool condv8104
                                    if condb8105 then
                                      Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                                    else
                                      Clj.externalV "Java throw at line None"
              else
                do
                  let o ← (do
                    let a0 ← (pure sym)
                    Compiler_resolve call [a0])
                  do
                    let condv8096 ← (do
                      let x ← (pure o)
                      let b ← Clj.isInstance x "clojure.lang.Var"
                      pure (Value.bool b))
                    let condb8097 ← Clj.asBool condv8096
                    if condb8097 then
                      do
                        let v ← (pure o)
                        do
                          let condv8100 ← (do
                            let a0 ← (do
                              let a0 ← (pure v)
                              Compiler_isMacro call [a0])
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb8101 ← Clj.asBool condv8100
                          if condb8101 then
                            Clj.externalV "Java throw at line None"
                          else
                            do
                              let condv8098 ← (do
                                let a0 ← (do
                                  let a0 ← (do
                                    let r ← (pure v)
                                    pure Value.nil)
                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                  Clj.getV a0 a1)
                                pure (Value.bool (Clj.truthy a0)))
                              let condb8099 ← Clj.asBool condv8098
                              if condb8099 then
                                do
                                  let a0 ← (pure (Value.kw "EXPRESSION"))
                                  let a1 ← (do
                                    let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/QUOTE")
                                    let a1 ← (do
                                      let r ← (pure v)
                                      Clj.jfield r "root")
                                    Clj.listV [a0, a1])
                                  Compiler_analyze_2 call [a0, a1]
                              else
                                do
                                  let _ ← (do
                                    let a0 ← (pure v)
                                    Clj.externalV "unmodeled static: clojure.lang.Compiler/registerVar")
                                  Clj.externalV "unmodeled new: clojure.lang.Compiler.VarExpr"
                    else
                      do
                        let condv8102 ← (do
                          let x ← (pure o)
                          let b ← Clj.isInstance x "java.lang.Class"
                          pure (Value.bool b))
                        let condb8103 ← Clj.asBool condv8102
                        if condb8103 then
                          do
                            let a0 ← (pure o)
                            ConstantExpr_new call [a0]
                        else
                          do
                            let condv8104 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "clojure.lang.Symbol"
                              pure (Value.bool b))
                            let condb8105 ← Clj.asBool condv8104
                            if condb8105 then
                              Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                            else
                              Clj.externalV "Java throw at line None"
  partial def Compiler_resolve (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler/resolve" args.length)
    else
      let sym := args.getD 0 Value.nil
      do
        let a0 ← (Clj.ARun.getCurrentNS)
        let a1 ← (pure sym)
        let a2 ← (pure (Value.bool false))
        Compiler_resolveIn call [a0, a1, a2]
end

def staticField (key : String) : Option Value :=
  match key with
  | "clojure.lang.Compiler/MAX_POSITIONAL_ARITY" => some (Value.long 20)
  | _ => none

def superOf : String → Option String
  | "clojure.lang.Compiler.KeywordExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.NumberExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.ConstantExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.NilExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.BooleanExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.StringExpr" => some "clojure.lang.Compiler.LiteralExpr"
  | "clojure.lang.Compiler.FnExpr" => some "clojure.lang.Compiler.ObjExpr"
  | "clojure.lang.Compiler.FnMethod" => some "clojure.lang.Compiler.ObjMethod"
  | _ => none

partial def javaCallAt (call : Value → String → List Value → ARun Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (ARun Value) :=
  match cls, name with
  | "clojure.lang.Compiler.DefExpr", "emit" => some (DefExpr_emit call recv args)
  | "clojure.lang.Compiler.KeywordExpr", "val" => some (KeywordExpr_val call recv args)
  | "clojure.lang.Compiler.KeywordExpr", "emit" => some (KeywordExpr_emit call recv args)
  | "clojure.lang.Compiler.LiteralExpr", "eval" => some (LiteralExpr_eval call recv args)
  | "clojure.lang.Compiler.NumberExpr", "val" => some (NumberExpr_val call recv args)
  | "clojure.lang.Compiler.NumberExpr", "emit" => some (NumberExpr_emit call recv args)
  | "clojure.lang.Compiler.ConstantExpr", "val" => some (ConstantExpr_val call recv args)
  | "clojure.lang.Compiler.ConstantExpr", "emit" => some (ConstantExpr_emit call recv args)
  | "clojure.lang.Compiler.ConstantExpr.Parser", "parse" => some (ConstantExprParser_parse call recv args)
  | "clojure.lang.Compiler.NilExpr", "val" => some (NilExpr_val call recv args)
  | "clojure.lang.Compiler.NilExpr", "emit" => some (NilExpr_emit call recv args)
  | "clojure.lang.Compiler.BooleanExpr", "val" => some (BooleanExpr_val call recv args)
  | "clojure.lang.Compiler.BooleanExpr", "emit" => some (BooleanExpr_emit call recv args)
  | "clojure.lang.Compiler.StringExpr", "val" => some (StringExpr_val call recv args)
  | "clojure.lang.Compiler.StringExpr", "emit" => some (StringExpr_emit call recv args)
  | "clojure.lang.Compiler.MonitorEnterExpr.Parser", "parse" => some (MonitorEnterExprParser_parse call recv args)
  | "clojure.lang.Compiler.MonitorExitExpr.Parser", "parse" => some (MonitorExitExprParser_parse call recv args)
  | "clojure.lang.Compiler.TryExpr", "emit" => some (TryExpr_emit call recv args)
  | "clojure.lang.Compiler.TryExpr.Parser", "parse" => some (TryExprParser_parse call recv args)
  | "clojure.lang.Compiler.ThrowExpr.Parser", "parse" => some (ThrowExprParser_parse call recv args)
  | "clojure.lang.Compiler.MetaExpr", "eval" => some (MetaExpr_eval call recv args)
  | "clojure.lang.Compiler.IfExpr", "eval" => some (IfExpr_eval call recv args)
  | "clojure.lang.Compiler.IfExpr", "emit" => some (IfExpr_emit call recv args)
  | "clojure.lang.Compiler.IfExpr", "doEmit" => some (IfExpr_doEmit call recv args)
  | "clojure.lang.Compiler.IfExpr.Parser", "parse" => some (IfExprParser_parse call recv args)
  | "clojure.lang.Compiler.EmptyExpr", "eval" => some (EmptyExpr_eval call recv args)
  | "clojure.lang.Compiler.EmptyExpr", "emit" => some (EmptyExpr_emit call recv args)
  | "clojure.lang.Compiler.ListExpr", "eval" => some (ListExpr_eval call recv args)
  | "clojure.lang.Compiler.ListExpr", "emit" => some (ListExpr_emit call recv args)
  | "clojure.lang.Compiler.MapExpr", "eval" => some (MapExpr_eval call recv args)
  | "clojure.lang.Compiler.MapExpr", "emit" => some (MapExpr_emit call recv args)
  | "clojure.lang.Compiler.SetExpr", "eval" => some (SetExpr_eval call recv args)
  | "clojure.lang.Compiler.SetExpr", "emit" => some (SetExpr_emit call recv args)
  | "clojure.lang.Compiler.VectorExpr", "eval" => some (VectorExpr_eval call recv args)
  | "clojure.lang.Compiler.VectorExpr", "emit" => some (VectorExpr_emit call recv args)
  | "clojure.lang.Compiler.InvokeExpr", "eval" => some (InvokeExpr_eval call recv args)
  | "clojure.lang.Compiler.InvokeExpr", "emit" => some (InvokeExpr_emit call recv args)
  | "clojure.lang.Compiler.InvokeExpr", "emitArgsAndCall" => some (InvokeExpr_emitArgsAndCall call recv args)
  | "clojure.lang.Compiler.BodyExpr", "eval" => some (BodyExpr_eval call recv args)
  | "clojure.lang.Compiler.BodyExpr", "emit" => some (BodyExpr_emit call recv args)
  | "clojure.lang.Compiler.BodyExpr.Parser", "parse" => some (BodyExprParser_parse call recv args)
  | "clojure.lang.Compiler.BindingInit", "binding" => some (BindingInit_binding call recv args)
  | "clojure.lang.Compiler.BindingInit", "init" => some (BindingInit_init call recv args)
  | "clojure.lang.Compiler.LetFnExpr", "emit" => some (LetFnExpr_emit call recv args)
  | "clojure.lang.Compiler.LetFnExpr.Parser", "parse" => some (LetFnExprParser_parse call recv args)
  | "clojure.lang.Compiler.LetExpr", "emit" => some (LetExpr_emit call recv args)
  | "clojure.lang.Compiler.LetExpr", "doEmit" => some (LetExpr_doEmit call recv args)
  | "clojure.lang.Compiler.LetExpr.Parser", "parse" => some (LetExprParser_parse call recv args)
  | "clojure.lang.Compiler.ObjExpr", "emit" =>
      some (Clj.ARun.asmInvoke "initEmit" [])
  | "clojure.lang.Compiler.ObjExpr", "emitLetFnInits" =>
      some (Clj.ARun.asmInvoke "emitLetFnInits" [])
  | "clojure.lang.Compiler.FnExpr", "eval" =>
      some (pure (Value.jobj "clj.lean.FnExprClosure" [("expr", recv), ("env", Value.vec [])]))
  | _, _ =>
      match superOf cls with
      | some s => javaCallAt call s recv name args
      | none => none

def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : ARun Value :=
  match fuel with
  | 0 => ARun.err .fuel
  | n + 1 =>
      let call := javaCall n
      match recv with
      | .jobj cls _ =>
          match javaCallAt call cls recv name args with
          | some r => r
          | none => ARun.err (.external s!"unmodeled Java method {cls}/{name}")
      | _ => ARun.err (.type s!"Java call on non-object: {repr recv} / {name}")

end CompilerAnalyzeGen
