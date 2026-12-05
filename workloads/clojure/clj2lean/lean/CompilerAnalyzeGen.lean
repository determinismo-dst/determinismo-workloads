import Clj

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace CompilerAnalyzeGen

open Clj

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
          let condv27 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb28 ← Clj.asBool condv27
          if condb28 then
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
                  let condv29 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (pure args_)
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb30 ← Clj.asBool condv29
                  if condb30 then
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
        let condv31 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "STATEMENT"))
          pure (Value.bool ((!Clj.identicalV a0 a1))))
        let condb32 ← Clj.asBool condv31
        if condb32 then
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
        let condv41 ← ((do
          let andx37 ← ((do
          let andx33 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Integer"
          pure (Value.bool b))
          let andp34 ← Clj.asBool andx33
          if andp34 then
            pure (Value.bool true)
          else
            (do
              let andy35 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Double"
          pure (Value.bool b))
              let andq36 ← Clj.asBool andy35
              pure (Value.bool andq36))))
          let andp38 ← Clj.asBool andx37
          if andp38 then
            pure (Value.bool true)
          else
            (do
              let andy39 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Long"
          pure (Value.bool b))
              let andq40 ← Clj.asBool andy39
              pure (Value.bool andq40))))
        let condb42 ← Clj.asBool condv41
        if condb42 then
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
          let condv67 ← (do
            let a0 ← (pure argCount)
            let a1 ← (pure (Value.long 1))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb68 ← Clj.asBool condv67
          if condb68 then
            do
              let exData ← (Clj.externalV "unmodeled new: clojure.lang.PersistentArrayMap")
              Clj.externalV "Java throw at line None"
          else
            do
              let v ← (do
                let a0 ← (pure form)
                Clj.secondV a0)
              do
                let condv61 ← (do
                  let a0 ← (pure v)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb62 ← Clj.asBool condv61
                if condb62 then
                  pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
                else
                  do
                    let condv63 ← (do
                      let a0 ← (pure v)
                      let a1 ← (pure (Value.bool true))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb64 ← Clj.asBool condv63
                    if condb64 then
                      pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
                    else
                      do
                        let condv65 ← (do
                          let a0 ← (pure v)
                          let a1 ← (pure (Value.bool false))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let condb66 ← Clj.asBool condv65
                        if condb66 then
                          pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                        else
                          do
                            let condv43 ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "java.lang.Number"
                              pure (Value.bool b))
                            let condb44 ← Clj.asBool condv43
                            if condb44 then
                              do
                                let a0 ← (pure v)
                                NumberExpr_parse call [a0]
                            else
                              do
                                let condv45 ← (do
                                  let x ← (pure v)
                                  let b ← Clj.isInstance x "java.lang.String"
                                  pure (Value.bool b))
                                let condb46 ← Clj.asBool condv45
                                if condb46 then
                                  do
                                    let a0 ← (pure v)
                                    StringExpr_new call [a0]
                                else
                                  do
                                    let condv59 ← ((do
                                      let andx55 ← ((do
                                      let andx47 ← (do
                                      let x ← (pure v)
                                      let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                      pure (Value.bool b))
                                      let andp48 ← Clj.asBool andx47
                                      if andp48 then
                                        (do
                                          let andy49 ← (do
                                      let a0 ← (do
                                        let r ← (pure v)
                                        Clj.javaCountV r)
                                      let a1 ← (pure (Value.long 0))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let andq50 ← Clj.asBool andy49
                                          pure (Value.bool andq50))
                                      else pure (Value.bool false)))
                                      let andp56 ← Clj.asBool andx55
                                      if andp56 then
                                        (do
                                          let andy57 ← ((do
                                      let andx51 ← (do
                                      let x ← (do
                                        let x ← (pure v)
                                        let b ← Clj.isInstance x "clojure.lang.IObj"
                                        pure (Value.bool b))
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                      let andp52 ← Clj.asBool andx51
                                      if andp52 then
                                        pure (Value.bool true)
                                      else
                                        (do
                                          let andy53 ← (do
                                      let a0 ← (do
                                        let r ← (pure v)
                                        pure Value.nil)
                                      let a1 ← (pure Value.nil)
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let andq54 ← Clj.asBool andy53
                                          pure (Value.bool andq54))))
                                          let andq58 ← Clj.asBool andy57
                                          pure (Value.bool andq58))
                                      else pure (Value.bool false)))
                                    let condb60 ← Clj.asBool condv59
                                    if condb60 then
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
          let condv69 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb70 ← Clj.asBool condv69
          if condb70 then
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
          let condv71 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb72 ← Clj.asBool condv71
          if condb72 then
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
        let condv75 ← (Clj.jfield this "val")
        let condb76 ← Clj.asBool condv75
        if condb76 then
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
  partial def BooleanExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.BooleanExpr/val" args.length)
    else
      (do
        let condx79 ← (Clj.jfield this "val")
        let condp80 ← Clj.asBool condx79
        if condp80 then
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
        let condv81 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "STATEMENT"))
          pure (Value.bool ((!Clj.identicalV a0 a1))))
        let condb82 ← Clj.asBool condv81
        if condb82 then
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
          let condv123 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "RETURN"))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb124 ← Clj.asBool condv123
          if condb124 then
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
                                  let condv119 ← (do
                                    let a0 ← (pure fs)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb120 ← Clj.asBool condv119
                                  if condb120 then
                                    do
                                      let f ← (do
                                        let r ← (pure fs)
                                        Clj.firstV r)
                                      do
                                        let op ← ((do
                                          let condx83 ← (do
                                          let x ← (pure f)
                                          let b ← Clj.isInstance x "clojure.lang.ISeq"
                                          pure (Value.bool b))
                                          let condp84 ← Clj.asBool condx83
                                          if condp84 then
                                            do
                                              let r ← (pure f)
                                              Clj.firstV r
                                          else
                                            pure Value.nil))
                                        do
                                          let condv89 ← ((do
                                            let andx85 ← (do
                                            let x ← (do
                                              let a0 ← (pure op)
                                              let a1 ← (pure (Value.sym "catch"))
                                              Clj.equivV a0 a1)
                                            let b ← Clj.asBool x
                                            pure (Value.bool (!b)))
                                            let andp86 ← Clj.asBool andx85
                                            if andp86 then
                                              (do
                                                let andy87 ← (do
                                            let x ← (do
                                              let a0 ← (pure op)
                                              let a1 ← (pure (Value.sym "finally"))
                                              Clj.equivV a0 a1)
                                            let b ← Clj.asBool x
                                            pure (Value.bool (!b)))
                                                let andq88 ← Clj.asBool andy87
                                                pure (Value.bool andq88))
                                            else pure (Value.bool false)))
                                          let condb90 ← Clj.asBool condv89
                                          if condb90 then
                                            do
                                              let condv91 ← (pure caught)
                                              let condb92 ← Clj.asBool condv91
                                              if condb92 then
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
                                              let condv105 ← (do
                                                let a0 ← (pure bodyExpr)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let condb106 ← Clj.asBool condv105
                                              if condb106 then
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
                                                let condv107 ← (do
                                                  let a0 ← (pure op)
                                                  let a1 ← (pure (Value.sym "catch"))
                                                  Clj.equivV a0 a1)
                                                let condb108 ← Clj.asBool condv107
                                                if condb108 then
                                                  do
                                                    let c ← (pure Value.nil)
                                                    do
                                                      let condv115 ← (do
                                                        let a0 ← (pure c)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let condb116 ← Clj.asBool condv115
                                                      if condb116 then
                                                        do
                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                      else
                                                        do
                                                          let condv113 ← (do
                                                            let x ← (do
                                                              let x ← (do
                                                                let a0 ← (pure f)
                                                                Clj.thirdV a0)
                                                              let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                              pure (Value.bool b))
                                                            let b ← Clj.asBool x
                                                            pure (Value.bool (!b)))
                                                          let condb114 ← Clj.asBool condv113
                                                          if condb114 then
                                                            do
                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                          else
                                                            do
                                                              let sym ← (do
                                                                let a0 ← (pure f)
                                                                Clj.thirdV a0)
                                                              do
                                                                let condv111 ← (do
                                                                  let a0 ← (do
                                                                    let r ← (pure sym)
                                                                    pure (Clj.symbolField r "ns"))
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb112 ← Clj.asBool condv111
                                                                if condb112 then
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
                                                                            let condx109 ← (do
                                                                            let x ← (do
                                                                              let a0 ← (pure f)
                                                                              Clj.secondV a0)
                                                                            let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                            pure (Value.bool b))
                                                                            let condp110 ← Clj.asBool condx109
                                                                            if condp110 then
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
                                                                              let a0 ← (Clj.externalV "unmodeled new: clojure.lang.Compiler.TryExpr.CatchClause")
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
                                                    let condv117 ← (do
                                                      let a0 ← (do
                                                        let r ← (pure fs)
                                                        Clj.nextV r)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb118 ← Clj.asBool condv117
                                                    if condb118 then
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
                              let condv121 ← (do
                                let a0 ← (pure bodyExpr)
                                let a1 ← (pure Value.nil)
                                pure (Value.bool (Clj.identicalV a0 a1)))
                              let condb122 ← Clj.asBool condv121
                              if condb122 then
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
  partial def ThrowExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.ThrowExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let condv125 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "EVAL"))
          pure (Value.bool (Clj.identicalV a0 a1)))
        let condb126 ← Clj.asBool condv125
        if condb126 then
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
            let condv127 ← (do
              let a0 ← (do
                let a0 ← (pure form)
                Clj.javaCountV a0)
              let a1 ← (pure (Value.long 1))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb128 ← Clj.asBool condv127
            if condb128 then
              Clj.externalV "Java throw at line None"
            else
              do
                let condv129 ← (do
                  let a0 ← (do
                    let a0 ← (pure form)
                    Clj.javaCountV a0)
                  let a1 ← (pure (Value.long 2))
                  Clj.gt a0 a1)
                let condb130 ← Clj.asBool condv129
                if condb130 then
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
          let condv133 ← (do
            let a0 ← (do
              let r ← (pure form)
              Clj.javaCountV r)
            let a1 ← (pure (Value.long 4))
            Clj.gt a0 a1)
          let condb134 ← Clj.asBool condv133
          if condb134 then
            Clj.externalV "Java throw at line None"
          else
            do
              let condv135 ← (do
                let a0 ← (do
                  let r ← (pure form)
                  Clj.javaCountV r)
                let a1 ← (pure (Value.long 3))
                Clj.lt a0 a1)
              let condb136 ← Clj.asBool condv135
              if condb136 then
                Clj.externalV "Java throw at line None"
              else
                do
                  let branch ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                  do
                    let testexpr ← (do
                      let a0 ← ((do
                        let condx131 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp132 ← Clj.asBool condx131
                        if condp132 then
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
                let condv147 ← ((do
                  let andx137 ← (do
                  let x ← (Clj.jfield this "testExpr")
                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticMethodExpr"
                  pure (Value.bool b))
                  let andp138 ← Clj.asBool andx137
                  if andp138 then
                    (do
                      let andy139 ← (do
                  let r ← (Clj.jfield this "testExpr")
                  call r "canEmitIntrinsicPredicate" [])
                      let andq140 ← Clj.asBool andy139
                      pure (Value.bool andq140))
                  else pure (Value.bool false)))
                let condb148 ← Clj.asBool condv147
                if condb148 then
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
                    let condv149 ← (do
                      let a0 ← (pure Value.nil)
                      let a1 ← (pure (Value.str "boolean"))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb150 ← Clj.asBool condv149
                    if condb150 then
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
                  let condv153 ← (pure emitUnboxed)
                  let condb154 ← Clj.asBool condv153
                  if condb154 then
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
                            let condv155 ← (pure emitUnboxed)
                            let condb156 ← Clj.asBool condv155
                            if condb156 then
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
          let condv161 ← ((do
            let andx157 ← (do
            let a0 ← (pure t)
            let a1 ← (pure Value.nil)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
            let andp158 ← Clj.asBool andx157
            if andp158 then
              (do
                let andy159 ← (do
            let a0 ← (pure t)
            let a1 ← (pure (Value.bool false))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
                let andq160 ← Clj.asBool andy159
                pure (Value.bool andq160))
            else pure (Value.bool false)))
          let condb162 ← Clj.asBool condv161
          if condb162 then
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
        let condv165 ← (do
          let x ← (Clj.jfield this "coll")
          let b ← Clj.isInstance x "clojure.lang.IPersistentList"
          pure (Value.bool b))
        let condb166 ← Clj.asBool condv165
        if condb166 then
          do
            let _ ← (do
              let a0 ← (pure (Value.str "clojure.lang.PersistentList"))
              let a1 ← (pure (Value.str "EMPTY"))
              let a2 ← (pure (Value.str "clojure.lang.PersistentList$EmptyList"))
              Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
            do
              let condv163 ← (do
                let a0 ← (pure context)
                let a1 ← (pure (Value.kw "STATEMENT"))
                pure (Value.bool (Clj.identicalV a0 a1)))
              let condb164 ← Clj.asBool condv163
              if condb164 then
                do
                  let _ ← (do
                    Clj.ARun.asmInvoke "pop" [])
                  pure ()
              else
                pure ()
              pure Value.nil
        else
          do
            let condv167 ← (do
              let x ← (Clj.jfield this "coll")
              let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
              pure (Value.bool b))
            let condb168 ← Clj.asBool condv167
            if condb168 then
              do
                let _ ← (do
                  let a0 ← (pure (Value.str "clojure.lang.PersistentVector"))
                  let a1 ← (pure (Value.str "EMPTY"))
                  let a2 ← (pure (Value.str "clojure.lang.PersistentVector"))
                  Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
                do
                  let condv163 ← (do
                    let a0 ← (pure context)
                    let a1 ← (pure (Value.kw "STATEMENT"))
                    pure (Value.bool (Clj.identicalV a0 a1)))
                  let condb164 ← Clj.asBool condv163
                  if condb164 then
                    do
                      let _ ← (do
                        Clj.ARun.asmInvoke "pop" [])
                      pure ()
                  else
                    pure ()
                  pure Value.nil
            else
              do
                let condv169 ← (do
                  let x ← (Clj.jfield this "coll")
                  let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                  pure (Value.bool b))
                let condb170 ← Clj.asBool condv169
                if condb170 then
                  do
                    let _ ← (do
                      let a0 ← (pure (Value.str "clojure.lang.PersistentArrayMap"))
                      let a1 ← (pure (Value.str "EMPTY"))
                      let a2 ← (pure (Value.str "clojure.lang.PersistentArrayMap"))
                      Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
                    do
                      let condv163 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "STATEMENT"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                      let condb164 ← Clj.asBool condv163
                      if condb164 then
                        do
                          let _ ← (do
                            Clj.ARun.asmInvoke "pop" [])
                          pure ()
                      else
                        pure ()
                      pure Value.nil
                else
                  do
                    let condv171 ← (do
                      let x ← (Clj.jfield this "coll")
                      let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                      pure (Value.bool b))
                    let condb172 ← Clj.asBool condv171
                    if condb172 then
                      do
                        let _ ← (do
                          let a0 ← (pure (Value.str "clojure.lang.PersistentHashSet"))
                          let a1 ← (pure (Value.str "EMPTY"))
                          let a2 ← (pure (Value.str "clojure.lang.PersistentHashSet"))
                          Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
                        do
                          let condv163 ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "STATEMENT"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                          let condb164 ← Clj.asBool condv163
                          if condb164 then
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
            let condv173 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "STATEMENT"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb174 ← Clj.asBool condv173
            if condb174 then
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
                let condv175 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb176 ← Clj.asBool condv175
                if condb176 then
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
                    let condv181 ← (do
                      let a0 ← (pure i)
                      let a1 ← (do
                        let r ← (Clj.jfield this "keyvals")
                        Clj.javaCountV r)
                      Clj.lt a0 a1)
                    let condb182 ← Clj.asBool condv181
                    if condb182 then
                      do
                        let k ← (do
                          let r ← (Clj.jfield this "keyvals")
                          let a0 ← (pure i)
                          Clj.vectorNthV r a0)
                        do
                          let condv177 ← (do
                            let x ← (pure k)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                            pure (Value.bool b))
                          let condb178 ← Clj.asBool condv177
                          if condb178 then
                            do
                              let kval ← (do
                                let r ← (pure k)
                                call r "eval" [])
                              do
                                let condv179 ← (do
                                  let r ← (pure constantKeys)
                                  let a0 ← (pure kval)
                                  Clj.containsV r a0)
                                let condb180 ← Clj.asBool condv179
                                if condb180 then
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
                  let condv193 ← ((do
                    let andx187 ← ((do
                    let andx183 ← (pure allKeysConstant)
                    let andp184 ← Clj.asBool andx183
                    if andp184 then
                      (do
                        let andy185 ← (pure allConstantKeysUnique)
                        let andq186 ← Clj.asBool andy185
                        pure (Value.bool andq186))
                    else pure (Value.bool false)))
                    let andp188 ← Clj.asBool andx187
                    if andp188 then
                      pure (Value.bool true)
                    else
                      (do
                        let andy189 ← (do
                    let a0 ← (do
                      let r ← (Clj.jfield this "keyvals")
                      Clj.javaCountV r)
                    let a1 ← (pure (Value.long 2))
                    Clj.lte a0 a1)
                        let andq190 ← Clj.asBool andy189
                        pure (Value.bool andq190))))
                  let condb194 ← Clj.asBool condv193
                  if condb194 then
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
                    let condv195 ← (do
                      let a0 ← (pure context)
                      let a1 ← (pure (Value.kw "STATEMENT"))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb196 ← Clj.asBool condv195
                    if condb196 then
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
                        let condv209 ← (do
                          let a0 ← (pure s)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb210 ← Clj.asBool condv209
                        if condb210 then
                          do
                            let e ← (do
                              let r ← (pure s)
                              Clj.firstV r)
                            do
                              let k ← (do
                                let a0 ← ((do
                                  let condx197 ← (do
                                  let a0 ← (pure context)
                                  let a1 ← (pure (Value.kw "EVAL"))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                  let condp198 ← Clj.asBool condx197
                                  if condp198 then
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
                                    let condx199 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let condp200 ← Clj.asBool condx199
                                    if condp200 then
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
                                      let condv203 ← (do
                                        let x ← (pure k)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                        pure (Value.bool b))
                                      let condb204 ← Clj.asBool condv203
                                      if condb204 then
                                        do
                                          let kval ← (do
                                            let r ← (pure k)
                                            call r "eval" [])
                                          do
                                            let condv205 ← (do
                                              let r ← (pure constantKeys)
                                              let a0 ← (pure kval)
                                              Clj.containsV r a0)
                                            let condb206 ← Clj.asBool condv205
                                            if condb206 then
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
                                        let condv207 ← (do
                                          let x ← (do
                                            let x ← (pure v)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                        let condb208 ← Clj.asBool condv207
                                        if condb208 then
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
                      let condv215 ← ((do
                        let andx211 ← (do
                        let x ← (pure form)
                        let b ← Clj.isInstance x "clojure.lang.IObj"
                        pure (Value.bool b))
                        let andp212 ← Clj.asBool andx211
                        if andp212 then
                          (do
                            let andy213 ← (do
                        let a0 ← (do
                          let r ← (pure form)
                          pure Value.nil)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let andq214 ← Clj.asBool andy213
                            pure (Value.bool andq214))
                        else pure (Value.bool false)))
                      let condb216 ← Clj.asBool condv215
                      if condb216 then
                        do
                          let a0 ← (pure ret)
                          let a1 ← (do
                            let a0 ← ((do
                              let condx217 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                              let condp218 ← Clj.asBool condx217
                              if condp218 then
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
                          let condv219 ← (pure keysConstant)
                          let condb220 ← Clj.asBool condv219
                          if condb220 then
                            do
                              let condv225 ← (do
                                let x ← (pure allConstantKeysUnique)
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb226 ← Clj.asBool condv225
                              if condb226 then
                                Clj.externalV "Java throw at line None"
                              else
                                do
                                  let condv221 ← (pure valsConstant)
                                  let condb222 ← Clj.asBool condv221
                                  if condb222 then
                                    do
                                      let mut m := (← (pure (Value.mapv [])))
                                      do
                                        let mut i := (← (pure (Value.long 0)))
                                        do
                                          let mut done2 := false
                                          while !done2 do
                                            do
                                              let condv223 ← (do
                                                let a0 ← (pure i)
                                                let a1 ← (do
                                                  let r ← (pure keyvals)
                                                  Clj.javaCountV r)
                                                Clj.lt a0 a1)
                                              let condb224 ← Clj.asBool condv223
                                              if condb224 then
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
                let condv227 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "keyvals")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb228 ← Clj.asBool condv227
                if condb228 then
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
            let condv229 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "STATEMENT"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb230 ← Clj.asBool condv229
            if condb230 then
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
                  let condv235 ← (do
                    let a0 ← (pure s)
                    let a1 ← (pure Value.nil)
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let condb236 ← Clj.asBool condv235
                  if condb236 then
                    do
                      let e ← (do
                        let r ← (pure s)
                        Clj.firstV r)
                      do
                        let expr ← (do
                          let a0 ← ((do
                            let condx231 ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "EVAL"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                            let condp232 ← Clj.asBool condx231
                            if condp232 then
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
                            let condv233 ← (do
                              let x ← (do
                                let x ← (pure expr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                pure (Value.bool b))
                              let b ← Clj.asBool x
                              pure (Value.bool (!b)))
                            let condb234 ← Clj.asBool condv233
                            if condb234 then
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
                let condv241 ← ((do
                  let andx237 ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let andp238 ← Clj.asBool andx237
                  if andp238 then
                    (do
                      let andy239 ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let andq240 ← Clj.asBool andy239
                      pure (Value.bool andq240))
                  else pure (Value.bool false)))
                let condb242 ← Clj.asBool condv241
                if condb242 then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let condx243 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp244 ← Clj.asBool condx243
                        if condp244 then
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
                    let condv245 ← (pure constant)
                    let condb246 ← Clj.asBool condv245
                    if condb246 then
                      do
                        let mut set := (← (pure (Value.setv [])))
                        do
                          let mut i := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let condv247 ← (do
                                  let a0 ← (pure i)
                                  let a1 ← (do
                                    let r ← (pure keys)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let condb248 ← Clj.asBool condv247
                                if condb248 then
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
                let condv249 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "keys")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb250 ← Clj.asBool condv249
                if condb250 then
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
        let condv253 ← (do
          let a0 ← (do
            let r ← (Clj.jfield this "args")
            Clj.javaCountV r)
          let a1 ← (pure (Value.long 32))
          Clj.lte a0 a1)
        let condb254 ← Clj.asBool condv253
        if condb254 then
          do
            let mut i := (← (pure (Value.long 0)))
            do
              let mut done1 := false
              while !done1 do
                do
                  let condv255 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (Clj.jfield this "args")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb256 ← Clj.asBool condv255
                  if condb256 then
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
          let condv257 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb258 ← Clj.asBool condv257
          if condb258 then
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
                  let condv263 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (pure form)
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb264 ← Clj.asBool condv263
                  if condb264 then
                    do
                      let v ← (do
                        let a0 ← ((do
                          let condx259 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let condp260 ← Clj.asBool condx259
                          if condp260 then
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
                          let condv261 ← (do
                            let x ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                              pure (Value.bool b))
                            let b ← Clj.asBool x
                            pure (Value.bool (!b)))
                          let condb262 ← Clj.asBool condv261
                          if condb262 then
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
                let condv269 ← ((do
                  let andx265 ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let andp266 ← Clj.asBool andx265
                  if andp266 then
                    (do
                      let andy267 ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let andq268 ← Clj.asBool andy267
                      pure (Value.bool andq268))
                  else pure (Value.bool false)))
                let condb270 ← Clj.asBool condv269
                if condb270 then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let condx271 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp272 ← Clj.asBool condx271
                        if condp272 then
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
                    let condv273 ← (pure constant)
                    let condb274 ← Clj.asBool condv273
                    if condb274 then
                      do
                        let mut rv := (← (pure (Value.vec [])))
                        do
                          let mut i_275 := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let condv276 ← (do
                                  let a0 ← (pure i_275)
                                  let a1 ← (do
                                    let r ← (pure args)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let condb277 ← Clj.asBool condv276
                                if condb277 then
                                  do
                                    let ve ← (do
                                      let r ← (pure args)
                                      let a0 ← (pure i_275)
                                      Clj.vectorNthV r a0)
                                    do
                                      rv := (← (do
                                        let r ← (pure rv)
                                        let a0 ← (do
                                          let r ← (pure ve)
                                          call r "val" [])
                                        Clj.conjV r a0))
                                      do
                                        i_275 := (← (Clj.intAdd i_275 (Value.long 1)))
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
                let condv278 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb279 ← Clj.asBool condv278
                if condb279 then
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
              let condv280 ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let a0 ← (pure (Value.long 20))
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.minV a0 a1)
                Clj.lt a0 a1)
              let condb281 ← Clj.asBool condv280
              if condb281 then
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
          let condv288 ← (do
            let a0 ← (do
              let r ← (Clj.jfield this "args")
              Clj.javaCountV r)
            let a1 ← (pure (Value.long 20))
            Clj.gt a0 a1)
          let condb289 ← Clj.asBool condv288
          if condb289 then
            do
              let mut restArgs := (← (pure (Value.vec [])))
              do
                let mut i_290 := (← (pure (Value.long 20)))
                do
                  let mut done2 := false
                  while !done2 do
                    do
                      let condv291 ← (do
                        let a0 ← (pure i_290)
                        let a1 ← (do
                          let r ← (Clj.jfield this "args")
                          Clj.javaCountV r)
                        Clj.lt a0 a1)
                      let condb292 ← Clj.asBool condv291
                      if condb292 then
                        do
                          restArgs := (← (do
                            let r ← (pure restArgs)
                            let a0 ← (do
                              let r ← (Clj.jfield this "args")
                              let a0 ← (pure i_290)
                              Clj.vectorNthV r a0)
                            Clj.conjV r a0))
                          do
                            i_290 := (← (Clj.intAdd i_290 (Value.long 1)))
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
              let condv297 ← ((do
                let andx293 ← (Clj.jfield this "tailPosition")
                let andp294 ← Clj.asBool andx293
                if andp294 then
                  (do
                    let andy295 ← (do
                let x ← (do
                  let o ← (pure objx)
                  Clj.jfield o "canBeDirect")
                let b ← Clj.asBool x
                pure (Value.bool (!b)))
                    let andq296 ← Clj.asBool andy295
                    pure (Value.bool andq296))
                else pure (Value.bool false)))
              let condb298 ← Clj.asBool condv297
              if condb298 then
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
        let condv301 ← (Clj.jfield this "isProtocol")
        let condb302 ← Clj.asBool condv301
        if condb302 then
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
          let condv303 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb304 ← Clj.asBool condv303
          if condb304 then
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
          let condv379 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "EVAL"))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb380 ← Clj.asBool condv379
          if condb380 then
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
              let condv451 ← ((do
                let andx385 ← ((do
                let andx381 ← (do
                let x ← (pure fexpr)
                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                pure (Value.bool b))
                let andp382 ← Clj.asBool andx381
                if andp382 then
                  (do
                    let andy383 ← (do
                let r ← (do
                  let o ← (pure fexpr)
                  Clj.jfield o "var")
                let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/INSTANCE")
                Clj.equivV r a0)
                    let andq384 ← Clj.asBool andy383
                    pure (Value.bool andq384))
                else pure (Value.bool false)))
                let andp386 ← Clj.asBool andx385
                if andp386 then
                  (do
                    let andy387 ← (do
                let a0 ← (do
                  let a0 ← (pure form)
                  Clj.javaCountV a0)
                let a1 ← (pure (Value.long 3))
                pure (Value.bool (Clj.identicalV a0 a1)))
                    let andq388 ← Clj.asBool andy387
                    pure (Value.bool andq388))
                else pure (Value.bool false)))
              let condb452 ← Clj.asBool condv451
              if condb452 then
                do
                  let sexpr ← (do
                    let a0 ← (pure (Value.kw "EXPRESSION"))
                    let a1 ← (do
                      let a0 ← (pure form)
                      Clj.secondV a0)
                    Compiler_analyze_2 call [a0, a1])
                  do
                    let condv453 ← (do
                      let x ← (pure sexpr)
                      let b ← Clj.isInstance x "clojure.lang.Compiler.ConstantExpr"
                      pure (Value.bool b))
                    let condb454 ← Clj.asBool condv453
                    if condb454 then
                      do
                        let val ← (do
                          let r ← (pure sexpr)
                          call r "val" [])
                        do
                          let condv455 ← (do
                            let x ← (pure val)
                            let b ← Clj.isInstance x "java.lang.Class"
                            pure (Value.bool b))
                          let condb456 ← Clj.asBool condv455
                          if condb456 then
                            Clj.externalV "unmodeled new: clojure.lang.Compiler.InstanceOfExpr"
                          else
                            do
                              let condv437 ← ((do
                                let andx393 ← ((do
                                let andx389 ← (do
                                let a0 ← (pure (Value.bool false))
                                pure (Value.bool (Clj.truthy a0)))
                                let andp390 ← Clj.asBool andx389
                                if andp390 then
                                  (do
                                    let andy391 ← (do
                                let x ← (pure fexpr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                pure (Value.bool b))
                                    let andq392 ← Clj.asBool andy391
                                    pure (Value.bool andq392))
                                else pure (Value.bool false)))
                                let andp394 ← Clj.asBool andx393
                                if andp394 then
                                  (do
                                    let andy395 ← (do
                                let a0 ← (pure context)
                                let a1 ← (pure (Value.kw "EVAL"))
                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                    let andq396 ← Clj.asBool andy395
                                    pure (Value.bool andq396))
                                else pure (Value.bool false)))
                              let condb438 ← Clj.asBool condv437
                              if condb438 then
                                do
                                  let v ← (do
                                    let o ← (pure fexpr)
                                    Clj.jfield o "var")
                                  do
                                    let condv443 ← ((do
                                      let andx439 ← (do
                                      let x ← (do
                                        let r ← (pure v)
                                        call r "isDynamic" [])
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                      let andp440 ← Clj.asBool andx439
                                      if andp440 then
                                        (do
                                          let andy441 ← (do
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
                                          let andq442 ← Clj.asBool andy441
                                          pure (Value.bool andq442))
                                      else pure (Value.bool false)))
                                    let condb444 ← Clj.asBool condv443
                                    if condb444 then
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
                                                      let condx447 ← (do
                                                      let a0 ← (pure formtag)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let condp448 ← Clj.asBool condx447
                                                      if condp448 then
                                                        pure formtag
                                                      else
                                                        (do
                                                          let condx445 ← (do
                                                          let a0 ← (pure sigtag)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condp446 ← Clj.asBool condx445
                                                          if condp446 then
                                                            pure sigtag
                                                          else
                                                            pure vtag)))
                                                    let a3 ← (pure tailPosition)
                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                                  do
                                                    let condv449 ← (do
                                                      let a0 ← (pure ret)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb450 ← Clj.asBool condv449
                                                    if condb450 then
                                                      pure ret
                                                    else
                                                      do
                                                        let condv427 ← ((do
                                                          let andx397 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                          pure (Value.bool b))
                                                          let andp398 ← Clj.asBool andx397
                                                          if andp398 then
                                                            (do
                                                              let andy399 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (pure (Value.kw "EVAL"))
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let andq400 ← Clj.asBool andy399
                                                              pure (Value.bool andq400))
                                                          else pure (Value.bool false)))
                                                        let condb428 ← Clj.asBool condv427
                                                        if condb428 then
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
                                                                  let mut s_429 := (← (do
                                                                    let a0 ← (pure arglists)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done4 := false
                                                                    while !done4 do
                                                                      do
                                                                        let condv435 ← (do
                                                                          let a0 ← (pure s_429)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb436 ← Clj.asBool condv435
                                                                        if condb436 then
                                                                          do
                                                                            let mut args_430 := (← (do
                                                                              let r ← (pure s_429)
                                                                              Clj.firstV r))
                                                                            do
                                                                              let condv431 ← (do
                                                                                let a0 ← (do
                                                                                  let r ← (pure args_430)
                                                                                  Clj.javaCountV r)
                                                                                let a1 ← (pure arity)
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let condb432 ← Clj.asBool condv431
                                                                              if condb432 then
                                                                                do
                                                                                  let primc ← (pure Value.nil)
                                                                                  do
                                                                                    let condv433 ← (do
                                                                                      let a0 ← (pure primc)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb434 ← Clj.asBool condv433
                                                                                    if condb434 then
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
                                                                                  s_429 := (← (do
                                                                                    let r ← (pure s_429)
                                                                                    Clj.nextV r))
                                                                                  pure ()
                                                                        else
                                                                          done4 := true
                                                                  do
                                                                    let condv425 ← ((do
                                                                      let andx405 ← ((do
                                                                      let andx401 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                      pure (Value.bool b))
                                                                      let andp402 ← Clj.asBool andx401
                                                                      if andp402 then
                                                                        (do
                                                                          let andy403 ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure form)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 2))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andq404 ← Clj.asBool andy403
                                                                          pure (Value.bool andq404))
                                                                      else pure (Value.bool false)))
                                                                      let andp406 ← Clj.asBool andx405
                                                                      if andp406 then
                                                                        (do
                                                                          let andy407 ← (pure (Value.bool false))
                                                                          let andq408 ← Clj.asBool andy407
                                                                          pure (Value.bool andq408))
                                                                      else pure (Value.bool false)))
                                                                    let condb426 ← Clj.asBool condv425
                                                                    if condb426 then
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
                                                                        let mut args_409 := (← (pure (Value.vec [])))
                                                                        do
                                                                          let mut s_410 := (← (do
                                                                            let a0 ← (do
                                                                              let r ← (pure form)
                                                                              Clj.nextV r)
                                                                            Clj.seqV a0))
                                                                          do
                                                                            let mut done3 := false
                                                                            while !done3 do
                                                                              do
                                                                                let condv411 ← (do
                                                                                  let a0 ← (pure s_410)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let condb412 ← Clj.asBool condv411
                                                                                if condb412 then
                                                                                  do
                                                                                    args_409 := (← (do
                                                                                      let r ← (pure args_409)
                                                                                      let a0 ← (do
                                                                                        let a0 ← (pure context)
                                                                                        let a1 ← (do
                                                                                          let r ← (pure s_410)
                                                                                          Clj.firstV r)
                                                                                        Compiler_analyze_2 call [a0, a1])
                                                                                      Clj.conjV r a0))
                                                                                    do
                                                                                      s_410 := (← (do
                                                                                        let r ← (pure s_410)
                                                                                        Clj.nextV r))
                                                                                      pure ()
                                                                                else
                                                                                  done3 := true
                                                                          do
                                                                            let condv421 ← (do
                                                                              let x ← (pure fexpr)
                                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                              pure (Value.bool b))
                                                                            let condb422 ← Clj.asBool condv421
                                                                            if condb422 then
                                                                              do
                                                                                let condv423 ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args_409)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let condb424 ← Clj.asBool condv423
                                                                                if condb424 then
                                                                                  pure fexpr
                                                                                else
                                                                                  Clj.externalV "Java throw at line None"
                                                                            else
                                                                              do
                                                                                let condv413 ← (do
                                                                                  let x ← (pure fexpr)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                                  pure (Value.bool b))
                                                                                let condb414 ← Clj.asBool condv413
                                                                                if condb414 then
                                                                                  do
                                                                                    let qmexpr ← (pure fexpr)
                                                                                    do
                                                                                      let condv419 ← ((do
                                                                                        let andx415 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure qmexpr)
                                                                                          Clj.jfield o "kind")
                                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andp416 ← Clj.asBool andx415
                                                                                        if andp416 then
                                                                                          (do
                                                                                            let andy417 ← (do
                                                                                        let a0 ← (do
                                                                                          let a0 ← (pure args_409)
                                                                                          Clj.javaCountV a0)
                                                                                        let a1 ← (pure (Value.long 0))
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let andq418 ← Clj.asBool andy417
                                                                                            pure (Value.bool andq418))
                                                                                        else pure (Value.bool false)))
                                                                                      let condb420 ← Clj.asBool condv419
                                                                                      if condb420 then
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
                                                                                          let a6 ← (pure args_409)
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
                                                                                    let a5 ← (pure args_409)
                                                                                    let a6 ← (pure tailPosition)
                                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                        else
                                                          do
                                                            let condv425 ← ((do
                                                              let andx405 ← ((do
                                                              let andx401 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                              pure (Value.bool b))
                                                              let andp402 ← Clj.asBool andx401
                                                              if andp402 then
                                                                (do
                                                                  let andy403 ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure form)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 2))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andq404 ← Clj.asBool andy403
                                                                  pure (Value.bool andq404))
                                                              else pure (Value.bool false)))
                                                              let andp406 ← Clj.asBool andx405
                                                              if andp406 then
                                                                (do
                                                                  let andy407 ← (pure (Value.bool false))
                                                                  let andq408 ← Clj.asBool andy407
                                                                  pure (Value.bool andq408))
                                                              else pure (Value.bool false)))
                                                            let condb426 ← Clj.asBool condv425
                                                            if condb426 then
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
                                                                let mut args_409 := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut s_410 := (← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure form)
                                                                      Clj.nextV r)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done3 := false
                                                                    while !done3 do
                                                                      do
                                                                        let condv411 ← (do
                                                                          let a0 ← (pure s_410)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb412 ← Clj.asBool condv411
                                                                        if condb412 then
                                                                          do
                                                                            args_409 := (← (do
                                                                              let r ← (pure args_409)
                                                                              let a0 ← (do
                                                                                let a0 ← (pure context)
                                                                                let a1 ← (do
                                                                                  let r ← (pure s_410)
                                                                                  Clj.firstV r)
                                                                                Compiler_analyze_2 call [a0, a1])
                                                                              Clj.conjV r a0))
                                                                            do
                                                                              s_410 := (← (do
                                                                                let r ← (pure s_410)
                                                                                Clj.nextV r))
                                                                              pure ()
                                                                        else
                                                                          done3 := true
                                                                  do
                                                                    let condv421 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                      pure (Value.bool b))
                                                                    let condb422 ← Clj.asBool condv421
                                                                    if condb422 then
                                                                      do
                                                                        let condv423 ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args_409)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let condb424 ← Clj.asBool condv423
                                                                        if condb424 then
                                                                          pure fexpr
                                                                        else
                                                                          Clj.externalV "Java throw at line None"
                                                                    else
                                                                      do
                                                                        let condv413 ← (do
                                                                          let x ← (pure fexpr)
                                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                          pure (Value.bool b))
                                                                        let condb414 ← Clj.asBool condv413
                                                                        if condb414 then
                                                                          do
                                                                            let qmexpr ← (pure fexpr)
                                                                            do
                                                                              let condv419 ← ((do
                                                                                let andx415 ← (do
                                                                                let a0 ← (do
                                                                                  let o ← (pure qmexpr)
                                                                                  Clj.jfield o "kind")
                                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let andp416 ← Clj.asBool andx415
                                                                                if andp416 then
                                                                                  (do
                                                                                    let andy417 ← (do
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure args_409)
                                                                                  Clj.javaCountV a0)
                                                                                let a1 ← (pure (Value.long 0))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andq418 ← Clj.asBool andy417
                                                                                    pure (Value.bool andq418))
                                                                                else pure (Value.bool false)))
                                                                              let condb420 ← Clj.asBool condv419
                                                                              if condb420 then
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
                                                                                  let a6 ← (pure args_409)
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
                                                                            let a5 ← (pure args_409)
                                                                            let a6 ← (pure tailPosition)
                                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                    else
                                      do
                                        let condv427 ← ((do
                                          let andx397 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                          pure (Value.bool b))
                                          let andp398 ← Clj.asBool andx397
                                          if andp398 then
                                            (do
                                              let andy399 ← (do
                                          let a0 ← (pure context)
                                          let a1 ← (pure (Value.kw "EVAL"))
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let andq400 ← Clj.asBool andy399
                                              pure (Value.bool andq400))
                                          else pure (Value.bool false)))
                                        let condb428 ← Clj.asBool condv427
                                        if condb428 then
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
                                                  let mut s_429 := (← (do
                                                    let a0 ← (pure arglists)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done4 := false
                                                    while !done4 do
                                                      do
                                                        let condv435 ← (do
                                                          let a0 ← (pure s_429)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb436 ← Clj.asBool condv435
                                                        if condb436 then
                                                          do
                                                            let mut args_430 := (← (do
                                                              let r ← (pure s_429)
                                                              Clj.firstV r))
                                                            do
                                                              let condv431 ← (do
                                                                let a0 ← (do
                                                                  let r ← (pure args_430)
                                                                  Clj.javaCountV r)
                                                                let a1 ← (pure arity)
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let condb432 ← Clj.asBool condv431
                                                              if condb432 then
                                                                do
                                                                  let primc ← (pure Value.nil)
                                                                  do
                                                                    let condv433 ← (do
                                                                      let a0 ← (pure primc)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb434 ← Clj.asBool condv433
                                                                    if condb434 then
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
                                                                  s_429 := (← (do
                                                                    let r ← (pure s_429)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                        else
                                                          done4 := true
                                                  do
                                                    let condv425 ← ((do
                                                      let andx405 ← ((do
                                                      let andx401 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                      pure (Value.bool b))
                                                      let andp402 ← Clj.asBool andx401
                                                      if andp402 then
                                                        (do
                                                          let andy403 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure form)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 2))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andq404 ← Clj.asBool andy403
                                                          pure (Value.bool andq404))
                                                      else pure (Value.bool false)))
                                                      let andp406 ← Clj.asBool andx405
                                                      if andp406 then
                                                        (do
                                                          let andy407 ← (pure (Value.bool false))
                                                          let andq408 ← Clj.asBool andy407
                                                          pure (Value.bool andq408))
                                                      else pure (Value.bool false)))
                                                    let condb426 ← Clj.asBool condv425
                                                    if condb426 then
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
                                                        let mut args_409 := (← (pure (Value.vec [])))
                                                        do
                                                          let mut s_410 := (← (do
                                                            let a0 ← (do
                                                              let r ← (pure form)
                                                              Clj.nextV r)
                                                            Clj.seqV a0))
                                                          do
                                                            let mut done3 := false
                                                            while !done3 do
                                                              do
                                                                let condv411 ← (do
                                                                  let a0 ← (pure s_410)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb412 ← Clj.asBool condv411
                                                                if condb412 then
                                                                  do
                                                                    args_409 := (← (do
                                                                      let r ← (pure args_409)
                                                                      let a0 ← (do
                                                                        let a0 ← (pure context)
                                                                        let a1 ← (do
                                                                          let r ← (pure s_410)
                                                                          Clj.firstV r)
                                                                        Compiler_analyze_2 call [a0, a1])
                                                                      Clj.conjV r a0))
                                                                    do
                                                                      s_410 := (← (do
                                                                        let r ← (pure s_410)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                                else
                                                                  done3 := true
                                                          do
                                                            let condv421 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                              pure (Value.bool b))
                                                            let condb422 ← Clj.asBool condv421
                                                            if condb422 then
                                                              do
                                                                let condv423 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_409)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let condb424 ← Clj.asBool condv423
                                                                if condb424 then
                                                                  pure fexpr
                                                                else
                                                                  Clj.externalV "Java throw at line None"
                                                            else
                                                              do
                                                                let condv413 ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                  pure (Value.bool b))
                                                                let condb414 ← Clj.asBool condv413
                                                                if condb414 then
                                                                  do
                                                                    let qmexpr ← (pure fexpr)
                                                                    do
                                                                      let condv419 ← ((do
                                                                        let andx415 ← (do
                                                                        let a0 ← (do
                                                                          let o ← (pure qmexpr)
                                                                          Clj.jfield o "kind")
                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andp416 ← Clj.asBool andx415
                                                                        if andp416 then
                                                                          (do
                                                                            let andy417 ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure args_409)
                                                                          Clj.javaCountV a0)
                                                                        let a1 ← (pure (Value.long 0))
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let andq418 ← Clj.asBool andy417
                                                                            pure (Value.bool andq418))
                                                                        else pure (Value.bool false)))
                                                                      let condb420 ← Clj.asBool condv419
                                                                      if condb420 then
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
                                                                          let a6 ← (pure args_409)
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
                                                                    let a5 ← (pure args_409)
                                                                    let a6 ← (pure tailPosition)
                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                        else
                                          do
                                            let condv425 ← ((do
                                              let andx405 ← ((do
                                              let andx401 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                              pure (Value.bool b))
                                              let andp402 ← Clj.asBool andx401
                                              if andp402 then
                                                (do
                                                  let andy403 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure form)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 2))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let andq404 ← Clj.asBool andy403
                                                  pure (Value.bool andq404))
                                              else pure (Value.bool false)))
                                              let andp406 ← Clj.asBool andx405
                                              if andp406 then
                                                (do
                                                  let andy407 ← (pure (Value.bool false))
                                                  let andq408 ← Clj.asBool andy407
                                                  pure (Value.bool andq408))
                                              else pure (Value.bool false)))
                                            let condb426 ← Clj.asBool condv425
                                            if condb426 then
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
                                                let mut args_409 := (← (pure (Value.vec [])))
                                                do
                                                  let mut s_410 := (← (do
                                                    let a0 ← (do
                                                      let r ← (pure form)
                                                      Clj.nextV r)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done3 := false
                                                    while !done3 do
                                                      do
                                                        let condv411 ← (do
                                                          let a0 ← (pure s_410)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb412 ← Clj.asBool condv411
                                                        if condb412 then
                                                          do
                                                            args_409 := (← (do
                                                              let r ← (pure args_409)
                                                              let a0 ← (do
                                                                let a0 ← (pure context)
                                                                let a1 ← (do
                                                                  let r ← (pure s_410)
                                                                  Clj.firstV r)
                                                                Compiler_analyze_2 call [a0, a1])
                                                              Clj.conjV r a0))
                                                            do
                                                              s_410 := (← (do
                                                                let r ← (pure s_410)
                                                                Clj.nextV r))
                                                              pure ()
                                                        else
                                                          done3 := true
                                                  do
                                                    let condv421 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                      pure (Value.bool b))
                                                    let condb422 ← Clj.asBool condv421
                                                    if condb422 then
                                                      do
                                                        let condv423 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_409)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb424 ← Clj.asBool condv423
                                                        if condb424 then
                                                          pure fexpr
                                                        else
                                                          Clj.externalV "Java throw at line None"
                                                    else
                                                      do
                                                        let condv413 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                          pure (Value.bool b))
                                                        let condb414 ← Clj.asBool condv413
                                                        if condb414 then
                                                          do
                                                            let qmexpr ← (pure fexpr)
                                                            do
                                                              let condv419 ← ((do
                                                                let andx415 ← (do
                                                                let a0 ← (do
                                                                  let o ← (pure qmexpr)
                                                                  Clj.jfield o "kind")
                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andp416 ← Clj.asBool andx415
                                                                if andp416 then
                                                                  (do
                                                                    let andy417 ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args_409)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andq418 ← Clj.asBool andy417
                                                                    pure (Value.bool andq418))
                                                                else pure (Value.bool false)))
                                                              let condb420 ← Clj.asBool condv419
                                                              if condb420 then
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
                                                                  let a6 ← (pure args_409)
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
                                                            let a5 ← (pure args_409)
                                                            let a6 ← (pure tailPosition)
                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let condv427 ← ((do
                                    let andx397 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                    let andp398 ← Clj.asBool andx397
                                    if andp398 then
                                      (do
                                        let andy399 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let andq400 ← Clj.asBool andy399
                                        pure (Value.bool andq400))
                                    else pure (Value.bool false)))
                                  let condb428 ← Clj.asBool condv427
                                  if condb428 then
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
                                            let mut s_429 := (← (do
                                              let a0 ← (pure arglists)
                                              Clj.seqV a0))
                                            do
                                              let mut done4 := false
                                              while !done4 do
                                                do
                                                  let condv435 ← (do
                                                    let a0 ← (pure s_429)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb436 ← Clj.asBool condv435
                                                  if condb436 then
                                                    do
                                                      let mut args_430 := (← (do
                                                        let r ← (pure s_429)
                                                        Clj.firstV r))
                                                      do
                                                        let condv431 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_430)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure arity)
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb432 ← Clj.asBool condv431
                                                        if condb432 then
                                                          do
                                                            let primc ← (pure Value.nil)
                                                            do
                                                              let condv433 ← (do
                                                                let a0 ← (pure primc)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb434 ← Clj.asBool condv433
                                                              if condb434 then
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
                                                            s_429 := (← (do
                                                              let r ← (pure s_429)
                                                              Clj.nextV r))
                                                            pure ()
                                                  else
                                                    done4 := true
                                            do
                                              let condv425 ← ((do
                                                let andx405 ← ((do
                                                let andx401 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let andp402 ← Clj.asBool andx401
                                                if andp402 then
                                                  (do
                                                    let andy403 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andq404 ← Clj.asBool andy403
                                                    pure (Value.bool andq404))
                                                else pure (Value.bool false)))
                                                let andp406 ← Clj.asBool andx405
                                                if andp406 then
                                                  (do
                                                    let andy407 ← (pure (Value.bool false))
                                                    let andq408 ← Clj.asBool andy407
                                                    pure (Value.bool andq408))
                                                else pure (Value.bool false)))
                                              let condb426 ← Clj.asBool condv425
                                              if condb426 then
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
                                                  let mut args_409 := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s_410 := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done3 := false
                                                      while !done3 do
                                                        do
                                                          let condv411 ← (do
                                                            let a0 ← (pure s_410)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condb412 ← Clj.asBool condv411
                                                          if condb412 then
                                                            do
                                                              args_409 := (← (do
                                                                let r ← (pure args_409)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s_410)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s_410 := (← (do
                                                                  let r ← (pure s_410)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done3 := true
                                                    do
                                                      let condv421 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let condb422 ← Clj.asBool condv421
                                                      if condb422 then
                                                        do
                                                          let condv423 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_409)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let condb424 ← Clj.asBool condv423
                                                          if condb424 then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let condv413 ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let condb414 ← Clj.asBool condv413
                                                          if condb414 then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let condv419 ← ((do
                                                                  let andx415 ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andp416 ← Clj.asBool andx415
                                                                  if andp416 then
                                                                    (do
                                                                      let andy417 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_409)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let andq418 ← Clj.asBool andy417
                                                                      pure (Value.bool andq418))
                                                                  else pure (Value.bool false)))
                                                                let condb420 ← Clj.asBool condv419
                                                                if condb420 then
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
                                                                    let a6 ← (pure args_409)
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
                                                              let a5 ← (pure args_409)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let condv425 ← ((do
                                        let andx405 ← ((do
                                        let andx401 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let andp402 ← Clj.asBool andx401
                                        if andp402 then
                                          (do
                                            let andy403 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andq404 ← Clj.asBool andy403
                                            pure (Value.bool andq404))
                                        else pure (Value.bool false)))
                                        let andp406 ← Clj.asBool andx405
                                        if andp406 then
                                          (do
                                            let andy407 ← (pure (Value.bool false))
                                            let andq408 ← Clj.asBool andy407
                                            pure (Value.bool andq408))
                                        else pure (Value.bool false)))
                                      let condb426 ← Clj.asBool condv425
                                      if condb426 then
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
                                          let mut args_409 := (← (pure (Value.vec [])))
                                          do
                                            let mut s_410 := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done3 := false
                                              while !done3 do
                                                do
                                                  let condv411 ← (do
                                                    let a0 ← (pure s_410)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb412 ← Clj.asBool condv411
                                                  if condb412 then
                                                    do
                                                      args_409 := (← (do
                                                        let r ← (pure args_409)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s_410)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s_410 := (← (do
                                                          let r ← (pure s_410)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done3 := true
                                            do
                                              let condv421 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let condb422 ← Clj.asBool condv421
                                              if condb422 then
                                                do
                                                  let condv423 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_409)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb424 ← Clj.asBool condv423
                                                  if condb424 then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let condv413 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let condb414 ← Clj.asBool condv413
                                                  if condb414 then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let condv419 ← ((do
                                                          let andx415 ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andp416 ← Clj.asBool andx415
                                                          if andp416 then
                                                            (do
                                                              let andy417 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_409)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq418 ← Clj.asBool andy417
                                                              pure (Value.bool andq418))
                                                          else pure (Value.bool false)))
                                                        let condb420 ← Clj.asBool condv419
                                                        if condb420 then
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
                                                            let a6 ← (pure args_409)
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
                                                      let a5 ← (pure args_409)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                    else
                      do
                        let condv437 ← ((do
                          let andx393 ← ((do
                          let andx389 ← (do
                          let a0 ← (pure (Value.bool false))
                          pure (Value.bool (Clj.truthy a0)))
                          let andp390 ← Clj.asBool andx389
                          if andp390 then
                            (do
                              let andy391 ← (do
                          let x ← (pure fexpr)
                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                          pure (Value.bool b))
                              let andq392 ← Clj.asBool andy391
                              pure (Value.bool andq392))
                          else pure (Value.bool false)))
                          let andp394 ← Clj.asBool andx393
                          if andp394 then
                            (do
                              let andy395 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andq396 ← Clj.asBool andy395
                              pure (Value.bool andq396))
                          else pure (Value.bool false)))
                        let condb438 ← Clj.asBool condv437
                        if condb438 then
                          do
                            let v ← (do
                              let o ← (pure fexpr)
                              Clj.jfield o "var")
                            do
                              let condv443 ← ((do
                                let andx439 ← (do
                                let x ← (do
                                  let r ← (pure v)
                                  call r "isDynamic" [])
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                                let andp440 ← Clj.asBool andx439
                                if andp440 then
                                  (do
                                    let andy441 ← (do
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
                                    let andq442 ← Clj.asBool andy441
                                    pure (Value.bool andq442))
                                else pure (Value.bool false)))
                              let condb444 ← Clj.asBool condv443
                              if condb444 then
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
                                                let condx447 ← (do
                                                let a0 ← (pure formtag)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let condp448 ← Clj.asBool condx447
                                                if condp448 then
                                                  pure formtag
                                                else
                                                  (do
                                                    let condx445 ← (do
                                                    let a0 ← (pure sigtag)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condp446 ← Clj.asBool condx445
                                                    if condp446 then
                                                      pure sigtag
                                                    else
                                                      pure vtag)))
                                              let a3 ← (pure tailPosition)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                            do
                                              let condv449 ← (do
                                                let a0 ← (pure ret)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb450 ← Clj.asBool condv449
                                              if condb450 then
                                                pure ret
                                              else
                                                do
                                                  let condv427 ← ((do
                                                    let andx397 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                    pure (Value.bool b))
                                                    let andp398 ← Clj.asBool andx397
                                                    if andp398 then
                                                      (do
                                                        let andy399 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure (Value.kw "EVAL"))
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let andq400 ← Clj.asBool andy399
                                                        pure (Value.bool andq400))
                                                    else pure (Value.bool false)))
                                                  let condb428 ← Clj.asBool condv427
                                                  if condb428 then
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
                                                            let mut s_429 := (← (do
                                                              let a0 ← (pure arglists)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done4 := false
                                                              while !done4 do
                                                                do
                                                                  let condv435 ← (do
                                                                    let a0 ← (pure s_429)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb436 ← Clj.asBool condv435
                                                                  if condb436 then
                                                                    do
                                                                      let mut args_430 := (← (do
                                                                        let r ← (pure s_429)
                                                                        Clj.firstV r))
                                                                      do
                                                                        let condv431 ← (do
                                                                          let a0 ← (do
                                                                            let r ← (pure args_430)
                                                                            Clj.javaCountV r)
                                                                          let a1 ← (pure arity)
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let condb432 ← Clj.asBool condv431
                                                                        if condb432 then
                                                                          do
                                                                            let primc ← (pure Value.nil)
                                                                            do
                                                                              let condv433 ← (do
                                                                                let a0 ← (pure primc)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let condb434 ← Clj.asBool condv433
                                                                              if condb434 then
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
                                                                            s_429 := (← (do
                                                                              let r ← (pure s_429)
                                                                              Clj.nextV r))
                                                                            pure ()
                                                                  else
                                                                    done4 := true
                                                            do
                                                              let condv425 ← ((do
                                                                let andx405 ← ((do
                                                                let andx401 ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                pure (Value.bool b))
                                                                let andp402 ← Clj.asBool andx401
                                                                if andp402 then
                                                                  (do
                                                                    let andy403 ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure form)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 2))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andq404 ← Clj.asBool andy403
                                                                    pure (Value.bool andq404))
                                                                else pure (Value.bool false)))
                                                                let andp406 ← Clj.asBool andx405
                                                                if andp406 then
                                                                  (do
                                                                    let andy407 ← (pure (Value.bool false))
                                                                    let andq408 ← Clj.asBool andy407
                                                                    pure (Value.bool andq408))
                                                                else pure (Value.bool false)))
                                                              let condb426 ← Clj.asBool condv425
                                                              if condb426 then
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
                                                                  let mut args_409 := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut s_410 := (← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure form)
                                                                        Clj.nextV r)
                                                                      Clj.seqV a0))
                                                                    do
                                                                      let mut done3 := false
                                                                      while !done3 do
                                                                        do
                                                                          let condv411 ← (do
                                                                            let a0 ← (pure s_410)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let condb412 ← Clj.asBool condv411
                                                                          if condb412 then
                                                                            do
                                                                              args_409 := (← (do
                                                                                let r ← (pure args_409)
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (do
                                                                                    let r ← (pure s_410)
                                                                                    Clj.firstV r)
                                                                                  Compiler_analyze_2 call [a0, a1])
                                                                                Clj.conjV r a0))
                                                                              do
                                                                                s_410 := (← (do
                                                                                  let r ← (pure s_410)
                                                                                  Clj.nextV r))
                                                                                pure ()
                                                                          else
                                                                            done3 := true
                                                                    do
                                                                      let condv421 ← (do
                                                                        let x ← (pure fexpr)
                                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                        pure (Value.bool b))
                                                                      let condb422 ← Clj.asBool condv421
                                                                      if condb422 then
                                                                        do
                                                                          let condv423 ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args_409)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let condb424 ← Clj.asBool condv423
                                                                          if condb424 then
                                                                            pure fexpr
                                                                          else
                                                                            Clj.externalV "Java throw at line None"
                                                                      else
                                                                        do
                                                                          let condv413 ← (do
                                                                            let x ← (pure fexpr)
                                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                            pure (Value.bool b))
                                                                          let condb414 ← Clj.asBool condv413
                                                                          if condb414 then
                                                                            do
                                                                              let qmexpr ← (pure fexpr)
                                                                              do
                                                                                let condv419 ← ((do
                                                                                  let andx415 ← (do
                                                                                  let a0 ← (do
                                                                                    let o ← (pure qmexpr)
                                                                                    Clj.jfield o "kind")
                                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp416 ← Clj.asBool andx415
                                                                                  if andp416 then
                                                                                    (do
                                                                                      let andy417 ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args_409)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq418 ← Clj.asBool andy417
                                                                                      pure (Value.bool andq418))
                                                                                  else pure (Value.bool false)))
                                                                                let condb420 ← Clj.asBool condv419
                                                                                if condb420 then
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
                                                                                    let a6 ← (pure args_409)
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
                                                                              let a5 ← (pure args_409)
                                                                              let a6 ← (pure tailPosition)
                                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                  else
                                                    do
                                                      let condv425 ← ((do
                                                        let andx405 ← ((do
                                                        let andx401 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                        pure (Value.bool b))
                                                        let andp402 ← Clj.asBool andx401
                                                        if andp402 then
                                                          (do
                                                            let andy403 ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure form)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 2))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andq404 ← Clj.asBool andy403
                                                            pure (Value.bool andq404))
                                                        else pure (Value.bool false)))
                                                        let andp406 ← Clj.asBool andx405
                                                        if andp406 then
                                                          (do
                                                            let andy407 ← (pure (Value.bool false))
                                                            let andq408 ← Clj.asBool andy407
                                                            pure (Value.bool andq408))
                                                        else pure (Value.bool false)))
                                                      let condb426 ← Clj.asBool condv425
                                                      if condb426 then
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
                                                          let mut args_409 := (← (pure (Value.vec [])))
                                                          do
                                                            let mut s_410 := (← (do
                                                              let a0 ← (do
                                                                let r ← (pure form)
                                                                Clj.nextV r)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done3 := false
                                                              while !done3 do
                                                                do
                                                                  let condv411 ← (do
                                                                    let a0 ← (pure s_410)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb412 ← Clj.asBool condv411
                                                                  if condb412 then
                                                                    do
                                                                      args_409 := (← (do
                                                                        let r ← (pure args_409)
                                                                        let a0 ← (do
                                                                          let a0 ← (pure context)
                                                                          let a1 ← (do
                                                                            let r ← (pure s_410)
                                                                            Clj.firstV r)
                                                                          Compiler_analyze_2 call [a0, a1])
                                                                        Clj.conjV r a0))
                                                                      do
                                                                        s_410 := (← (do
                                                                          let r ← (pure s_410)
                                                                          Clj.nextV r))
                                                                        pure ()
                                                                  else
                                                                    done3 := true
                                                            do
                                                              let condv421 ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                pure (Value.bool b))
                                                              let condb422 ← Clj.asBool condv421
                                                              if condb422 then
                                                                do
                                                                  let condv423 ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args_409)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let condb424 ← Clj.asBool condv423
                                                                  if condb424 then
                                                                    pure fexpr
                                                                  else
                                                                    Clj.externalV "Java throw at line None"
                                                              else
                                                                do
                                                                  let condv413 ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                    pure (Value.bool b))
                                                                  let condb414 ← Clj.asBool condv413
                                                                  if condb414 then
                                                                    do
                                                                      let qmexpr ← (pure fexpr)
                                                                      do
                                                                        let condv419 ← ((do
                                                                          let andx415 ← (do
                                                                          let a0 ← (do
                                                                            let o ← (pure qmexpr)
                                                                            Clj.jfield o "kind")
                                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andp416 ← Clj.asBool andx415
                                                                          if andp416 then
                                                                            (do
                                                                              let andy417 ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args_409)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let andq418 ← Clj.asBool andy417
                                                                              pure (Value.bool andq418))
                                                                          else pure (Value.bool false)))
                                                                        let condb420 ← Clj.asBool condv419
                                                                        if condb420 then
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
                                                                            let a6 ← (pure args_409)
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
                                                                      let a5 ← (pure args_409)
                                                                      let a6 ← (pure tailPosition)
                                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let condv427 ← ((do
                                    let andx397 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                    let andp398 ← Clj.asBool andx397
                                    if andp398 then
                                      (do
                                        let andy399 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let andq400 ← Clj.asBool andy399
                                        pure (Value.bool andq400))
                                    else pure (Value.bool false)))
                                  let condb428 ← Clj.asBool condv427
                                  if condb428 then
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
                                            let mut s_429 := (← (do
                                              let a0 ← (pure arglists)
                                              Clj.seqV a0))
                                            do
                                              let mut done4 := false
                                              while !done4 do
                                                do
                                                  let condv435 ← (do
                                                    let a0 ← (pure s_429)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb436 ← Clj.asBool condv435
                                                  if condb436 then
                                                    do
                                                      let mut args_430 := (← (do
                                                        let r ← (pure s_429)
                                                        Clj.firstV r))
                                                      do
                                                        let condv431 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_430)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure arity)
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb432 ← Clj.asBool condv431
                                                        if condb432 then
                                                          do
                                                            let primc ← (pure Value.nil)
                                                            do
                                                              let condv433 ← (do
                                                                let a0 ← (pure primc)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb434 ← Clj.asBool condv433
                                                              if condb434 then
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
                                                            s_429 := (← (do
                                                              let r ← (pure s_429)
                                                              Clj.nextV r))
                                                            pure ()
                                                  else
                                                    done4 := true
                                            do
                                              let condv425 ← ((do
                                                let andx405 ← ((do
                                                let andx401 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let andp402 ← Clj.asBool andx401
                                                if andp402 then
                                                  (do
                                                    let andy403 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andq404 ← Clj.asBool andy403
                                                    pure (Value.bool andq404))
                                                else pure (Value.bool false)))
                                                let andp406 ← Clj.asBool andx405
                                                if andp406 then
                                                  (do
                                                    let andy407 ← (pure (Value.bool false))
                                                    let andq408 ← Clj.asBool andy407
                                                    pure (Value.bool andq408))
                                                else pure (Value.bool false)))
                                              let condb426 ← Clj.asBool condv425
                                              if condb426 then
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
                                                  let mut args_409 := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s_410 := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done3 := false
                                                      while !done3 do
                                                        do
                                                          let condv411 ← (do
                                                            let a0 ← (pure s_410)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condb412 ← Clj.asBool condv411
                                                          if condb412 then
                                                            do
                                                              args_409 := (← (do
                                                                let r ← (pure args_409)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s_410)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s_410 := (← (do
                                                                  let r ← (pure s_410)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done3 := true
                                                    do
                                                      let condv421 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let condb422 ← Clj.asBool condv421
                                                      if condb422 then
                                                        do
                                                          let condv423 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_409)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let condb424 ← Clj.asBool condv423
                                                          if condb424 then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let condv413 ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let condb414 ← Clj.asBool condv413
                                                          if condb414 then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let condv419 ← ((do
                                                                  let andx415 ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andp416 ← Clj.asBool andx415
                                                                  if andp416 then
                                                                    (do
                                                                      let andy417 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_409)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let andq418 ← Clj.asBool andy417
                                                                      pure (Value.bool andq418))
                                                                  else pure (Value.bool false)))
                                                                let condb420 ← Clj.asBool condv419
                                                                if condb420 then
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
                                                                    let a6 ← (pure args_409)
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
                                                              let a5 ← (pure args_409)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let condv425 ← ((do
                                        let andx405 ← ((do
                                        let andx401 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let andp402 ← Clj.asBool andx401
                                        if andp402 then
                                          (do
                                            let andy403 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andq404 ← Clj.asBool andy403
                                            pure (Value.bool andq404))
                                        else pure (Value.bool false)))
                                        let andp406 ← Clj.asBool andx405
                                        if andp406 then
                                          (do
                                            let andy407 ← (pure (Value.bool false))
                                            let andq408 ← Clj.asBool andy407
                                            pure (Value.bool andq408))
                                        else pure (Value.bool false)))
                                      let condb426 ← Clj.asBool condv425
                                      if condb426 then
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
                                          let mut args_409 := (← (pure (Value.vec [])))
                                          do
                                            let mut s_410 := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done3 := false
                                              while !done3 do
                                                do
                                                  let condv411 ← (do
                                                    let a0 ← (pure s_410)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb412 ← Clj.asBool condv411
                                                  if condb412 then
                                                    do
                                                      args_409 := (← (do
                                                        let r ← (pure args_409)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s_410)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s_410 := (← (do
                                                          let r ← (pure s_410)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done3 := true
                                            do
                                              let condv421 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let condb422 ← Clj.asBool condv421
                                              if condb422 then
                                                do
                                                  let condv423 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_409)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb424 ← Clj.asBool condv423
                                                  if condb424 then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let condv413 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let condb414 ← Clj.asBool condv413
                                                  if condb414 then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let condv419 ← ((do
                                                          let andx415 ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andp416 ← Clj.asBool andx415
                                                          if andp416 then
                                                            (do
                                                              let andy417 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_409)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq418 ← Clj.asBool andy417
                                                              pure (Value.bool andq418))
                                                          else pure (Value.bool false)))
                                                        let condb420 ← Clj.asBool condv419
                                                        if condb420 then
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
                                                            let a6 ← (pure args_409)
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
                                                      let a5 ← (pure args_409)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let condv427 ← ((do
                              let andx397 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                              let andp398 ← Clj.asBool andx397
                              if andp398 then
                                (do
                                  let andy399 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let andq400 ← Clj.asBool andy399
                                  pure (Value.bool andq400))
                              else pure (Value.bool false)))
                            let condb428 ← Clj.asBool condv427
                            if condb428 then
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
                                      let mut s_429 := (← (do
                                        let a0 ← (pure arglists)
                                        Clj.seqV a0))
                                      do
                                        let mut done4 := false
                                        while !done4 do
                                          do
                                            let condv435 ← (do
                                              let a0 ← (pure s_429)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb436 ← Clj.asBool condv435
                                            if condb436 then
                                              do
                                                let mut args_430 := (← (do
                                                  let r ← (pure s_429)
                                                  Clj.firstV r))
                                                do
                                                  let condv431 ← (do
                                                    let a0 ← (do
                                                      let r ← (pure args_430)
                                                      Clj.javaCountV r)
                                                    let a1 ← (pure arity)
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb432 ← Clj.asBool condv431
                                                  if condb432 then
                                                    do
                                                      let primc ← (pure Value.nil)
                                                      do
                                                        let condv433 ← (do
                                                          let a0 ← (pure primc)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb434 ← Clj.asBool condv433
                                                        if condb434 then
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
                                                      s_429 := (← (do
                                                        let r ← (pure s_429)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              done4 := true
                                      do
                                        let condv425 ← ((do
                                          let andx405 ← ((do
                                          let andx401 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let andp402 ← Clj.asBool andx401
                                          if andp402 then
                                            (do
                                              let andy403 ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq404 ← Clj.asBool andy403
                                              pure (Value.bool andq404))
                                          else pure (Value.bool false)))
                                          let andp406 ← Clj.asBool andx405
                                          if andp406 then
                                            (do
                                              let andy407 ← (pure (Value.bool false))
                                              let andq408 ← Clj.asBool andy407
                                              pure (Value.bool andq408))
                                          else pure (Value.bool false)))
                                        let condb426 ← Clj.asBool condv425
                                        if condb426 then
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
                                            let mut args_409 := (← (pure (Value.vec [])))
                                            do
                                              let mut s_410 := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done3 := false
                                                while !done3 do
                                                  do
                                                    let condv411 ← (do
                                                      let a0 ← (pure s_410)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb412 ← Clj.asBool condv411
                                                    if condb412 then
                                                      do
                                                        args_409 := (← (do
                                                          let r ← (pure args_409)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s_410)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s_410 := (← (do
                                                            let r ← (pure s_410)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done3 := true
                                              do
                                                let condv421 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let condb422 ← Clj.asBool condv421
                                                if condb422 then
                                                  do
                                                    let condv423 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_409)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let condb424 ← Clj.asBool condv423
                                                    if condb424 then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let condv413 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let condb414 ← Clj.asBool condv413
                                                    if condb414 then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let condv419 ← ((do
                                                            let andx415 ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andp416 ← Clj.asBool andx415
                                                            if andp416 then
                                                              (do
                                                                let andy417 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_409)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andq418 ← Clj.asBool andy417
                                                                pure (Value.bool andq418))
                                                            else pure (Value.bool false)))
                                                          let condb420 ← Clj.asBool condv419
                                                          if condb420 then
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
                                                              let a6 ← (pure args_409)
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
                                                        let a5 ← (pure args_409)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let condv425 ← ((do
                                  let andx405 ← ((do
                                  let andx401 ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                  pure (Value.bool b))
                                  let andp402 ← Clj.asBool andx401
                                  if andp402 then
                                    (do
                                      let andy403 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure form)
                                    Clj.javaCountV a0)
                                  let a1 ← (pure (Value.long 2))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                      let andq404 ← Clj.asBool andy403
                                      pure (Value.bool andq404))
                                  else pure (Value.bool false)))
                                  let andp406 ← Clj.asBool andx405
                                  if andp406 then
                                    (do
                                      let andy407 ← (pure (Value.bool false))
                                      let andq408 ← Clj.asBool andy407
                                      pure (Value.bool andq408))
                                  else pure (Value.bool false)))
                                let condb426 ← Clj.asBool condv425
                                if condb426 then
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
                                    let mut args_409 := (← (pure (Value.vec [])))
                                    do
                                      let mut s_410 := (← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.seqV a0))
                                      do
                                        let mut done3 := false
                                        while !done3 do
                                          do
                                            let condv411 ← (do
                                              let a0 ← (pure s_410)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb412 ← Clj.asBool condv411
                                            if condb412 then
                                              do
                                                args_409 := (← (do
                                                  let r ← (pure args_409)
                                                  let a0 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let r ← (pure s_410)
                                                      Clj.firstV r)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.conjV r a0))
                                                do
                                                  s_410 := (← (do
                                                    let r ← (pure s_410)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
                                              done3 := true
                                      do
                                        let condv421 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                          pure (Value.bool b))
                                        let condb422 ← Clj.asBool condv421
                                        if condb422 then
                                          do
                                            let condv423 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_409)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb424 ← Clj.asBool condv423
                                            if condb424 then
                                              pure fexpr
                                            else
                                              Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv413 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                              pure (Value.bool b))
                                            let condb414 ← Clj.asBool condv413
                                            if condb414 then
                                              do
                                                let qmexpr ← (pure fexpr)
                                                do
                                                  let condv419 ← ((do
                                                    let andx415 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure qmexpr)
                                                      Clj.jfield o "kind")
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andp416 ← Clj.asBool andx415
                                                    if andp416 then
                                                      (do
                                                        let andy417 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_409)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let andq418 ← Clj.asBool andy417
                                                        pure (Value.bool andq418))
                                                    else pure (Value.bool false)))
                                                  let condb420 ← Clj.asBool condv419
                                                  if condb420 then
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
                                                      let a6 ← (pure args_409)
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
                                                let a5 ← (pure args_409)
                                                let a6 ← (pure tailPosition)
                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
              else
                do
                  let condv437 ← ((do
                    let andx393 ← ((do
                    let andx389 ← (do
                    let a0 ← (pure (Value.bool false))
                    pure (Value.bool (Clj.truthy a0)))
                    let andp390 ← Clj.asBool andx389
                    if andp390 then
                      (do
                        let andy391 ← (do
                    let x ← (pure fexpr)
                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                    pure (Value.bool b))
                        let andq392 ← Clj.asBool andy391
                        pure (Value.bool andq392))
                    else pure (Value.bool false)))
                    let andp394 ← Clj.asBool andx393
                    if andp394 then
                      (do
                        let andy395 ← (do
                    let a0 ← (pure context)
                    let a1 ← (pure (Value.kw "EVAL"))
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let andq396 ← Clj.asBool andy395
                        pure (Value.bool andq396))
                    else pure (Value.bool false)))
                  let condb438 ← Clj.asBool condv437
                  if condb438 then
                    do
                      let v ← (do
                        let o ← (pure fexpr)
                        Clj.jfield o "var")
                      do
                        let condv443 ← ((do
                          let andx439 ← (do
                          let x ← (do
                            let r ← (pure v)
                            call r "isDynamic" [])
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                          let andp440 ← Clj.asBool andx439
                          if andp440 then
                            (do
                              let andy441 ← (do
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
                              let andq442 ← Clj.asBool andy441
                              pure (Value.bool andq442))
                          else pure (Value.bool false)))
                        let condb444 ← Clj.asBool condv443
                        if condb444 then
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
                                          let condx447 ← (do
                                          let a0 ← (pure formtag)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let condp448 ← Clj.asBool condx447
                                          if condp448 then
                                            pure formtag
                                          else
                                            (do
                                              let condx445 ← (do
                                              let a0 ← (pure sigtag)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condp446 ← Clj.asBool condx445
                                              if condp446 then
                                                pure sigtag
                                              else
                                                pure vtag)))
                                        let a3 ← (pure tailPosition)
                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                      do
                                        let condv449 ← (do
                                          let a0 ← (pure ret)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb450 ← Clj.asBool condv449
                                        if condb450 then
                                          pure ret
                                        else
                                          do
                                            let condv427 ← ((do
                                              let andx397 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                              pure (Value.bool b))
                                              let andp398 ← Clj.asBool andx397
                                              if andp398 then
                                                (do
                                                  let andy399 ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (pure (Value.kw "EVAL"))
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let andq400 ← Clj.asBool andy399
                                                  pure (Value.bool andq400))
                                              else pure (Value.bool false)))
                                            let condb428 ← Clj.asBool condv427
                                            if condb428 then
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
                                                      let mut s_429 := (← (do
                                                        let a0 ← (pure arglists)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done4 := false
                                                        while !done4 do
                                                          do
                                                            let condv435 ← (do
                                                              let a0 ← (pure s_429)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb436 ← Clj.asBool condv435
                                                            if condb436 then
                                                              do
                                                                let mut args_430 := (← (do
                                                                  let r ← (pure s_429)
                                                                  Clj.firstV r))
                                                                do
                                                                  let condv431 ← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure args_430)
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure arity)
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let condb432 ← Clj.asBool condv431
                                                                  if condb432 then
                                                                    do
                                                                      let primc ← (pure Value.nil)
                                                                      do
                                                                        let condv433 ← (do
                                                                          let a0 ← (pure primc)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb434 ← Clj.asBool condv433
                                                                        if condb434 then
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
                                                                      s_429 := (← (do
                                                                        let r ← (pure s_429)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                            else
                                                              done4 := true
                                                      do
                                                        let condv425 ← ((do
                                                          let andx405 ← ((do
                                                          let andx401 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                          pure (Value.bool b))
                                                          let andp402 ← Clj.asBool andx401
                                                          if andp402 then
                                                            (do
                                                              let andy403 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure form)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 2))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq404 ← Clj.asBool andy403
                                                              pure (Value.bool andq404))
                                                          else pure (Value.bool false)))
                                                          let andp406 ← Clj.asBool andx405
                                                          if andp406 then
                                                            (do
                                                              let andy407 ← (pure (Value.bool false))
                                                              let andq408 ← Clj.asBool andy407
                                                              pure (Value.bool andq408))
                                                          else pure (Value.bool false)))
                                                        let condb426 ← Clj.asBool condv425
                                                        if condb426 then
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
                                                            let mut args_409 := (← (pure (Value.vec [])))
                                                            do
                                                              let mut s_410 := (← (do
                                                                let a0 ← (do
                                                                  let r ← (pure form)
                                                                  Clj.nextV r)
                                                                Clj.seqV a0))
                                                              do
                                                                let mut done3 := false
                                                                while !done3 do
                                                                  do
                                                                    let condv411 ← (do
                                                                      let a0 ← (pure s_410)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb412 ← Clj.asBool condv411
                                                                    if condb412 then
                                                                      do
                                                                        args_409 := (← (do
                                                                          let r ← (pure args_409)
                                                                          let a0 ← (do
                                                                            let a0 ← (pure context)
                                                                            let a1 ← (do
                                                                              let r ← (pure s_410)
                                                                              Clj.firstV r)
                                                                            Compiler_analyze_2 call [a0, a1])
                                                                          Clj.conjV r a0))
                                                                        do
                                                                          s_410 := (← (do
                                                                            let r ← (pure s_410)
                                                                            Clj.nextV r))
                                                                          pure ()
                                                                    else
                                                                      done3 := true
                                                              do
                                                                let condv421 ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                  pure (Value.bool b))
                                                                let condb422 ← Clj.asBool condv421
                                                                if condb422 then
                                                                  do
                                                                    let condv423 ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args_409)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let condb424 ← Clj.asBool condv423
                                                                    if condb424 then
                                                                      pure fexpr
                                                                    else
                                                                      Clj.externalV "Java throw at line None"
                                                                else
                                                                  do
                                                                    let condv413 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                      pure (Value.bool b))
                                                                    let condb414 ← Clj.asBool condv413
                                                                    if condb414 then
                                                                      do
                                                                        let qmexpr ← (pure fexpr)
                                                                        do
                                                                          let condv419 ← ((do
                                                                            let andx415 ← (do
                                                                            let a0 ← (do
                                                                              let o ← (pure qmexpr)
                                                                              Clj.jfield o "kind")
                                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let andp416 ← Clj.asBool andx415
                                                                            if andp416 then
                                                                              (do
                                                                                let andy417 ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args_409)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let andq418 ← Clj.asBool andy417
                                                                                pure (Value.bool andq418))
                                                                            else pure (Value.bool false)))
                                                                          let condb420 ← Clj.asBool condv419
                                                                          if condb420 then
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
                                                                              let a6 ← (pure args_409)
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
                                                                        let a5 ← (pure args_409)
                                                                        let a6 ← (pure tailPosition)
                                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                            else
                                              do
                                                let condv425 ← ((do
                                                  let andx405 ← ((do
                                                  let andx401 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                  pure (Value.bool b))
                                                  let andp402 ← Clj.asBool andx401
                                                  if andp402 then
                                                    (do
                                                      let andy403 ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure form)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 2))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let andq404 ← Clj.asBool andy403
                                                      pure (Value.bool andq404))
                                                  else pure (Value.bool false)))
                                                  let andp406 ← Clj.asBool andx405
                                                  if andp406 then
                                                    (do
                                                      let andy407 ← (pure (Value.bool false))
                                                      let andq408 ← Clj.asBool andy407
                                                      pure (Value.bool andq408))
                                                  else pure (Value.bool false)))
                                                let condb426 ← Clj.asBool condv425
                                                if condb426 then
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
                                                    let mut args_409 := (← (pure (Value.vec [])))
                                                    do
                                                      let mut s_410 := (← (do
                                                        let a0 ← (do
                                                          let r ← (pure form)
                                                          Clj.nextV r)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done3 := false
                                                        while !done3 do
                                                          do
                                                            let condv411 ← (do
                                                              let a0 ← (pure s_410)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb412 ← Clj.asBool condv411
                                                            if condb412 then
                                                              do
                                                                args_409 := (← (do
                                                                  let r ← (pure args_409)
                                                                  let a0 ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (do
                                                                      let r ← (pure s_410)
                                                                      Clj.firstV r)
                                                                    Compiler_analyze_2 call [a0, a1])
                                                                  Clj.conjV r a0))
                                                                do
                                                                  s_410 := (← (do
                                                                    let r ← (pure s_410)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                            else
                                                              done3 := true
                                                      do
                                                        let condv421 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                          pure (Value.bool b))
                                                        let condb422 ← Clj.asBool condv421
                                                        if condb422 then
                                                          do
                                                            let condv423 ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args_409)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let condb424 ← Clj.asBool condv423
                                                            if condb424 then
                                                              pure fexpr
                                                            else
                                                              Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let condv413 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                              pure (Value.bool b))
                                                            let condb414 ← Clj.asBool condv413
                                                            if condb414 then
                                                              do
                                                                let qmexpr ← (pure fexpr)
                                                                do
                                                                  let condv419 ← ((do
                                                                    let andx415 ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure qmexpr)
                                                                      Clj.jfield o "kind")
                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andp416 ← Clj.asBool andx415
                                                                    if andp416 then
                                                                      (do
                                                                        let andy417 ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args_409)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andq418 ← Clj.asBool andy417
                                                                        pure (Value.bool andq418))
                                                                    else pure (Value.bool false)))
                                                                  let condb420 ← Clj.asBool condv419
                                                                  if condb420 then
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
                                                                      let a6 ← (pure args_409)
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
                                                                let a5 ← (pure args_409)
                                                                let a6 ← (pure tailPosition)
                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let condv427 ← ((do
                              let andx397 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                              let andp398 ← Clj.asBool andx397
                              if andp398 then
                                (do
                                  let andy399 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let andq400 ← Clj.asBool andy399
                                  pure (Value.bool andq400))
                              else pure (Value.bool false)))
                            let condb428 ← Clj.asBool condv427
                            if condb428 then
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
                                      let mut s_429 := (← (do
                                        let a0 ← (pure arglists)
                                        Clj.seqV a0))
                                      do
                                        let mut done4 := false
                                        while !done4 do
                                          do
                                            let condv435 ← (do
                                              let a0 ← (pure s_429)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb436 ← Clj.asBool condv435
                                            if condb436 then
                                              do
                                                let mut args_430 := (← (do
                                                  let r ← (pure s_429)
                                                  Clj.firstV r))
                                                do
                                                  let condv431 ← (do
                                                    let a0 ← (do
                                                      let r ← (pure args_430)
                                                      Clj.javaCountV r)
                                                    let a1 ← (pure arity)
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb432 ← Clj.asBool condv431
                                                  if condb432 then
                                                    do
                                                      let primc ← (pure Value.nil)
                                                      do
                                                        let condv433 ← (do
                                                          let a0 ← (pure primc)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb434 ← Clj.asBool condv433
                                                        if condb434 then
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
                                                      s_429 := (← (do
                                                        let r ← (pure s_429)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              done4 := true
                                      do
                                        let condv425 ← ((do
                                          let andx405 ← ((do
                                          let andx401 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let andp402 ← Clj.asBool andx401
                                          if andp402 then
                                            (do
                                              let andy403 ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq404 ← Clj.asBool andy403
                                              pure (Value.bool andq404))
                                          else pure (Value.bool false)))
                                          let andp406 ← Clj.asBool andx405
                                          if andp406 then
                                            (do
                                              let andy407 ← (pure (Value.bool false))
                                              let andq408 ← Clj.asBool andy407
                                              pure (Value.bool andq408))
                                          else pure (Value.bool false)))
                                        let condb426 ← Clj.asBool condv425
                                        if condb426 then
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
                                            let mut args_409 := (← (pure (Value.vec [])))
                                            do
                                              let mut s_410 := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done3 := false
                                                while !done3 do
                                                  do
                                                    let condv411 ← (do
                                                      let a0 ← (pure s_410)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb412 ← Clj.asBool condv411
                                                    if condb412 then
                                                      do
                                                        args_409 := (← (do
                                                          let r ← (pure args_409)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s_410)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s_410 := (← (do
                                                            let r ← (pure s_410)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done3 := true
                                              do
                                                let condv421 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let condb422 ← Clj.asBool condv421
                                                if condb422 then
                                                  do
                                                    let condv423 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_409)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let condb424 ← Clj.asBool condv423
                                                    if condb424 then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let condv413 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let condb414 ← Clj.asBool condv413
                                                    if condb414 then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let condv419 ← ((do
                                                            let andx415 ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andp416 ← Clj.asBool andx415
                                                            if andp416 then
                                                              (do
                                                                let andy417 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_409)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andq418 ← Clj.asBool andy417
                                                                pure (Value.bool andq418))
                                                            else pure (Value.bool false)))
                                                          let condb420 ← Clj.asBool condv419
                                                          if condb420 then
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
                                                              let a6 ← (pure args_409)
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
                                                        let a5 ← (pure args_409)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let condv425 ← ((do
                                  let andx405 ← ((do
                                  let andx401 ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                  pure (Value.bool b))
                                  let andp402 ← Clj.asBool andx401
                                  if andp402 then
                                    (do
                                      let andy403 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure form)
                                    Clj.javaCountV a0)
                                  let a1 ← (pure (Value.long 2))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                      let andq404 ← Clj.asBool andy403
                                      pure (Value.bool andq404))
                                  else pure (Value.bool false)))
                                  let andp406 ← Clj.asBool andx405
                                  if andp406 then
                                    (do
                                      let andy407 ← (pure (Value.bool false))
                                      let andq408 ← Clj.asBool andy407
                                      pure (Value.bool andq408))
                                  else pure (Value.bool false)))
                                let condb426 ← Clj.asBool condv425
                                if condb426 then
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
                                    let mut args_409 := (← (pure (Value.vec [])))
                                    do
                                      let mut s_410 := (← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.seqV a0))
                                      do
                                        let mut done3 := false
                                        while !done3 do
                                          do
                                            let condv411 ← (do
                                              let a0 ← (pure s_410)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb412 ← Clj.asBool condv411
                                            if condb412 then
                                              do
                                                args_409 := (← (do
                                                  let r ← (pure args_409)
                                                  let a0 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let r ← (pure s_410)
                                                      Clj.firstV r)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.conjV r a0))
                                                do
                                                  s_410 := (← (do
                                                    let r ← (pure s_410)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
                                              done3 := true
                                      do
                                        let condv421 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                          pure (Value.bool b))
                                        let condb422 ← Clj.asBool condv421
                                        if condb422 then
                                          do
                                            let condv423 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_409)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb424 ← Clj.asBool condv423
                                            if condb424 then
                                              pure fexpr
                                            else
                                              Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv413 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                              pure (Value.bool b))
                                            let condb414 ← Clj.asBool condv413
                                            if condb414 then
                                              do
                                                let qmexpr ← (pure fexpr)
                                                do
                                                  let condv419 ← ((do
                                                    let andx415 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure qmexpr)
                                                      Clj.jfield o "kind")
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andp416 ← Clj.asBool andx415
                                                    if andp416 then
                                                      (do
                                                        let andy417 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_409)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let andq418 ← Clj.asBool andy417
                                                        pure (Value.bool andq418))
                                                    else pure (Value.bool false)))
                                                  let condb420 ← Clj.asBool condv419
                                                  if condb420 then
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
                                                      let a6 ← (pure args_409)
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
                                                let a5 ← (pure args_409)
                                                let a6 ← (pure tailPosition)
                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                  else
                    do
                      let condv427 ← ((do
                        let andx397 ← (do
                        let x ← (pure fexpr)
                        let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                        pure (Value.bool b))
                        let andp398 ← Clj.asBool andx397
                        if andp398 then
                          (do
                            let andy399 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let andq400 ← Clj.asBool andy399
                            pure (Value.bool andq400))
                        else pure (Value.bool false)))
                      let condb428 ← Clj.asBool condv427
                      if condb428 then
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
                                let mut s_429 := (← (do
                                  let a0 ← (pure arglists)
                                  Clj.seqV a0))
                                do
                                  let mut done4 := false
                                  while !done4 do
                                    do
                                      let condv435 ← (do
                                        let a0 ← (pure s_429)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb436 ← Clj.asBool condv435
                                      if condb436 then
                                        do
                                          let mut args_430 := (← (do
                                            let r ← (pure s_429)
                                            Clj.firstV r))
                                          do
                                            let condv431 ← (do
                                              let a0 ← (do
                                                let r ← (pure args_430)
                                                Clj.javaCountV r)
                                              let a1 ← (pure arity)
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb432 ← Clj.asBool condv431
                                            if condb432 then
                                              do
                                                let primc ← (pure Value.nil)
                                                do
                                                  let condv433 ← (do
                                                    let a0 ← (pure primc)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb434 ← Clj.asBool condv433
                                                  if condb434 then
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
                                                s_429 := (← (do
                                                  let r ← (pure s_429)
                                                  Clj.nextV r))
                                                pure ()
                                      else
                                        done4 := true
                                do
                                  let condv425 ← ((do
                                    let andx405 ← ((do
                                    let andx401 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                    pure (Value.bool b))
                                    let andp402 ← Clj.asBool andx401
                                    if andp402 then
                                      (do
                                        let andy403 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure form)
                                      Clj.javaCountV a0)
                                    let a1 ← (pure (Value.long 2))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let andq404 ← Clj.asBool andy403
                                        pure (Value.bool andq404))
                                    else pure (Value.bool false)))
                                    let andp406 ← Clj.asBool andx405
                                    if andp406 then
                                      (do
                                        let andy407 ← (pure (Value.bool false))
                                        let andq408 ← Clj.asBool andy407
                                        pure (Value.bool andq408))
                                    else pure (Value.bool false)))
                                  let condb426 ← Clj.asBool condv425
                                  if condb426 then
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
                                      let mut args_409 := (← (pure (Value.vec [])))
                                      do
                                        let mut s_410 := (← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.nextV r)
                                          Clj.seqV a0))
                                        do
                                          let mut done3 := false
                                          while !done3 do
                                            do
                                              let condv411 ← (do
                                                let a0 ← (pure s_410)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb412 ← Clj.asBool condv411
                                              if condb412 then
                                                do
                                                  args_409 := (← (do
                                                    let r ← (pure args_409)
                                                    let a0 ← (do
                                                      let a0 ← (pure context)
                                                      let a1 ← (do
                                                        let r ← (pure s_410)
                                                        Clj.firstV r)
                                                      Compiler_analyze_2 call [a0, a1])
                                                    Clj.conjV r a0))
                                                  do
                                                    s_410 := (← (do
                                                      let r ← (pure s_410)
                                                      Clj.nextV r))
                                                    pure ()
                                              else
                                                done3 := true
                                        do
                                          let condv421 ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                            pure (Value.bool b))
                                          let condb422 ← Clj.asBool condv421
                                          if condb422 then
                                            do
                                              let condv423 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure args_409)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 0))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let condb424 ← Clj.asBool condv423
                                              if condb424 then
                                                pure fexpr
                                              else
                                                Clj.externalV "Java throw at line None"
                                          else
                                            do
                                              let condv413 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                pure (Value.bool b))
                                              let condb414 ← Clj.asBool condv413
                                              if condb414 then
                                                do
                                                  let qmexpr ← (pure fexpr)
                                                  do
                                                    let condv419 ← ((do
                                                      let andx415 ← (do
                                                      let a0 ← (do
                                                        let o ← (pure qmexpr)
                                                        Clj.jfield o "kind")
                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let andp416 ← Clj.asBool andx415
                                                      if andp416 then
                                                        (do
                                                          let andy417 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_409)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andq418 ← Clj.asBool andy417
                                                          pure (Value.bool andq418))
                                                      else pure (Value.bool false)))
                                                    let condb420 ← Clj.asBool condv419
                                                    if condb420 then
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
                                                        let a6 ← (pure args_409)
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
                                                  let a5 ← (pure args_409)
                                                  let a6 ← (pure tailPosition)
                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                      else
                        do
                          let condv425 ← ((do
                            let andx405 ← ((do
                            let andx401 ← (do
                            let x ← (pure fexpr)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                            pure (Value.bool b))
                            let andp402 ← Clj.asBool andx401
                            if andp402 then
                              (do
                                let andy403 ← (do
                            let a0 ← (do
                              let a0 ← (pure form)
                              Clj.javaCountV a0)
                            let a1 ← (pure (Value.long 2))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                                let andq404 ← Clj.asBool andy403
                                pure (Value.bool andq404))
                            else pure (Value.bool false)))
                            let andp406 ← Clj.asBool andx405
                            if andp406 then
                              (do
                                let andy407 ← (pure (Value.bool false))
                                let andq408 ← Clj.asBool andy407
                                pure (Value.bool andq408))
                            else pure (Value.bool false)))
                          let condb426 ← Clj.asBool condv425
                          if condb426 then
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
                              let mut args_409 := (← (pure (Value.vec [])))
                              do
                                let mut s_410 := (← (do
                                  let a0 ← (do
                                    let r ← (pure form)
                                    Clj.nextV r)
                                  Clj.seqV a0))
                                do
                                  let mut done3 := false
                                  while !done3 do
                                    do
                                      let condv411 ← (do
                                        let a0 ← (pure s_410)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb412 ← Clj.asBool condv411
                                      if condb412 then
                                        do
                                          args_409 := (← (do
                                            let r ← (pure args_409)
                                            let a0 ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (do
                                                let r ← (pure s_410)
                                                Clj.firstV r)
                                              Compiler_analyze_2 call [a0, a1])
                                            Clj.conjV r a0))
                                          do
                                            s_410 := (← (do
                                              let r ← (pure s_410)
                                              Clj.nextV r))
                                            pure ()
                                      else
                                        done3 := true
                                do
                                  let condv421 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                    pure (Value.bool b))
                                  let condb422 ← Clj.asBool condv421
                                  if condb422 then
                                    do
                                      let condv423 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure args_409)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 0))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                      let condb424 ← Clj.asBool condv423
                                      if condb424 then
                                        pure fexpr
                                      else
                                        Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let condv413 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                        pure (Value.bool b))
                                      let condb414 ← Clj.asBool condv413
                                      if condb414 then
                                        do
                                          let qmexpr ← (pure fexpr)
                                          do
                                            let condv419 ← ((do
                                              let andx415 ← (do
                                              let a0 ← (do
                                                let o ← (pure qmexpr)
                                                Clj.jfield o "kind")
                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andp416 ← Clj.asBool andx415
                                              if andp416 then
                                                (do
                                                  let andy417 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_409)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let andq418 ← Clj.asBool andy417
                                                  pure (Value.bool andq418))
                                              else pure (Value.bool false)))
                                            let condb420 ← Clj.asBool condv419
                                            if condb420 then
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
                                                let a6 ← (pure args_409)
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
                                          let a5 ← (pure args_409)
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
                  let condv457 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (Clj.jfield this "args")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb458 ← Clj.asBool condv457
                  if condb458 then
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
            let condv2655 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "LETFN_EXPRESSION"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb2656 ← Clj.asBool condv2655
            if condb2656 then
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
                        let condv3758 ← (do
                          let a0 ← (do
                            let r ← (do
                              let r ← (pure form)
                              Clj.firstV r)
                            pure Value.nil)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb3759 ← Clj.asBool condv3758
                        if condb3759 then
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
                              let condx3760 ← (do
                              let a0 ← (pure enclosingMethod)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let condp3761 ← Clj.asBool condx3760
                              if condp3761 then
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
                            let mut nm_3762 := (← (pure Value.nil))
                            do
                              let condv4309 ← (do
                                let x ← (do
                                  let a0 ← (pure form)
                                  Clj.secondV a0)
                                let b ← Clj.isInstance x "clojure.lang.Symbol"
                                pure (Value.bool b))
                              let condb4310 ← Clj.asBool condv4309
                              if condb4310 then
                                do
                                  nm_3762 := (← (do
                                    let a0 ← (pure form)
                                    Clj.secondV a0))
                                  do
                                    name := (← (do
                                      let a0 ← (do
                                        let a0 ← (do
                                          let r ← (pure nm_3762)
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
                                  let condv4311 ← (do
                                    let a0 ← (pure name)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                  let condb4312 ← Clj.asBool condv4311
                                  if condb4312 then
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
                                      let condv4313 ← (do
                                        let a0 ← (pure enclosingMethod)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb4314 ← Clj.asBool condv4313
                                      if condb4314 then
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
                                            let condv4587 ← (do
                                              let a0 ← (pure nm_3762)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb4588 ← Clj.asBool condv4587
                                            if condb4588 then
                                              do
                                                do
                                                  let v ← (do
                                                    let r ← (pure nm_3762)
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
                                              let condv4724 ← (do
                                                let x ← (do
                                                  let a0 ← (pure form)
                                                  Clj.secondV a0)
                                                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                pure (Value.bool b))
                                              let condb4725 ← Clj.asBool condv4724
                                              if condb4725 then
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
                                                    let mut methodArray_4726 := (← (do
                                                      let n ← (do
                                                        let a0 ← (pure (Value.long 20))
                                                        let a1 ← (pure (Value.long 1))
                                                        Clj.intAdd a0 a1)
                                                      let i ← Clj.asLong n
                                                      pure (Clj.jarrayNew i.toNat)))
                                                    do
                                                      let mut variadicMethod_4727 := (← (pure Value.nil))
                                                      do
                                                        let mut usesThis_4728 := (← (pure (Value.bool false)))
                                                        do
                                                          let mut s_4729 := (← (do
                                                            let a0 ← (pure form)
                                                            Clj.nextV a0))
                                                          do
                                                            let mut done218 := false
                                                            while !done218 do
                                                              do
                                                                let condv4748 ← (do
                                                                  let a0 ← (pure s_4729)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb4749 ← Clj.asBool condv4748
                                                                if condb4749 then
                                                                  do
                                                                    let f ← (do
                                                                      let a0 ← (pure fn)
                                                                      let a1 ← (do
                                                                        let a0 ← (pure s_4729)
                                                                        Clj.firstV a0)
                                                                      let a2 ← (pure rettag)
                                                                      FnMethod_parse call [a0, a1, a2])
                                                                    do
                                                                      let condv4738 ← (do
                                                                        let o ← (pure f)
                                                                        Clj.jfield o "usesThis")
                                                                      let condb4739 ← Clj.asBool condv4738
                                                                      if condb4739 then
                                                                        do
                                                                          usesThis_4728 := (← (pure (Value.bool true)))
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let condv4742 ← (do
                                                                          let r ← (pure f)
                                                                          let p ← Clj.jfield r "restParm"
                                                                          pure (Value.bool (!Clj.identicalV p Value.nil)))
                                                                        let condb4743 ← Clj.asBool condv4742
                                                                        if condb4743 then
                                                                          do
                                                                            let condv4744 ← (do
                                                                              let a0 ← (pure variadicMethod_4727)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb4745 ← Clj.asBool condv4744
                                                                            if condb4745 then
                                                                              do
                                                                                variadicMethod_4727 := (← (pure f))
                                                                                do
                                                                                  let condv4740 ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "prim")
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let condb4741 ← Clj.asBool condv4740
                                                                                  if condb4741 then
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
                                                                                    s_4729 := (← (do
                                                                                      let a0 ← (pure s_4729)
                                                                                      Clj.nextV a0))
                                                                                    pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                        else
                                                                          do
                                                                            let condv4746 ← (do
                                                                              let a0 ← (do
                                                                                let a ← (pure methodArray_4726)
                                                                                let i ← (do
                                                                                  let r ← (do
                                                                                    let o ← (pure f)
                                                                                    Clj.jfield o "reqParms")
                                                                                  Clj.javaCountV r)
                                                                                Clj.jarrayGet a i)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb4747 ← Clj.asBool condv4746
                                                                            if condb4747 then
                                                                              do
                                                                                methodArray_4726 := (← (do
                                                                                  let a ← (pure methodArray_4726)
                                                                                  let i ← (do
                                                                                    let r ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "reqParms")
                                                                                    Clj.javaCountV r)
                                                                                  let v ← (pure f)
                                                                                  Clj.jarraySet a i v))
                                                                                do
                                                                                  let condv4740 ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "prim")
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let condb4741 ← Clj.asBool condv4740
                                                                                  if condb4741 then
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
                                                                                    s_4729 := (← (do
                                                                                      let a0 ← (pure s_4729)
                                                                                      Clj.nextV a0))
                                                                                    pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  done218 := true
                                                          do
                                                            let condv4854 ← (do
                                                              let a0 ← (pure variadicMethod_4727)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb4855 ← Clj.asBool condv4854
                                                            if condb4855 then
                                                              do
                                                                let mut i_4856 := (← (do
                                                                  let a0 ← (do
                                                                    let r ← (do
                                                                      let o ← (pure variadicMethod_4727)
                                                                      Clj.jfield o "reqParms")
                                                                    Clj.javaCountV r)
                                                                  let a1 ← (pure (Value.long 1))
                                                                  Clj.intAdd a0 a1))
                                                                do
                                                                  let mut done224 := false
                                                                  while !done224 do
                                                                    do
                                                                      let condv4859 ← (do
                                                                        let a0 ← (pure i_4856)
                                                                        let a1 ← (pure (Value.long 20))
                                                                        Clj.lte a0 a1)
                                                                      let condb4860 ← Clj.asBool condv4859
                                                                      if condb4860 then
                                                                        do
                                                                          let condv4857 ← (do
                                                                            let a0 ← (do
                                                                              let a ← (pure methodArray_4726)
                                                                              let i ← (pure i_4856)
                                                                              Clj.jarrayGet a i)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let condb4858 ← Clj.asBool condv4857
                                                                          if condb4858 then
                                                                            do
                                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                                          else
                                                                            do
                                                                              i_4856 := (← (Clj.intAdd i_4856 (Value.long 1)))
                                                                              pure ()
                                                                      else
                                                                        done224 := true
                                                                do
                                                                  do
                                                                    let v ← ((do
                                                                      let andx4754 ← ((do
                                                                      let andx4750 ← (do
                                                                      let x ← (do
                                                                        let o ← (pure fn)
                                                                        Clj.jfield o "hasEnclosingMethod")
                                                                      let b ← Clj.asBool x
                                                                      pure (Value.bool (!b)))
                                                                      let andp4751 ← Clj.asBool andx4750
                                                                      if andp4751 then
                                                                        (do
                                                                          let andy4752 ← (do
                                                                      let a0 ← (do
                                                                        let r ← (do
                                                                          let o ← (pure fn)
                                                                          Clj.jfield o "closes")
                                                                        Clj.javaCountV r)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andq4753 ← Clj.asBool andy4752
                                                                          pure (Value.bool andq4753))
                                                                      else pure (Value.bool false)))
                                                                      let andp4755 ← Clj.asBool andx4754
                                                                      if andp4755 then
                                                                        (do
                                                                          let andy4756 ← (do
                                                                      let x ← (pure usesThis_4728)
                                                                      let b ← Clj.asBool x
                                                                      pure (Value.bool (!b)))
                                                                          let andq4757 ← Clj.asBool andy4756
                                                                          pure (Value.bool andq4757))
                                                                      else pure (Value.bool false)))
                                                                    fn := (← (Clj.jset fn "canBeDirect" v))
                                                                  do
                                                                    let mut methods_4758 := (← (pure Value.nil))
                                                                    do
                                                                      let mut i_4759 := (← (pure (Value.long 0)))
                                                                      do
                                                                        let mut done219 := false
                                                                        while !done219 do
                                                                          do
                                                                            let condv4762 ← (do
                                                                              let a0 ← (pure i_4759)
                                                                              let a1 ← (do
                                                                                let o ← (pure methodArray_4726)
                                                                                Clj.jarrayLength o)
                                                                              Clj.lt a0 a1)
                                                                            let condb4763 ← Clj.asBool condv4762
                                                                            if condb4763 then
                                                                              do
                                                                                let condv4760 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (pure methodArray_4726)
                                                                                    let i ← (pure i_4759)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let condb4761 ← Clj.asBool condv4760
                                                                                if condb4761 then
                                                                                  do
                                                                                    methods_4758 := (← (do
                                                                                      let a0 ← (pure methods_4758)
                                                                                      let a1 ← (do
                                                                                        let a ← (pure methodArray_4726)
                                                                                        let i ← (pure i_4759)
                                                                                        Clj.jarrayGet a i)
                                                                                      Clj.conjV a0 a1))
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                                                                do
                                                                                  i_4759 := (← (Clj.intAdd i_4759 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              done219 := true
                                                                      do
                                                                        let condv4808 ← (do
                                                                          let a0 ← (pure variadicMethod_4727)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb4809 ← Clj.asBool condv4808
                                                                        if condb4809 then
                                                                          do
                                                                            methods_4758 := (← (do
                                                                              let a0 ← (pure methods_4758)
                                                                              let a1 ← (pure variadicMethod_4727)
                                                                              Clj.conjV a0 a1))
                                                                            pure ()
                                                                        else
                                                                          pure ()
                                                                        do
                                                                          let condv4829 ← (do
                                                                            let o ← (pure fn)
                                                                            Clj.jfield o "canBeDirect")
                                                                          let condb4830 ← Clj.asBool condv4829
                                                                          if condb4830 then
                                                                            do
                                                                              do
                                                                                let srcv ← (pure methods_4758)
                                                                                let xs223 ← Clj.seqList srcv
                                                                                let mut idx223 := 0
                                                                                while idx223 < xs223.length do
                                                                                  do
                                                                                    let fm := xs223.getD idx223 Value.nil
                                                                                    do
                                                                                      let condv4831 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure fm)
                                                                                          Clj.jfield o "locals")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                      let condb4832 ← Clj.asBool condv4831
                                                                                      if condb4832 then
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
                                                                                                  let condv4833 ← (do
                                                                                                    let o ← (pure lb)
                                                                                                    Clj.jfield o "isArg")
                                                                                                  let condb4834 ← Clj.asBool condv4833
                                                                                                  if condb4834 then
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
                                                                              let v ← (pure methods_4758)
                                                                              fn := (← (Clj.jset fn "methods" v))
                                                                            do
                                                                              do
                                                                                let v ← (pure variadicMethod_4727)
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
                                                                                              let mut fmeta_4835 := (← (pure Value.nil))
                                                                                              do
                                                                                                let condv4844 ← (do
                                                                                                  let a0 ← (pure fmeta_4835)
                                                                                                  let a1 ← (pure Value.nil)
                                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                                let condb4845 ← Clj.asBool condv4844
                                                                                                if condb4845 then
                                                                                                  do
                                                                                                    fmeta_4835 := (← (do
                                                                                                      let r ← (do
                                                                                                        let r ← (do
                                                                                                          let r ← (do
                                                                                                            let r ← (pure fmeta_4835)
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
                                                                                                        let a0 ← (pure fmeta_4835)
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
                                                                                                        let condv4850 ← (do
                                                                                                          let o ← (pure fn)
                                                                                                          Clj.jfield o "hasMeta")
                                                                                                        let condb4851 ← Clj.asBool condv4850
                                                                                                        if condb4851 then
                                                                                                          do
                                                                                                            let a0 ← (pure fn)
                                                                                                            let a1 ← (do
                                                                                                              let a0 ← ((do
                                                                                                                let condx4852 ← (do
                                                                                                                let a0 ← (pure context)
                                                                                                                let a1 ← (pure (Value.kw "EVAL"))
                                                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                                let condp4853 ← Clj.asBool condx4852
                                                                                                                if condp4853 then
                                                                                                                  pure context
                                                                                                                else
                                                                                                                  pure (Value.kw "EXPRESSION")))
                                                                                                              let a1 ← (pure fmeta_4835)
                                                                                                              MapExpr_parse call [a0, a1])
                                                                                                            MetaExpr_new call [a0, a1]
                                                                                                        else
                                                                                                          pure fn
                                                            else
                                                              do
                                                                do
                                                                  let v ← ((do
                                                                    let andx4754 ← ((do
                                                                    let andx4750 ← (do
                                                                    let x ← (do
                                                                      let o ← (pure fn)
                                                                      Clj.jfield o "hasEnclosingMethod")
                                                                    let b ← Clj.asBool x
                                                                    pure (Value.bool (!b)))
                                                                    let andp4751 ← Clj.asBool andx4750
                                                                    if andp4751 then
                                                                      (do
                                                                        let andy4752 ← (do
                                                                    let a0 ← (do
                                                                      let r ← (do
                                                                        let o ← (pure fn)
                                                                        Clj.jfield o "closes")
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andq4753 ← Clj.asBool andy4752
                                                                        pure (Value.bool andq4753))
                                                                    else pure (Value.bool false)))
                                                                    let andp4755 ← Clj.asBool andx4754
                                                                    if andp4755 then
                                                                      (do
                                                                        let andy4756 ← (do
                                                                    let x ← (pure usesThis_4728)
                                                                    let b ← Clj.asBool x
                                                                    pure (Value.bool (!b)))
                                                                        let andq4757 ← Clj.asBool andy4756
                                                                        pure (Value.bool andq4757))
                                                                    else pure (Value.bool false)))
                                                                  fn := (← (Clj.jset fn "canBeDirect" v))
                                                                do
                                                                  let mut methods_4758 := (← (pure Value.nil))
                                                                  do
                                                                    let mut i_4759 := (← (pure (Value.long 0)))
                                                                    do
                                                                      let mut done219 := false
                                                                      while !done219 do
                                                                        do
                                                                          let condv4762 ← (do
                                                                            let a0 ← (pure i_4759)
                                                                            let a1 ← (do
                                                                              let o ← (pure methodArray_4726)
                                                                              Clj.jarrayLength o)
                                                                            Clj.lt a0 a1)
                                                                          let condb4763 ← Clj.asBool condv4762
                                                                          if condb4763 then
                                                                            do
                                                                              let condv4760 ← (do
                                                                                let a0 ← (do
                                                                                  let a ← (pure methodArray_4726)
                                                                                  let i ← (pure i_4759)
                                                                                  Clj.jarrayGet a i)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let condb4761 ← Clj.asBool condv4760
                                                                              if condb4761 then
                                                                                do
                                                                                  methods_4758 := (← (do
                                                                                    let a0 ← (pure methods_4758)
                                                                                    let a1 ← (do
                                                                                      let a ← (pure methodArray_4726)
                                                                                      let i ← (pure i_4759)
                                                                                      Clj.jarrayGet a i)
                                                                                    Clj.conjV a0 a1))
                                                                                  pure ()
                                                                              else
                                                                                pure ()
                                                                              do
                                                                                i_4759 := (← (Clj.intAdd i_4759 (Value.long 1)))
                                                                                pure ()
                                                                          else
                                                                            done219 := true
                                                                    do
                                                                      let condv4808 ← (do
                                                                        let a0 ← (pure variadicMethod_4727)
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let condb4809 ← Clj.asBool condv4808
                                                                      if condb4809 then
                                                                        do
                                                                          methods_4758 := (← (do
                                                                            let a0 ← (pure methods_4758)
                                                                            let a1 ← (pure variadicMethod_4727)
                                                                            Clj.conjV a0 a1))
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let condv4829 ← (do
                                                                          let o ← (pure fn)
                                                                          Clj.jfield o "canBeDirect")
                                                                        let condb4830 ← Clj.asBool condv4829
                                                                        if condb4830 then
                                                                          do
                                                                            do
                                                                              let srcv ← (pure methods_4758)
                                                                              let xs223 ← Clj.seqList srcv
                                                                              let mut idx223 := 0
                                                                              while idx223 < xs223.length do
                                                                                do
                                                                                  let fm := xs223.getD idx223 Value.nil
                                                                                  do
                                                                                    let condv4831 ← (do
                                                                                      let a0 ← (do
                                                                                        let o ← (pure fm)
                                                                                        Clj.jfield o "locals")
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb4832 ← Clj.asBool condv4831
                                                                                    if condb4832 then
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
                                                                                                let condv4833 ← (do
                                                                                                  let o ← (pure lb)
                                                                                                  Clj.jfield o "isArg")
                                                                                                let condb4834 ← Clj.asBool condv4833
                                                                                                if condb4834 then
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
                                                                            let v ← (pure methods_4758)
                                                                            fn := (← (Clj.jset fn "methods" v))
                                                                          do
                                                                            do
                                                                              let v ← (pure variadicMethod_4727)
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
                                                                                            let mut fmeta_4835 := (← (pure Value.nil))
                                                                                            do
                                                                                              let condv4844 ← (do
                                                                                                let a0 ← (pure fmeta_4835)
                                                                                                let a1 ← (pure Value.nil)
                                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                              let condb4845 ← Clj.asBool condv4844
                                                                                              if condb4845 then
                                                                                                do
                                                                                                  fmeta_4835 := (← (do
                                                                                                    let r ← (do
                                                                                                      let r ← (do
                                                                                                        let r ← (do
                                                                                                          let r ← (pure fmeta_4835)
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
                                                                                                      let a0 ← (pure fmeta_4835)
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
                                                                                                      let condv4850 ← (do
                                                                                                        let o ← (pure fn)
                                                                                                        Clj.jfield o "hasMeta")
                                                                                                      let condb4851 ← Clj.asBool condv4850
                                                                                                      if condb4851 then
                                                                                                        do
                                                                                                          let a0 ← (pure fn)
                                                                                                          let a1 ← (do
                                                                                                            let a0 ← ((do
                                                                                                              let condx4852 ← (do
                                                                                                              let a0 ← (pure context)
                                                                                                              let a1 ← (pure (Value.kw "EVAL"))
                                                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                              let condp4853 ← Clj.asBool condx4852
                                                                                                              if condp4853 then
                                                                                                                pure context
                                                                                                              else
                                                                                                                pure (Value.kw "EXPRESSION")))
                                                                                                            let a1 ← (pure fmeta_4835)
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
                          let condv6015 ← (do
                            let a0 ← (do
                              let o ← (pure method)
                              Clj.jfield o "prim")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb6016 ← Clj.asBool condv6015
                          if condb6016 then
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
                            let condv6595 ← (do
                              let x ← (pure rettag)
                              let b ← Clj.isInstance x "java.lang.String"
                              pure (Value.bool b))
                            let condb6596 ← Clj.asBool condv6595
                            if condb6596 then
                              do
                                rettag := (← (do
                                  let a0 ← (pure Value.nil)
                                  let a1 ← (pure rettag)
                                  Clj.externalV "unmodeled static: clojure.lang.Symbol/intern"))
                                pure ()
                            else
                              pure ()
                            do
                              let condv6885 ← (do
                                let x ← (do
                                  let x ← (pure rettag)
                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                  pure (Value.bool b))
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb6886 ← Clj.asBool condv6885
                              if condb6886 then
                                do
                                  rettag := (← (pure Value.nil))
                                  pure ()
                              else
                                pure ()
                              do
                                let condv7027 ← (do
                                  let a0 ← (pure rettag)
                                  let a1 ← (pure Value.nil)
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let condb7028 ← Clj.asBool condv7027
                                if condb7028 then
                                  do
                                    let retstr ← (do
                                      let r ← (pure rettag)
                                      pure (Clj.symbolField r "name"))
                                    do
                                      let condv7033 ← (do
                                        let x ← ((do
                                          let andx7029 ← (do
                                          let r ← (pure retstr)
                                          let a0 ← (pure (Value.str "long"))
                                          Clj.equivV r a0)
                                          let andp7030 ← Clj.asBool andx7029
                                          if andp7030 then
                                            pure (Value.bool true)
                                          else
                                            (do
                                              let andy7031 ← (do
                                          let r ← (pure retstr)
                                          let a0 ← (pure (Value.str "double"))
                                          Clj.equivV r a0)
                                              let andq7032 ← Clj.asBool andy7031
                                              pure (Value.bool andq7032))))
                                        let b ← Clj.asBool x
                                        pure (Value.bool (!b)))
                                      let condb7034 ← Clj.asBool condv7033
                                      if condb7034 then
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
                                    let condv7167 ← (pure (Value.bool false))
                                    let condb7168 ← Clj.asBool condv7167
                                    if condb7168 then
                                      do
                                        let condv7173 ← (do
                                          let x ← ((do
                                            let andx7169 ← (do
                                            let a0 ← (do
                                              let o ← (pure method)
                                              Clj.jfield o "retClass")
                                            let a1 ← (pure (Value.str "double"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andp7170 ← Clj.asBool andx7169
                                            if andp7170 then
                                              pure (Value.bool true)
                                            else
                                              (do
                                                let andy7171 ← (do
                                            let a0 ← (do
                                              let o ← (pure method)
                                              Clj.jfield o "retClass")
                                            let a1 ← (pure (Value.str "long"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let andq7172 ← Clj.asBool andy7171
                                                pure (Value.bool andq7172))))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                        let condb7174 ← Clj.asBool condv7173
                                        if condb7174 then
                                          Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv7100 ← (do
                                              let a0 ← (do
                                                let o ← (pure objx)
                                                Clj.jfield o "thisName")
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb7101 ← Clj.asBool condv7100
                                            if condb7101 then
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
                                              let mut state_7102 := (← (pure (Value.kw "REQ")))
                                              do
                                                let mut argLocals_7103 := (← (pure (Value.vec [])))
                                                do
                                                  let argtypes ← (pure (Value.vec []))
                                                  do
                                                    let argclasses ← (pure (Value.vec []))
                                                    do
                                                      let mut i_7104 := (← (pure (Value.long 0)))
                                                      do
                                                        let mut done63 := false
                                                        while !done63 do
                                                          do
                                                            let condv7152 ← (do
                                                              let a0 ← (pure i_7104)
                                                              let a1 ← (do
                                                                let r ← (pure parms)
                                                                Clj.javaCountV r)
                                                              Clj.lt a0 a1)
                                                            let condb7153 ← Clj.asBool condv7152
                                                            if condb7153 then
                                                              do
                                                                let condv7150 ← (do
                                                                  let x ← (do
                                                                    let x ← (do
                                                                      let r ← (pure parms)
                                                                      let a0 ← (pure i_7104)
                                                                      Clj.vectorNthV r a0)
                                                                    let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool x
                                                                  pure (Value.bool (!b)))
                                                                let condb7151 ← Clj.asBool condv7150
                                                                if condb7151 then
                                                                  do
                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  do
                                                                    let p ← (do
                                                                      let r ← (pure parms)
                                                                      let a0 ← (pure i_7104)
                                                                      Clj.vectorNthV r a0)
                                                                    do
                                                                      let condv7148 ← (do
                                                                        let a0 ← (do
                                                                          let r ← (pure p)
                                                                          pure (Clj.symbolField r "ns"))
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let condb7149 ← Clj.asBool condv7148
                                                                      if condb7149 then
                                                                        do
                                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                                      else
                                                                        do
                                                                          let condv7105 ← (do
                                                                            let r ← (pure p)
                                                                            let a0 ← (pure (Value.sym "&"))
                                                                            Clj.equivV r a0)
                                                                          let condb7106 ← Clj.asBool condv7105
                                                                          if condb7106 then
                                                                            do
                                                                              let condv7107 ← (do
                                                                                let a0 ← (pure state_7102)
                                                                                let a1 ← (pure (Value.kw "REQ"))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let condb7108 ← Clj.asBool condv7107
                                                                              if condb7108 then
                                                                                do
                                                                                  state_7102 := (← (pure (Value.kw "REST")))
                                                                                  do
                                                                                    i_7104 := (← (Clj.intAdd i_7104 (Value.long 1)))
                                                                                    pure ()
                                                                              else
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                          else
                                                                            do
                                                                              let mut pc_7109 := (← (pure Value.nil))
                                                                              do
                                                                                let condv7146 ← ((do
                                                                                  let andx7114 ← (pure (Value.bool false))
                                                                                  let andp7115 ← Clj.asBool andx7114
                                                                                  if andp7115 then
                                                                                    (do
                                                                                      let andy7116 ← (do
                                                                                  let x ← ((do
                                                                                    let andx7110 ← (do
                                                                                    let a0 ← (pure pc_7109)
                                                                                    let a1 ← (pure (Value.str "double"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7111 ← Clj.asBool andx7110
                                                                                    if andp7111 then
                                                                                      pure (Value.bool true)
                                                                                    else
                                                                                      (do
                                                                                        let andy7112 ← (do
                                                                                    let a0 ← (pure pc_7109)
                                                                                    let a1 ← (pure (Value.str "long"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andq7113 ← Clj.asBool andy7112
                                                                                        pure (Value.bool andq7113))))
                                                                                  let b ← Clj.asBool x
                                                                                  pure (Value.bool (!b)))
                                                                                      let andq7117 ← Clj.asBool andy7116
                                                                                      pure (Value.bool andq7117))
                                                                                  else pure (Value.bool false)))
                                                                                let condb7147 ← Clj.asBool condv7146
                                                                                if condb7147 then
                                                                                  do
                                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                                else
                                                                                  do
                                                                                    let condv7144 ← ((do
                                                                                      let andx7118 ← (do
                                                                                      let a0 ← (pure state_7102)
                                                                                      let a1 ← (pure (Value.kw "REST"))
                                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andp7119 ← Clj.asBool andx7118
                                                                                      if andp7119 then
                                                                                        (do
                                                                                          let andy7120 ← (do
                                                                                      let a0 ← (pure Value.nil)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                          let andq7121 ← Clj.asBool andy7120
                                                                                          pure (Value.bool andq7121))
                                                                                      else pure (Value.bool false)))
                                                                                    let condb7145 ← Clj.asBool condv7144
                                                                                    if condb7145 then
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                                    else
                                                                                      do
                                                                                        let condv7142 ← ((do
                                                                                          let andx7122 ← (do
                                                                                          let a0 ← (pure state_7102)
                                                                                          let a1 ← (pure (Value.kw "REST"))
                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let andp7123 ← Clj.asBool andx7122
                                                                                          if andp7123 then
                                                                                            (do
                                                                                              let andy7124 ← (do
                                                                                          let a0 ← (do
                                                                                            let o ← (pure method)
                                                                                            Clj.jfield o "prim")
                                                                                          let a1 ← (pure Value.nil)
                                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                              let andq7125 ← Clj.asBool andy7124
                                                                                              pure (Value.bool andq7125))
                                                                                          else pure (Value.bool false)))
                                                                                        let condb7143 ← Clj.asBool condv7142
                                                                                        if condb7143 then
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                        else
                                                                                          do
                                                                                            let condv7133 ← (do
                                                                                              let a0 ← (pure state_7102)
                                                                                              let a1 ← (pure (Value.kw "REST"))
                                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let condb7134 ← Clj.asBool condv7133
                                                                                            if condb7134 then
                                                                                              do
                                                                                                pc_7109 := (← (pure (Value.str "clojure.lang.ISeq")))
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
                                                                                                  let a0 ← (pure pc_7109)
                                                                                                  Clj.conjV r a0)
                                                                                                do
                                                                                                  let lb ← ((do
                                                                                                    let condx7137 ← (pure (Value.bool false))
                                                                                                    let condp7138 ← Clj.asBool condx7137
                                                                                                    if condp7138 then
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
                                                                                                          let condx7135 ← (do
                                                                                                          let a0 ← (pure state_7102)
                                                                                                          let a1 ← (pure (Value.kw "REST"))
                                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                          let condp7136 ← Clj.asBool condx7135
                                                                                                          if condp7136 then
                                                                                                            Clj.externalV "unmodeled static field: clojure.lang.Compiler/ISEQ"
                                                                                                          else
                                                                                                            pure Value.nil))
                                                                                                        let a2 ← (pure Value.nil)
                                                                                                        let a3 ← (pure (Value.bool true))
                                                                                                        Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                                                                  do
                                                                                                    argLocals_7103 := (← (do
                                                                                                      let r ← (pure argLocals_7103)
                                                                                                      let a0 ← (pure lb)
                                                                                                      Clj.conjV r a0))
                                                                                                    do
                                                                                                      let switchv7139 ← (pure state_7102)
                                                                                                      let labelv7140 ← (pure (Value.kw "REST"))
                                                                                                      let labelv7141 ← (pure (Value.kw "REQ"))
                                                                                                      if Clj.identicalV switchv7139 labelv7141 then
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
                                                                                                        if Clj.identicalV switchv7139 labelv7140 then
                                                                                                          do
                                                                                                            do
                                                                                                              let v ← (pure lb)
                                                                                                              method := (← (Clj.jset method "restParm" v))
                                                                                                            do
                                                                                                              state_7102 := (← (pure (Value.kw "DONE")))
                                                                                                              pure ()
                                                                                                        else
                                                                                                          if false then
                                                                                                            do
                                                                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                                                                          else
                                                                                                            do
                                                                                                              i_7104 := (← (Clj.intAdd i_7104 (Value.long 1)))
                                                                                                              pure ()
                                                                                                      do
                                                                                                        i_7104 := (← (Clj.intAdd i_7104 (Value.long 1)))
                                                                                                        pure ()
                                                            else
                                                              done63 := true
                                                      do
                                                        let condv7165 ← (do
                                                          let a0 ← (do
                                                            let r ← (do
                                                              let o ← (pure method)
                                                              Clj.jfield o "reqParms")
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure (Value.long 20))
                                                          Clj.gt a0 a1)
                                                        let condb7166 ← Clj.asBool condv7165
                                                        if condb7166 then
                                                          Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let _ ← (do
                                                              let a0 ← (pure argLocals_7103)
                                                              pure Value.nil)
                                                            do
                                                              do
                                                                let v ← (pure argLocals_7103)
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
                                                                    let condv7154 ← (do
                                                                      let a0 ← (do
                                                                        let o ← (pure method)
                                                                        Clj.jfield o "prim")
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb7155 ← Clj.asBool condv7154
                                                                    if condb7155 then
                                                                      do
                                                                        let mut i_7156 := (← (pure (Value.long 0)))
                                                                        do
                                                                          let mut done64 := false
                                                                          while !done64 do
                                                                            do
                                                                              let condv7163 ← (do
                                                                                let a0 ← (pure i_7156)
                                                                                let a1 ← (do
                                                                                  let o ← (do
                                                                                    let o ← (pure method)
                                                                                    Clj.jfield o "argclasses")
                                                                                  Clj.jarrayLength o)
                                                                                Clj.lt a0 a1)
                                                                              let condb7164 ← Clj.asBool condv7163
                                                                              if condb7164 then
                                                                                do
                                                                                  let condv7161 ← ((do
                                                                                    let andx7157 ← (do
                                                                                    let a0 ← (do
                                                                                      let a ← (do
                                                                                        let o ← (pure method)
                                                                                        Clj.jfield o "argclasses")
                                                                                      let i ← (pure i_7156)
                                                                                      Clj.jarrayGet a i)
                                                                                    let a1 ← (pure (Value.str "long"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7158 ← Clj.asBool andx7157
                                                                                    if andp7158 then
                                                                                      pure (Value.bool true)
                                                                                    else
                                                                                      (do
                                                                                        let andy7159 ← (do
                                                                                    let a0 ← (do
                                                                                      let a ← (do
                                                                                        let o ← (pure method)
                                                                                        Clj.jfield o "argclasses")
                                                                                      let i ← (pure i_7156)
                                                                                      Clj.jarrayGet a i)
                                                                                    let a1 ← (pure (Value.str "double"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andq7160 ← Clj.asBool andy7159
                                                                                        pure (Value.bool andq7160))))
                                                                                  let condb7162 ← Clj.asBool condv7161
                                                                                  if condb7162 then
                                                                                    do
                                                                                      let _ ← (Clj.ARun.getAndIncLocalNum)
                                                                                      pure ()
                                                                                  else
                                                                                    pure ()
                                                                                  do
                                                                                    i_7156 := (← (Clj.intAdd i_7156 (Value.long 1)))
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
                                          let condv7100 ← (do
                                            let a0 ← (do
                                              let o ← (pure objx)
                                              Clj.jfield o "thisName")
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let condb7101 ← Clj.asBool condv7100
                                          if condb7101 then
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
                                            let mut state_7102 := (← (pure (Value.kw "REQ")))
                                            do
                                              let mut argLocals_7103 := (← (pure (Value.vec [])))
                                              do
                                                let argtypes ← (pure (Value.vec []))
                                                do
                                                  let argclasses ← (pure (Value.vec []))
                                                  do
                                                    let mut i_7104 := (← (pure (Value.long 0)))
                                                    do
                                                      let mut done63 := false
                                                      while !done63 do
                                                        do
                                                          let condv7152 ← (do
                                                            let a0 ← (pure i_7104)
                                                            let a1 ← (do
                                                              let r ← (pure parms)
                                                              Clj.javaCountV r)
                                                            Clj.lt a0 a1)
                                                          let condb7153 ← Clj.asBool condv7152
                                                          if condb7153 then
                                                            do
                                                              let condv7150 ← (do
                                                                let x ← (do
                                                                  let x ← (do
                                                                    let r ← (pure parms)
                                                                    let a0 ← (pure i_7104)
                                                                    Clj.vectorNthV r a0)
                                                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                  pure (Value.bool b))
                                                                let b ← Clj.asBool x
                                                                pure (Value.bool (!b)))
                                                              let condb7151 ← Clj.asBool condv7150
                                                              if condb7151 then
                                                                do
                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                              else
                                                                do
                                                                  let p ← (do
                                                                    let r ← (pure parms)
                                                                    let a0 ← (pure i_7104)
                                                                    Clj.vectorNthV r a0)
                                                                  do
                                                                    let condv7148 ← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure p)
                                                                        pure (Clj.symbolField r "ns"))
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb7149 ← Clj.asBool condv7148
                                                                    if condb7149 then
                                                                      do
                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                    else
                                                                      do
                                                                        let condv7105 ← (do
                                                                          let r ← (pure p)
                                                                          let a0 ← (pure (Value.sym "&"))
                                                                          Clj.equivV r a0)
                                                                        let condb7106 ← Clj.asBool condv7105
                                                                        if condb7106 then
                                                                          do
                                                                            let condv7107 ← (do
                                                                              let a0 ← (pure state_7102)
                                                                              let a1 ← (pure (Value.kw "REQ"))
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb7108 ← Clj.asBool condv7107
                                                                            if condb7108 then
                                                                              do
                                                                                state_7102 := (← (pure (Value.kw "REST")))
                                                                                do
                                                                                  i_7104 := (← (Clj.intAdd i_7104 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                        else
                                                                          do
                                                                            let mut pc_7109 := (← (pure Value.nil))
                                                                            do
                                                                              let condv7146 ← ((do
                                                                                let andx7114 ← (pure (Value.bool false))
                                                                                let andp7115 ← Clj.asBool andx7114
                                                                                if andp7115 then
                                                                                  (do
                                                                                    let andy7116 ← (do
                                                                                let x ← ((do
                                                                                  let andx7110 ← (do
                                                                                  let a0 ← (pure pc_7109)
                                                                                  let a1 ← (pure (Value.str "double"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp7111 ← Clj.asBool andx7110
                                                                                  if andp7111 then
                                                                                    pure (Value.bool true)
                                                                                  else
                                                                                    (do
                                                                                      let andy7112 ← (do
                                                                                  let a0 ← (pure pc_7109)
                                                                                  let a1 ← (pure (Value.str "long"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq7113 ← Clj.asBool andy7112
                                                                                      pure (Value.bool andq7113))))
                                                                                let b ← Clj.asBool x
                                                                                pure (Value.bool (!b)))
                                                                                    let andq7117 ← Clj.asBool andy7116
                                                                                    pure (Value.bool andq7117))
                                                                                else pure (Value.bool false)))
                                                                              let condb7147 ← Clj.asBool condv7146
                                                                              if condb7147 then
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                              else
                                                                                do
                                                                                  let condv7144 ← ((do
                                                                                    let andx7118 ← (do
                                                                                    let a0 ← (pure state_7102)
                                                                                    let a1 ← (pure (Value.kw "REST"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7119 ← Clj.asBool andx7118
                                                                                    if andp7119 then
                                                                                      (do
                                                                                        let andy7120 ← (do
                                                                                    let a0 ← (pure Value.nil)
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                        let andq7121 ← Clj.asBool andy7120
                                                                                        pure (Value.bool andq7121))
                                                                                    else pure (Value.bool false)))
                                                                                  let condb7145 ← Clj.asBool condv7144
                                                                                  if condb7145 then
                                                                                    do
                                                                                      let _ ← (Clj.externalV "Java throw at line None")
                                                                                  else
                                                                                    do
                                                                                      let condv7142 ← ((do
                                                                                        let andx7122 ← (do
                                                                                        let a0 ← (pure state_7102)
                                                                                        let a1 ← (pure (Value.kw "REST"))
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andp7123 ← Clj.asBool andx7122
                                                                                        if andp7123 then
                                                                                          (do
                                                                                            let andy7124 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure method)
                                                                                          Clj.jfield o "prim")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                            let andq7125 ← Clj.asBool andy7124
                                                                                            pure (Value.bool andq7125))
                                                                                        else pure (Value.bool false)))
                                                                                      let condb7143 ← Clj.asBool condv7142
                                                                                      if condb7143 then
                                                                                        do
                                                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                                                      else
                                                                                        do
                                                                                          let condv7133 ← (do
                                                                                            let a0 ← (pure state_7102)
                                                                                            let a1 ← (pure (Value.kw "REST"))
                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let condb7134 ← Clj.asBool condv7133
                                                                                          if condb7134 then
                                                                                            do
                                                                                              pc_7109 := (← (pure (Value.str "clojure.lang.ISeq")))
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
                                                                                                let a0 ← (pure pc_7109)
                                                                                                Clj.conjV r a0)
                                                                                              do
                                                                                                let lb ← ((do
                                                                                                  let condx7137 ← (pure (Value.bool false))
                                                                                                  let condp7138 ← Clj.asBool condx7137
                                                                                                  if condp7138 then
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
                                                                                                        let condx7135 ← (do
                                                                                                        let a0 ← (pure state_7102)
                                                                                                        let a1 ← (pure (Value.kw "REST"))
                                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                        let condp7136 ← Clj.asBool condx7135
                                                                                                        if condp7136 then
                                                                                                          Clj.externalV "unmodeled static field: clojure.lang.Compiler/ISEQ"
                                                                                                        else
                                                                                                          pure Value.nil))
                                                                                                      let a2 ← (pure Value.nil)
                                                                                                      let a3 ← (pure (Value.bool true))
                                                                                                      Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                                                                do
                                                                                                  argLocals_7103 := (← (do
                                                                                                    let r ← (pure argLocals_7103)
                                                                                                    let a0 ← (pure lb)
                                                                                                    Clj.conjV r a0))
                                                                                                  do
                                                                                                    let switchv7139 ← (pure state_7102)
                                                                                                    let labelv7140 ← (pure (Value.kw "REST"))
                                                                                                    let labelv7141 ← (pure (Value.kw "REQ"))
                                                                                                    if Clj.identicalV switchv7139 labelv7141 then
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
                                                                                                      if Clj.identicalV switchv7139 labelv7140 then
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (pure lb)
                                                                                                            method := (← (Clj.jset method "restParm" v))
                                                                                                          do
                                                                                                            state_7102 := (← (pure (Value.kw "DONE")))
                                                                                                            pure ()
                                                                                                      else
                                                                                                        if false then
                                                                                                          do
                                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                                        else
                                                                                                          do
                                                                                                            i_7104 := (← (Clj.intAdd i_7104 (Value.long 1)))
                                                                                                            pure ()
                                                                                                    do
                                                                                                      i_7104 := (← (Clj.intAdd i_7104 (Value.long 1)))
                                                                                                      pure ()
                                                          else
                                                            done63 := true
                                                    do
                                                      let condv7165 ← (do
                                                        let a0 ← (do
                                                          let r ← (do
                                                            let o ← (pure method)
                                                            Clj.jfield o "reqParms")
                                                          Clj.javaCountV r)
                                                        let a1 ← (pure (Value.long 20))
                                                        Clj.gt a0 a1)
                                                      let condb7166 ← Clj.asBool condv7165
                                                      if condb7166 then
                                                        Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let _ ← (do
                                                            let a0 ← (pure argLocals_7103)
                                                            pure Value.nil)
                                                          do
                                                            do
                                                              let v ← (pure argLocals_7103)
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
                                                                  let condv7154 ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure method)
                                                                      Clj.jfield o "prim")
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb7155 ← Clj.asBool condv7154
                                                                  if condb7155 then
                                                                    do
                                                                      let mut i_7156 := (← (pure (Value.long 0)))
                                                                      do
                                                                        let mut done64 := false
                                                                        while !done64 do
                                                                          do
                                                                            let condv7163 ← (do
                                                                              let a0 ← (pure i_7156)
                                                                              let a1 ← (do
                                                                                let o ← (do
                                                                                  let o ← (pure method)
                                                                                  Clj.jfield o "argclasses")
                                                                                Clj.jarrayLength o)
                                                                              Clj.lt a0 a1)
                                                                            let condb7164 ← Clj.asBool condv7163
                                                                            if condb7164 then
                                                                              do
                                                                                let condv7161 ← ((do
                                                                                  let andx7157 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (do
                                                                                      let o ← (pure method)
                                                                                      Clj.jfield o "argclasses")
                                                                                    let i ← (pure i_7156)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure (Value.str "long"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp7158 ← Clj.asBool andx7157
                                                                                  if andp7158 then
                                                                                    pure (Value.bool true)
                                                                                  else
                                                                                    (do
                                                                                      let andy7159 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (do
                                                                                      let o ← (pure method)
                                                                                      Clj.jfield o "argclasses")
                                                                                    let i ← (pure i_7156)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure (Value.str "double"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq7160 ← Clj.asBool andy7159
                                                                                      pure (Value.bool andq7160))))
                                                                                let condb7162 ← Clj.asBool condv7161
                                                                                if condb7162 then
                                                                                  do
                                                                                    let _ ← (Clj.ARun.getAndIncLocalNum)
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                                                                do
                                                                                  i_7156 := (← (Clj.intAdd i_7156 (Value.long 1)))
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
          let condv7189 ← (do
            let a0 ← (do
              let a0 ← (pure forms)
              Clj.firstV a0)
            let a1 ← (pure (Value.sym "do"))
            Clj.equivV a0 a1)
          let condb7190 ← Clj.asBool condv7189
          if condb7190 then
            do
              forms := (← (do
                let a0 ← (pure forms)
                Clj.nextV a0))
              pure ()
          else
            pure ()
          do
            let mut exprs_7191 := (← (pure (Value.vec [])))
            do
              do
                let mut done2 := false
                while !done2 do
                  do
                    let condv7202 ← (do
                      let a0 ← (pure forms)
                      let a1 ← (pure Value.nil)
                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let condb7203 ← Clj.asBool condv7202
                    if condb7203 then
                      do
                        let e ← ((do
                          let condx7200 ← ((do
                          let andx7196 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let andp7197 ← Clj.asBool andx7196
                          if andp7197 then
                            (do
                              let andy7198 ← ((do
                          let andx7192 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "STATEMENT"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7193 ← Clj.asBool andx7192
                          if andp7193 then
                            pure (Value.bool true)
                          else
                            (do
                              let andy7194 ← (do
                          let a0 ← (do
                            let r ← (pure forms)
                            Clj.nextV r)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andq7195 ← Clj.asBool andy7194
                              pure (Value.bool andq7195))))
                              let andq7199 ← Clj.asBool andy7198
                              pure (Value.bool andq7199))
                          else pure (Value.bool false)))
                          let condp7201 ← Clj.asBool condx7200
                          if condp7201 then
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
                          exprs_7191 := (← (do
                            let r ← (pure exprs_7191)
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
                let condv7204 ← (do
                  let a0 ← (do
                    let r ← (pure exprs_7191)
                    Clj.javaCountV r)
                  let a1 ← (pure (Value.long 0))
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb7205 ← Clj.asBool condv7204
                if condb7205 then
                  do
                    exprs_7191 := (← (do
                      let r ← (pure exprs_7191)
                      let a0 ← (pure (Value.jobj "clojure.lang.Compiler.NilExpr" []))
                      Clj.conjV r a0))
                    pure ()
                else
                  pure ()
                do
                  let a0 ← (pure exprs_7191)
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
              let condv7206 ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let a0 ← (do
                    let r ← (Clj.jfield this "exprs")
                    Clj.javaCountV r)
                  let a1 ← (pure (Value.long 1))
                  Clj.intSub a0 a1)
                Clj.lt a0 a1)
              let condb7207 ← Clj.asBool condv7206
              if condb7207 then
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
          let condv7222 ← (do
            let x ← (do
              let x ← (do
                let a0 ← (pure form)
                Clj.secondV a0)
              let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
              pure (Value.bool b))
            let b ← Clj.asBool x
            pure (Value.bool (!b)))
          let condb7223 ← Clj.asBool condv7222
          if condb7223 then
            Clj.externalV "Java throw at line None"
          else
            do
              let bindings ← (do
                let a0 ← (pure form)
                Clj.secondV a0)
              do
                let condv7220 ← (do
                  let a0 ← (do
                    let a0 ← (do
                      let r ← (pure bindings)
                      Clj.javaCountV r)
                    let a1 ← (pure (Value.long 2))
                    Clj.intRem a0 a1)
                  let a1 ← (pure (Value.long 0))
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                let condb7221 ← Clj.asBool condv7220
                if condb7221 then
                  Clj.externalV "Java throw at line None"
                else
                  do
                    let body ← (do
                      let a0 ← (do
                        let a0 ← (pure form)
                        Clj.nextV a0)
                      Clj.nextV a0)
                    do
                      let condv7218 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                      let condb7219 ← Clj.asBool condv7218
                      if condb7219 then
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
                                      let condv7212 ← (do
                                        let a0 ← (pure i)
                                        let a1 ← (do
                                          let r ← (pure bindings)
                                          Clj.javaCountV r)
                                        Clj.lt a0 a1)
                                      let condb7213 ← Clj.asBool condv7212
                                      if condb7213 then
                                        do
                                          let condv7210 ← (do
                                            let x ← (do
                                              let x ← (do
                                                let r ← (pure bindings)
                                                let a0 ← (pure i)
                                                Clj.vectorNthV r a0)
                                              let b ← Clj.isInstance x "clojure.lang.Symbol"
                                              pure (Value.bool b))
                                            let b ← Clj.asBool x
                                            pure (Value.bool (!b)))
                                          let condb7211 ← Clj.asBool condv7210
                                          if condb7211 then
                                            do
                                              let _ ← (Clj.externalV "Java throw at line None")
                                          else
                                            do
                                              let sym ← (do
                                                let r ← (pure bindings)
                                                let a0 ← (pure i)
                                                Clj.vectorNthV r a0)
                                              do
                                                let condv7208 ← (do
                                                  let a0 ← (do
                                                    let r ← (pure sym)
                                                    pure (Clj.symbolField r "ns"))
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let condb7209 ← Clj.asBool condv7208
                                                if condb7209 then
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
                                    let mut i_7214 := (← (pure (Value.long 0)))
                                    do
                                      let mut done2 := false
                                      while !done2 do
                                        do
                                          let condv7216 ← (do
                                            let a0 ← (pure i_7214)
                                            let a1 ← (do
                                              let r ← (pure bindings)
                                              Clj.javaCountV r)
                                            Clj.lt a0 a1)
                                          let condb7217 ← Clj.asBool condv7216
                                          if condb7217 then
                                            do
                                              let sym ← (do
                                                let r ← (pure bindings)
                                                let a0 ← (pure i_7214)
                                                Clj.vectorNthV r a0)
                                              do
                                                let init ← (do
                                                  let a0 ← (pure (Value.kw "LETFN_EXPRESSION"))
                                                  let a1 ← (do
                                                    let r ← (pure bindings)
                                                    let a0 ← (do
                                                      let a0 ← (pure i_7214)
                                                      let a1 ← (pure (Value.long 1))
                                                      Clj.intAdd a0 a1)
                                                    Clj.vectorNthV r a0)
                                                  let a2 ← (do
                                                    let r ← (pure sym)
                                                    pure (Clj.symbolField r "name"))
                                                  Compiler_analyze_3 call [a0, a1, a2])
                                                do
                                                  let mut lb_7215 := (← (do
                                                    let r ← (pure lbs)
                                                    let a0 ← (do
                                                      let a0 ← (pure i_7214)
                                                      let a1 ← (pure (Value.long 2))
                                                      Clj.intDiv a0 a1)
                                                    Clj.vectorNthV r a0))
                                                  do
                                                    do
                                                      let v ← (pure init)
                                                      lb_7215 := (← (Clj.jset lb_7215 "init" v))
                                                    do
                                                      let bi ← (do
                                                        let a0 ← (pure lb_7215)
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
                                                            i_7214 := (← (Clj.intAdd i_7214 v))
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
            let condv7373 ← (do
              let x ← (do
                let x ← (do
                  let a0 ← (pure form)
                  Clj.secondV a0)
                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                pure (Value.bool b))
              let b ← Clj.asBool x
              pure (Value.bool (!b)))
            let condb7374 ← Clj.asBool condv7373
            if condb7374 then
              Clj.externalV "Java throw at line None"
            else
              do
                let bindings ← (do
                  let a0 ← (pure form)
                  Clj.secondV a0)
                do
                  let condv7371 ← (do
                    let a0 ← (do
                      let a0 ← (do
                        let r ← (pure bindings)
                        Clj.javaCountV r)
                      let a1 ← (pure (Value.long 2))
                      Clj.intRem a0 a1)
                    let a1 ← (pure (Value.long 0))
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let condb7372 ← Clj.asBool condv7371
                  if condb7372 then
                    Clj.externalV "Java throw at line None"
                  else
                    do
                      let body ← (do
                        let a0 ← (do
                          let a0 ← (pure form)
                          Clj.nextV a0)
                        Clj.nextV a0)
                      do
                        let condv7369 ← ((do
                          let andx7228 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7229 ← Clj.asBool andx7228
                          if andp7229 then
                            pure (Value.bool true)
                          else
                            (do
                              let andy7230 ← ((do
                          let andx7224 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EXPRESSION"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7225 ← Clj.asBool andx7224
                          if andp7225 then
                            (do
                              let andy7226 ← (pure isLoop)
                              let andq7227 ← Clj.asBool andy7226
                              pure (Value.bool andq7227))
                          else pure (Value.bool false)))
                              let andq7231 ← Clj.asBool andy7230
                              pure (Value.bool andq7231))))
                        let condb7370 ← Clj.asBool condv7369
                        if condb7370 then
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
                                          let condv7232 ← (do
                                            let a0 ← (pure i)
                                            let a1 ← (do
                                              let a0 ← (do
                                                let r ← (pure bindings)
                                                Clj.javaCountV r)
                                              let a1 ← (pure (Value.long 2))
                                              Clj.intDiv a0 a1)
                                            Clj.lt a0 a1)
                                          let condb7233 ← Clj.asBool condv7232
                                          if condb7233 then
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
                                            let condv7367 ← (pure (Value.bool true))
                                            let condb7368 ← Clj.asBool condv7367
                                            if !done2 && condb7368 then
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
                                                            let condv7297 ← (pure isLoop)
                                                            let condb7298 ← Clj.asBool condv7297
                                                            if condb7298 then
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
                                                                let mut bindingInits_7299 := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut loopLocals_7300 := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut i_7301 := (← (pure (Value.long 0)))
                                                                    do
                                                                      let mut done4 := false
                                                                      while !done4 do
                                                                        do
                                                                          let condv7335 ← (do
                                                                            let a0 ← (pure i_7301)
                                                                            let a1 ← (do
                                                                              let r ← (pure bindings)
                                                                              Clj.javaCountV r)
                                                                            Clj.lt a0 a1)
                                                                          let condb7336 ← Clj.asBool condv7335
                                                                          if condb7336 then
                                                                            do
                                                                              let condv7333 ← (do
                                                                                let x ← (do
                                                                                  let x ← (do
                                                                                    let r ← (pure bindings)
                                                                                    let a0 ← (pure i_7301)
                                                                                    Clj.vectorNthV r a0)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                                  pure (Value.bool b))
                                                                                let b ← Clj.asBool x
                                                                                pure (Value.bool (!b)))
                                                                              let condb7334 ← Clj.asBool condv7333
                                                                              if condb7334 then
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                              else
                                                                                do
                                                                                  let sym ← (do
                                                                                    let r ← (pure bindings)
                                                                                    let a0 ← (pure i_7301)
                                                                                    Clj.vectorNthV r a0)
                                                                                  do
                                                                                    let condv7331 ← (do
                                                                                      let a0 ← (do
                                                                                        let r ← (pure sym)
                                                                                        pure (Clj.symbolField r "ns"))
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb7332 ← Clj.asBool condv7331
                                                                                    if condb7332 then
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                                    else
                                                                                      do
                                                                                        let condv7329 ← (do
                                                                                          let r ← (pure sym)
                                                                                          let a0 ← (pure (Value.sym "&"))
                                                                                          Clj.equivV r a0)
                                                                                        let condb7330 ← Clj.asBool condv7329
                                                                                        if condb7330 then
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                        else
                                                                                          do
                                                                                            let mut init_7302 := (← (do
                                                                                              let a0 ← (pure (Value.kw "EXPRESSION"))
                                                                                              let a1 ← (do
                                                                                                let r ← (pure bindings)
                                                                                                let a0 ← (do
                                                                                                  let a0 ← (pure i_7301)
                                                                                                  let a1 ← (pure (Value.long 1))
                                                                                                  Clj.intAdd a0 a1)
                                                                                                Clj.vectorNthV r a0)
                                                                                              let a2 ← (do
                                                                                                let r ← (pure sym)
                                                                                                pure (Clj.symbolField r "name"))
                                                                                              Compiler_analyze_3 call [a0, a1, a2]))
                                                                                            do
                                                                                              let condv7309 ← (pure isLoop)
                                                                                              let condb7310 ← Clj.asBool condv7309
                                                                                              if condb7310 then
                                                                                                do
                                                                                                  let condv7315 ← ((do
                                                                                                    let andx7311 ← (do
                                                                                                    let a0 ← (pure recurMismatches)
                                                                                                    let a1 ← (pure Value.nil)
                                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                                    let andp7312 ← Clj.asBool andx7311
                                                                                                    if andp7312 then
                                                                                                      (do
                                                                                                        let andy7313 ← (do
                                                                                                    let a0 ← (do
                                                                                                      let r ← (pure recurMismatches)
                                                                                                      let a0 ← (do
                                                                                                        let a0 ← (pure i_7301)
                                                                                                        let a1 ← (pure (Value.long 2))
                                                                                                        Clj.intDiv a0 a1)
                                                                                                      Clj.vectorNthV r a0)
                                                                                                    pure (Value.bool (Clj.truthy a0)))
                                                                                                        let andq7314 ← Clj.asBool andy7313
                                                                                                        pure (Value.bool andq7314))
                                                                                                    else pure (Value.bool false)))
                                                                                                  let condb7316 ← Clj.asBool condv7315
                                                                                                  if condb7316 then
                                                                                                    do
                                                                                                      init_7302 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                      do
                                                                                                        let condv7317 ← (do
                                                                                                          let a0 ← (do
                                                                                                            let r ← (Clj.externalV "unmodeled static field: clojure.lang.RT/WARN_ON_REFLECTION")
                                                                                                            pure Value.nil)
                                                                                                          pure (Value.bool (Clj.truthy a0)))
                                                                                                        let condb7318 ← Clj.asBool condv7317
                                                                                                        if condb7318 then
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
                                                                                                      let condv7319 ← (do
                                                                                                        let a0 ← (pure Value.nil)
                                                                                                        let a1 ← (pure (Value.str "int"))
                                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                      let condb7320 ← Clj.asBool condv7319
                                                                                                      if condb7320 then
                                                                                                        do
                                                                                                          init_7302 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                          pure ()
                                                                                                      else
                                                                                                        do
                                                                                                          let condv7321 ← (do
                                                                                                            let a0 ← (pure Value.nil)
                                                                                                            let a1 ← (pure (Value.str "float"))
                                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                          let condb7322 ← Clj.asBool condv7321
                                                                                                          if condb7322 then
                                                                                                            do
                                                                                                              init_7302 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                              pure ()
                                                                                                          else
                                                                                                            pure ()
                                                                                                          pure ()
                                                                                                      pure ()
                                                                                                  pure ()
                                                                                              else
                                                                                                pure ()
                                                                                              do
                                                                                                let condv7325 ← (pure isLoop)
                                                                                                let condb7326 ← Clj.asBool condv7325
                                                                                                if condb7326 then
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
                                                                                                    let a2 ← (pure init_7302)
                                                                                                    let a3 ← (pure (Value.bool false))
                                                                                                    Clj.ARun.registerLocalV a0 a1 a2 a3)
                                                                                                  do
                                                                                                    let bi ← (do
                                                                                                      let a0 ← (pure lb)
                                                                                                      let a1 ← (pure init_7302)
                                                                                                      BindingInit_new call [a0, a1])
                                                                                                    do
                                                                                                      bindingInits_7299 := (← (do
                                                                                                        let r ← (pure bindingInits_7299)
                                                                                                        let a0 ← (pure bi)
                                                                                                        Clj.conjV r a0))
                                                                                                      do
                                                                                                        let condv7327 ← (pure isLoop)
                                                                                                        let condb7328 ← Clj.asBool condv7327
                                                                                                        if condb7328 then
                                                                                                          do
                                                                                                            loopLocals_7300 := (← (do
                                                                                                              let r ← (pure loopLocals_7300)
                                                                                                              let a0 ← (pure lb)
                                                                                                              Clj.conjV r a0))
                                                                                                            pure ()
                                                                                                        else
                                                                                                          pure ()
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (pure (Value.long 2))
                                                                                                            i_7301 := (← (Clj.intAdd i_7301 v))
                                                                                                          pure ()
                                                                          else
                                                                            done4 := true
                                                                    do
                                                                      let condv7351 ← (pure isLoop)
                                                                      let condb7352 ← Clj.asBool condv7351
                                                                      if condb7352 then
                                                                        do
                                                                          let _ ← (do
                                                                            let a0 ← (pure loopLocals_7300)
                                                                            pure Value.nil)
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let mut bodyExpr_7353 := Value.nil
                                                                        do
                                                                          let mut moreMismatches_7354 := (← (pure (Value.bool false)))
                                                                          do
                                                                            let condv7359 ← (pure isLoop)
                                                                            let condb7360 ← Clj.asBool condv7359
                                                                            if condb7360 then
                                                                              do
                                                                                let methodReturnContext ← ((do
                                                                                  let condx7361 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (pure (Value.kw "RETURN"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let condp7362 ← Clj.asBool condx7361
                                                                                  if condp7362 then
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
                                                                              bodyExpr_7353 := (← (do
                                                                                let r ← (do
                                                                                  BodyExprParser_new call [])
                                                                                let a0 ← ((do
                                                                                  let condx7363 ← (pure isLoop)
                                                                                  let condp7364 ← Clj.asBool condx7363
                                                                                  if condp7364 then
                                                                                    pure (Value.kw "RETURN")
                                                                                  else
                                                                                    pure context))
                                                                                let a1 ← (pure body)
                                                                                call r "parse" [a0, a1]))
                                                                              do
                                                                                let condv7365 ← (do
                                                                                  let x ← (pure moreMismatches_7354)
                                                                                  let b ← Clj.asBool x
                                                                                  pure (Value.bool (!b)))
                                                                                let condb7366 ← Clj.asBool condv7365
                                                                                if condb7366 then
                                                                                  do
                                                                                    result2 := (← (do
                                                                                      let a0 ← (pure bindingInits_7299)
                                                                                      let a1 ← (pure bodyExpr_7353)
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
                let condv7391 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "bindingInits")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb7392 ← Clj.asBool condv7391
                if condb7392 then
                  do
                    let bi ← (do
                      let r ← (Clj.jfield this "bindingInits")
                      let a0 ← (pure i)
                      Clj.vectorNthV r a0)
                    do
                      let primc ← (pure Value.nil)
                      do
                        let condv7375 ← (do
                          let a0 ← (pure primc)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb7376 ← Clj.asBool condv7375
                        if condb7376 then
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
                                  let t := Clj.valueString r
                                  pure (if t == "java.lang.Object" then Value.str "ASTORE" else Value.str "ISTORE"))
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
                              let condv7383 ← (do
                                let x ← (pure (Value.bool false))
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb7384 ← Clj.asBool condv7383
                              if condb7384 then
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
                                let condv7389 ← ((do
                                  let andx7385 ← (do
                                  let x ← (do
                                    let o ← (do
                                      let o ← (pure bi)
                                      Clj.jfield o "binding")
                                    Clj.jfield o "used")
                                  let b ← Clj.asBool x
                                  pure (Value.bool (!b)))
                                  let andp7386 ← Clj.asBool andx7385
                                  if andp7386 then
                                    (do
                                      let andy7387 ← (do
                                  let o ← (do
                                    let o ← (pure bi)
                                    Clj.jfield o "binding")
                                  Clj.jfield o "canBeCleared")
                                      let andq7388 ← Clj.asBool andy7387
                                      pure (Value.bool andq7388))
                                  else pure (Value.bool false)))
                                let condb7390 ← Clj.asBool condv7389
                                if condb7390 then
                                  do
                                    let _ ← (do
                                      Clj.ARun.asmInvoke "pop" [])
                                    pure ()
                                else
                                  do
                                    let _ ← (do
                                      let a0 ← (do
                                        let r ← (pure (Value.str "java.lang.Object"))
                                        let t := Clj.valueString r
                                        pure (if t == "java.lang.Object" then Value.str "ASTORE" else Value.str "ISTORE"))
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
              let condv7401 ← (Clj.jfield this "isLoop")
              let condb7402 ← Clj.asBool condv7401
              if condb7402 then
                do
                  let _ ← (do
                    let a0 ← (do
                      let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/LOOP_LABEL")
                      let a1 ← (pure loopLabel)
                      pure (Value.mapv [(a0, a1)]))
                    Clj.ARun.pushBindingsV a0)
                  do
                    let condv7403 ← (pure emitUnboxed)
                    let condb7404 ← Clj.asBool condv7403
                    if condb7404 then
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
                  let condv7405 ← (pure emitUnboxed)
                  let condb7406 ← Clj.asBool condv7405
                  if condb7406 then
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
                  let mut bis_7407 := (← (do
                    let r ← (Clj.jfield this "bindingInits")
                    Clj.seqV r))
                  do
                    let mut done3 := false
                    while !done3 do
                      do
                        let condv7415 ← (do
                          let a0 ← (pure bis_7407)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb7416 ← Clj.asBool condv7415
                        if condb7416 then
                          do
                            let bi ← (do
                              let r ← (pure bis_7407)
                              Clj.firstV r)
                            do
                              let mut lname_7408 := (← (do
                                let o ← (do
                                  let o ← (pure bi)
                                  Clj.jfield o "binding")
                                Clj.jfield o "name"))
                              do
                                let condv7411 ← (do
                                  let r ← (pure lname_7408)
                                  let a0 ← (pure (Value.str "__auto__"))
                                  let s := Clj.valueString r
                                  let t := Clj.valueString a0
                                  pure (Value.bool (s.endsWith t)))
                                let condb7412 ← Clj.asBool condv7411
                                if condb7412 then
                                  do
                                    do
                                      let v ← (pure (Value.long 0))
                                      lname_7408 := (← (Clj.strConcat lname_7408 v))
                                    pure ()
                                else
                                  pure ()
                                do
                                  let primc ← (pure Value.nil)
                                  do
                                    let condv7413 ← (do
                                      let a0 ← (pure primc)
                                      let a1 ← (pure Value.nil)
                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                    let condb7414 ← Clj.asBool condv7413
                                    if condb7414 then
                                      do
                                        let _ ← (do
                                          let a0 ← (pure lname_7408)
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
                                          let a0 ← (pure lname_7408)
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
                                      bis_7407 := (← (do
                                        let r ← (pure bis_7407)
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
        let condv7461 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "clojure.lang.LazySeq"
          pure (Value.bool b))
        let condb7462 ← Clj.asBool condv7461
        if condb7462 then
          do
            let mform ← (pure form)
            do
              form := (← (do
                let a0 ← (pure form)
                Clj.seqV a0))
              do
                let condv7463 ← (do
                  let a0 ← (pure form)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb7464 ← Clj.asBool condv7463
                if condb7464 then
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
          let condv7504 ← (do
            let a0 ← (pure form)
            let a1 ← (pure Value.nil)
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb7505 ← Clj.asBool condv7504
          if condb7505 then
            pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
          else
            do
              let condv7506 ← (do
                let a0 ← (pure form)
                let a1 ← (pure (Value.bool true))
                pure (Value.bool (Clj.identicalV a0 a1)))
              let condb7507 ← Clj.asBool condv7506
              if condb7507 then
                pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
              else
                do
                  let condv7508 ← (do
                    let a0 ← (pure form)
                    let a1 ← (pure (Value.bool false))
                    pure (Value.bool (Clj.identicalV a0 a1)))
                  let condb7509 ← Clj.asBool condv7508
                  if condb7509 then
                    pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                  else
                    do
                      let fclass ← (do
                        let r ← (pure form)
                        pure (Clj.classOfV r))
                      do
                        let condv7465 ← (do
                          let a0 ← (pure fclass)
                          let a1 ← (pure (Value.str "clojure.lang.Symbol"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let condb7466 ← Clj.asBool condv7465
                        if condb7466 then
                          do
                            let a0 ← (pure form)
                            Compiler_analyzeSymbol call [a0]
                        else
                          do
                            let condv7467 ← (do
                              let a0 ← (pure fclass)
                              let a1 ← (pure (Value.str "clojure.lang.Keyword"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let condb7468 ← Clj.asBool condv7467
                            if condb7468 then
                              do
                                let a0 ← (pure form)
                                KeywordExpr_new call [a0]
                            else
                              do
                                let condv7469 ← (do
                                  let x ← (pure form)
                                  let b ← Clj.isInstance x "java.lang.Number"
                                  pure (Value.bool b))
                                let condb7470 ← Clj.asBool condv7469
                                if condb7470 then
                                  do
                                    let a0 ← (pure form)
                                    NumberExpr_parse call [a0]
                                else
                                  do
                                    let condv7471 ← (do
                                      let a0 ← (pure fclass)
                                      let a1 ← (pure (Value.str "java.lang.String"))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                    let condb7472 ← Clj.asBool condv7471
                                    if condb7472 then
                                      do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          pure r)
                                        StringExpr_new call [a0]
                                    else
                                      do
                                        let condv7485 ← ((do
                                          let andx7481 ← ((do
                                          let andx7477 ← ((do
                                          let andx7473 ← (do
                                          let x ← (pure form)
                                          let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                          pure (Value.bool b))
                                          let andp7474 ← Clj.asBool andx7473
                                          if andp7474 then
                                            (do
                                              let andy7475 ← (do
                                          let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IRecord"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                              let andq7476 ← Clj.asBool andy7475
                                              pure (Value.bool andq7476))
                                          else pure (Value.bool false)))
                                          let andp7478 ← Clj.asBool andx7477
                                          if andp7478 then
                                            (do
                                              let andy7479 ← (do
                                          let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IType"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                              let andq7480 ← Clj.asBool andy7479
                                              pure (Value.bool andq7480))
                                          else pure (Value.bool false)))
                                          let andp7482 ← Clj.asBool andx7481
                                          if andp7482 then
                                            (do
                                              let andy7483 ← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.javaCountV r)
                                          let a1 ← (pure (Value.long 0))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq7484 ← Clj.asBool andy7483
                                              pure (Value.bool andq7484))
                                          else pure (Value.bool false)))
                                        let condb7486 ← Clj.asBool condv7485
                                        if condb7486 then
                                          do
                                            let mut ret_7487 := (← (do
                                              let a0 ← (pure form)
                                              EmptyExpr_new call [a0]))
                                            do
                                              let condv7488 ← (do
                                                let a0 ← (pure Value.nil)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb7489 ← Clj.asBool condv7488
                                              if condb7489 then
                                                do
                                                  ret_7487 := (← (do
                                                    let a0 ← (pure ret_7487)
                                                    let a1 ← (do
                                                      let a0 ← ((do
                                                        let condx7490 ← (do
                                                        let a0 ← (pure context)
                                                        let a1 ← (pure (Value.kw "EVAL"))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condp7491 ← Clj.asBool condx7490
                                                        if condp7491 then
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
                                              pure ret_7487
                                        else
                                          do
                                            let condv7492 ← (do
                                              let x ← (pure form)
                                              let b ← Clj.isInstance x "clojure.lang.ISeq"
                                              pure (Value.bool b))
                                            let condb7493 ← Clj.asBool condv7492
                                            if condb7493 then
                                              do
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                let a2 ← (pure name)
                                                Compiler_analyzeSeq call [a0, a1, a2]
                                            else
                                              do
                                                let condv7494 ← (do
                                                  let x ← (pure form)
                                                  let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                  pure (Value.bool b))
                                                let condb7495 ← Clj.asBool condv7494
                                                if condb7495 then
                                                  do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure form)
                                                    VectorExpr_parse call [a0, a1]
                                                else
                                                  do
                                                    let condv7496 ← (do
                                                      let x ← (pure form)
                                                      let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                      pure (Value.bool b))
                                                    let condb7497 ← Clj.asBool condv7496
                                                    if condb7497 then
                                                      do
                                                        let a0 ← (pure form)
                                                        ConstantExpr_new call [a0]
                                                    else
                                                      do
                                                        let condv7498 ← (do
                                                          let x ← (pure form)
                                                          let b ← Clj.isInstance x "clojure.lang.IType"
                                                          pure (Value.bool b))
                                                        let condb7499 ← Clj.asBool condv7498
                                                        if condb7499 then
                                                          do
                                                            let a0 ← (pure form)
                                                            ConstantExpr_new call [a0]
                                                        else
                                                          do
                                                            let condv7500 ← (do
                                                              let x ← (pure form)
                                                              let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                                                              pure (Value.bool b))
                                                            let condb7501 ← Clj.asBool condv7500
                                                            if condb7501 then
                                                              do
                                                                let a0 ← (pure context)
                                                                let a1 ← (pure form)
                                                                MapExpr_parse call [a0, a1]
                                                            else
                                                              do
                                                                let condv7502 ← (do
                                                                  let x ← (pure form)
                                                                  let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                                                                  pure (Value.bool b))
                                                                let condb7503 ← Clj.asBool condv7502
                                                                if condb7503 then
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
            let condv7546 ← ((do
              let andx7510 ← (do
              let a0 ← (pure Value.nil)
              let a1 ← (pure Value.nil)
              pure (Value.bool ((!Clj.identicalV a0 a1))))
              let andp7511 ← Clj.asBool andx7510
              if andp7511 then
                (do
                  let andy7512 ← (do
              let r ← (pure Value.nil)
              let a0 ← (pure (Value.kw "line"))
              Clj.containsV r a0)
                  let andq7513 ← Clj.asBool andy7512
                  pure (Value.bool andq7513))
              else pure (Value.bool false)))
            let condb7547 ← Clj.asBool condv7546
            if condb7547 then
              do
                line := (← (do
                  let r ← (pure Value.nil)
                  let a0 ← (pure (Value.kw "line"))
                  call r "valAt" [a0]))
                pure ()
            else
              pure ()
            do
              let condv7566 ← ((do
                let andx7548 ← (do
                let a0 ← (pure Value.nil)
                let a1 ← (pure Value.nil)
                pure (Value.bool ((!Clj.identicalV a0 a1))))
                let andp7549 ← Clj.asBool andx7548
                if andp7549 then
                  (do
                    let andy7550 ← (do
                let r ← (pure Value.nil)
                let a0 ← (pure (Value.kw "column"))
                Clj.containsV r a0)
                    let andq7551 ← Clj.asBool andy7550
                    pure (Value.bool andq7551))
                else pure (Value.bool false)))
              let condb7567 ← Clj.asBool condv7566
              if condb7567 then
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
                  let mut op_7568 := (← (pure Value.nil))
                  do
                    let me ← (do
                      let a0 ← (pure form)
                      Compiler_macroexpand1 call [a0])
                    do
                      let condv7580 ← (do
                        let a0 ← (pure me)
                        let a1 ← (pure form)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7581 ← Clj.asBool condv7580
                      if condb7581 then
                        do
                          let a0 ← (pure context)
                          let a1 ← (pure me)
                          let a2 ← (pure name)
                          Compiler_analyze_3 call [a0, a1, a2]
                      else
                        do
                          op_7568 := (← (do
                            let a0 ← (pure form)
                            Clj.firstV a0))
                          do
                            let condv7578 ← (do
                              let a0 ← (pure op_7568)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let condb7579 ← Clj.asBool condv7578
                            if condb7579 then
                              Clj.externalV "Java throw at line None"
                            else
                              do
                                let inline ← (pure Value.nil)
                                do
                                  let condv7574 ← (do
                                    let a0 ← (pure inline)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb7575 ← Clj.asBool condv7574
                                  if condb7575 then
                                    do
                                      let iform ← (do
                                        let r ← (pure inline)
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.nextV a0)
                                        Clj.xInvokeAnalyzed r a0)
                                      do
                                        let condv7576 ← (do
                                          let a0 ← (pure iform)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb7577 ← Clj.asBool condv7576
                                        if condb7577 then
                                          do
                                            let a0 ← (pure context)
                                            let a1 ← (do
                                              let a0 ← (pure form)
                                              let a1 ← (pure iform)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag")
                                            Compiler_analyze_2 call [a0, a1]
                                        else
                                          do
                                            let mut p_7569 := Value.nil
                                            do
                                              let condv7570 ← (do
                                                let r ← (pure op_7568)
                                                let a0 ← (pure (Value.sym "fn*"))
                                                Clj.equivV r a0)
                                              let condb7571 ← Clj.asBool condv7570
                                              if condb7571 then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure form)
                                                  let a2 ← (pure name)
                                                  FnExpr_parse call [a0, a1, a2]
                                              else
                                                do
                                                  p_7569 := (← (do
                                                    let a0 ← (pure op_7568)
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
                                                  let condv7572 ← (do
                                                    let a0 ← (pure p_7569)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb7573 ← Clj.asBool condv7572
                                                  if condb7573 then
                                                    do
                                                      let r ← (pure p_7569)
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
                                      let mut p_7569 := Value.nil
                                      do
                                        let condv7570 ← (do
                                          let r ← (pure op_7568)
                                          let a0 ← (pure (Value.sym "fn*"))
                                          Clj.equivV r a0)
                                        let condb7571 ← Clj.asBool condv7570
                                        if condb7571 then
                                          do
                                            let a0 ← (pure context)
                                            let a1 ← (pure form)
                                            let a2 ← (pure name)
                                            FnExpr_parse call [a0, a1, a2]
                                        else
                                          do
                                            p_7569 := (← (do
                                              let a0 ← (pure op_7568)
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
                                            let condv7572 ← (do
                                              let a0 ← (pure p_7569)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb7573 ← Clj.asBool condv7572
                                            if condb7573 then
                                              do
                                                let r ← (pure p_7569)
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
        let condv7582 ← (do
          let a0 ← (do
            let r ← (pure sym)
            pure (Clj.symbolField r "ns"))
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
        let condb7583 ← Clj.asBool condv7582
        if condb7583 then
          do
            let ns ← (do
              let a0 ← (pure n)
              let a1 ← (pure sym)
              Clj.externalV "unmodeled static: clojure.lang.Compiler/namespaceFor")
            do
              let condv7596 ← (do
                let a0 ← (pure ns)
                let a1 ← (pure Value.nil)
                pure (Value.bool (Clj.identicalV a0 a1)))
              let condb7597 ← Clj.asBool condv7596
              if condb7597 then
                do
                  let ac ← (do
                    let a0 ← (pure sym)
                    Clj.externalV "unmodeled static: clojure.lang.Compiler.HostExpr/maybeArrayClass")
                  do
                    let condv7598 ← (do
                      let a0 ← (pure ac)
                      let a1 ← (pure Value.nil)
                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let condb7599 ← Clj.asBool condv7598
                    if condb7599 then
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
                    let condv7584 ← (do
                      let a0 ← (pure v)
                      let a1 ← (pure Value.nil)
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb7585 ← Clj.asBool condv7584
                    if condb7585 then
                      Clj.externalV "Java throw at line None"
                    else
                      do
                        let condv7594 ← ((do
                          let andx7590 ← ((do
                          let andx7586 ← (do
                          let a0 ← (do
                            let o ← (pure v)
                            Clj.jfield o "ns")
                          let a1 ← (Clj.ARun.getCurrentNS)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let andp7587 ← Clj.asBool andx7586
                          if andp7587 then
                            (do
                              let andy7588 ← (do
                          let x ← (do
                            let r ← (pure v)
                            let p ← Clj.jfield r "isPublic"
                            pure (match p with | .bool b => Value.bool b | _ => Value.bool true))
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                              let andq7589 ← Clj.asBool andy7588
                              pure (Value.bool andq7589))
                          else pure (Value.bool false)))
                          let andp7591 ← Clj.asBool andx7590
                          if andp7591 then
                            (do
                              let andy7592 ← (do
                          let x ← (pure allowPrivate)
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                              let andq7593 ← Clj.asBool andy7592
                              pure (Value.bool andq7593))
                          else pure (Value.bool false)))
                        let condb7595 ← Clj.asBool condv7594
                        if condb7595 then
                          Clj.externalV "Java throw at line None"
                        else
                          pure v
        else
          do
            let condv7604 ← ((do
              let andx7600 ← (do
              let a0 ← (do
                let r ← (do
                  let r ← (pure sym)
                  pure (Clj.symbolField r "name"))
                let a0 ← (pure (Value.long 46))
                let i ← Clj.asLong a0
                pure (Value.long (Clj.stringIndexOfChar (Clj.valueString r) i)))
              let a1 ← (pure (Value.long 0))
              Clj.gt a0 a1)
              let andp7601 ← Clj.asBool andx7600
              if andp7601 then
                pure (Value.bool true)
              else
                (do
                  let andy7602 ← (do
              let a0 ← (do
                let r ← (do
                  let r ← (pure sym)
                  pure (Clj.symbolField r "name"))
                let a0 ← (pure (Value.long 0))
                let i ← Clj.asLong a0
                pure (Value.long (Clj.stringCharAt (Clj.valueString r) i)))
              let a1 ← (pure (Value.long 91))
              pure (Value.bool (Clj.identicalV a0 a1)))
                  let andq7603 ← Clj.asBool andy7602
                  pure (Value.bool andq7603))))
            let condb7605 ← Clj.asBool condv7604
            if condb7605 then
              do
                let a0 ← (do
                  let r ← (pure sym)
                  pure (Clj.symbolField r "name"))
                Clj.externalV "unmodeled static: clojure.lang.RT/classForName"
            else
              do
                let condv7606 ← (do
                  let r ← (pure sym)
                  let a0 ← (pure (Value.sym "ns"))
                  Clj.equivV r a0)
                let condb7607 ← Clj.asBool condv7606
                if condb7607 then
                  Clj.externalV "unmodeled static field: clojure.lang.RT/NS_VAR"
                else
                  do
                    let condv7608 ← (do
                      let r ← (pure sym)
                      let a0 ← (pure (Value.sym "in-ns"))
                      Clj.equivV r a0)
                    let condb7609 ← Clj.asBool condv7608
                    if condb7609 then
                      Clj.externalV "unmodeled static field: clojure.lang.RT/IN_NS_VAR"
                    else
                      do
                        let condv7614 ← (do
                          let a0 ← (pure sym)
                          let a1 ← (do
                            let r ← (pure (Value.jobj "clojure.lang.Var" []))
                            Clj.jfield r "root")
                          Clj.equivV a0 a1)
                        let condb7615 ← Clj.asBool condv7614
                        if condb7615 then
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
                              let condv7610 ← (do
                                let a0 ← (pure o)
                                let a1 ← (pure Value.nil)
                                pure (Value.bool (Clj.identicalV a0 a1)))
                              let condb7611 ← Clj.asBool condv7610
                              if condb7611 then
                                do
                                  let condv7612 ← (do
                                    let a0 ← (do
                                      let r ← (Clj.externalV "unmodeled static field: clojure.lang.RT/ALLOW_UNRESOLVED_VARS")
                                      pure Value.nil)
                                    pure (Value.bool (Clj.truthy a0)))
                                  let condb7613 ← Clj.asBool condv7612
                                  if condb7613 then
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
        let condv7640 ← ((do
          let andx7616 ← (do
          let x ← (pure op)
          let b ← Clj.isInstance x "clojure.lang.Symbol"
          pure (Value.bool b))
          let andp7617 ← Clj.asBool andx7616
          if andp7617 then
            (do
              let andy7618 ← (do
          let a0 ← (do
            let a0 ← (pure op)
            Clj.ARun.referenceLocalV a0)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
              let andq7619 ← Clj.asBool andy7618
              pure (Value.bool andq7619))
          else pure (Value.bool false)))
        let condb7641 ← Clj.asBool condv7640
        if condb7641 then
          pure Value.nil
        else
          do
            let condv7624 ← ((do
              let andx7620 ← (do
              let x ← (pure op)
              let b ← Clj.isInstance x "clojure.lang.Symbol"
              pure (Value.bool b))
              let andp7621 ← Clj.asBool andx7620
              if andp7621 then
                pure (Value.bool true)
              else
                (do
                  let andy7622 ← (do
              let x ← (pure op)
              let b ← Clj.isInstance x "clojure.lang.Var"
              pure (Value.bool b))
                  let andq7623 ← Clj.asBool andy7622
                  pure (Value.bool andq7623))))
            let condb7625 ← Clj.asBool condv7624
            if condb7625 then
              do
                let v ← ((do
                  let condx7626 ← (do
                  let x ← (pure op)
                  let b ← Clj.isInstance x "clojure.lang.Var"
                  pure (Value.bool b))
                  let condp7627 ← Clj.asBool condx7626
                  if condp7627 then
                    pure op
                  else
                    do
                      let a0 ← (pure op)
                      let a1 ← (pure (Value.bool false))
                      let a2 ← (pure (Value.bool false))
                      Clj.ARun.lookupVarV a0))
                do
                  let condv7632 ← ((do
                    let andx7628 ← (do
                    let a0 ← (pure v)
                    let a1 ← (pure Value.nil)
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let andp7629 ← Clj.asBool andx7628
                    if andp7629 then
                      (do
                        let andy7630 ← (do
                    let r ← (pure v)
                    Clj.jfield r "macro")
                        let andq7631 ← Clj.asBool andy7630
                        pure (Value.bool andq7631))
                    else pure (Value.bool false)))
                  let condb7633 ← Clj.asBool condv7632
                  if condb7633 then
                    do
                      let condv7638 ← ((do
                        let andx7634 ← (do
                        let a0 ← (do
                          let o ← (pure v)
                          Clj.jfield o "ns")
                        let a1 ← (Clj.ARun.getCurrentNS)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let andp7635 ← Clj.asBool andx7634
                        if andp7635 then
                          (do
                            let andy7636 ← (do
                        let x ← (do
                          let r ← (pure v)
                          let p ← Clj.jfield r "isPublic"
                          pure (match p with | .bool b => Value.bool b | _ => Value.bool true))
                        let b ← Clj.asBool x
                        pure (Value.bool (!b)))
                            let andq7637 ← Clj.asBool andy7636
                            pure (Value.bool andq7637))
                        else pure (Value.bool false)))
                      let condb7639 ← Clj.asBool condv7638
                      if condb7639 then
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
        let condv7642 ← (do
          let x ← (pure x)
          let b ← Clj.isInstance x "clojure.lang.ISeq"
          pure (Value.bool b))
        let condb7643 ← Clj.asBool condv7642
        if condb7643 then
          do
            let form ← (pure x)
            do
              let op ← (do
                let a0 ← (pure form)
                Clj.firstV a0)
              do
                let condv7666 ← (do
                  let a0 ← (pure op)
                  Compiler_isSpecial call [a0])
                let condb7667 ← Clj.asBool condv7666
                if condb7667 then
                  pure x
                else
                  do
                    let v ← (do
                      let a0 ← (pure op)
                      Compiler_isMacro call [a0])
                    do
                      let condv7644 ← (do
                        let a0 ← (pure v)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7645 ← Clj.asBool condv7644
                      if condb7645 then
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
                                  let condv7650 ← ((do
                                    let andx7646 ← (do
                                    let a0 ← (pure tag)
                                    pure (Value.bool (Clj.truthy a0)))
                                    let andp7647 ← Clj.asBool andx7646
                                    if andp7647 then
                                      (do
                                        let andy7648 ← (do
                                    let x ← (do
                                      let r ← (pure tag)
                                      let a0 ← (pure Value.nil)
                                      Clj.equivV r a0)
                                    let b ← Clj.asBool x
                                    pure (Value.bool (!b)))
                                        let andq7649 ← Clj.asBool andy7648
                                        pure (Value.bool andq7649))
                                    else pure (Value.bool false)))
                                  let condb7651 ← Clj.asBool condv7650
                                  if condb7651 then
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
                          let condv7652 ← (do
                            let x ← (pure op)
                            let b ← Clj.isInstance x "clojure.lang.Symbol"
                            pure (Value.bool b))
                          let condb7653 ← Clj.asBool condv7652
                          if condb7653 then
                            do
                              let sym ← (pure op)
                              do
                                let sname ← (do
                                  let r ← (pure sym)
                                  pure (Clj.symbolField r "name"))
                                do
                                  let condv7658 ← ((do
                                    let andx7654 ← (do
                                    let a0 ← (do
                                      let r ← (do
                                        let r ← (pure sym)
                                        pure (Clj.symbolField r "name"))
                                      let a0 ← (pure (Value.long 0))
                                      let i ← Clj.asLong a0
                                      pure (Value.long (Clj.stringCharAt (Clj.valueString r) i)))
                                    let a1 ← (pure (Value.long 46))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let andp7655 ← Clj.asBool andx7654
                                    if andp7655 then
                                      (do
                                        let andy7656 ← (do
                                    let a0 ← (do
                                      let r ← (pure sym)
                                      pure (Clj.symbolField r "ns"))
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let andq7657 ← Clj.asBool andy7656
                                        pure (Value.bool andq7657))
                                    else pure (Value.bool false)))
                                  let condb7659 ← Clj.asBool condv7658
                                  if condb7659 then
                                    do
                                      let condv7662 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.externalV "unmodeled static: clojure.lang.RT/length")
                                        let a1 ← (pure (Value.long 2))
                                        Clj.lt a0 a1)
                                      let condb7663 ← Clj.asBool condv7662
                                      if condb7663 then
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
                                              let condv7660 ← (do
                                                let a0 ← (pure Value.nil)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb7661 ← Clj.asBool condv7660
                                              if condb7661 then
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
                                        let condv7664 ← (do
                                          let a0 ← (pure idx)
                                          let a1 ← (do
                                            let a0 ← (do
                                              let r ← (pure sname)
                                              Clj.javaCountV r)
                                            let a1 ← (pure (Value.long 1))
                                            Clj.intSub a0 a1)
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                        let condb7665 ← Clj.asBool condv7664
                                        if condb7665 then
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
          let condv7668 ← (do
            let a0 ← (pure exf)
            let a1 ← (pure form)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb7669 ← Clj.asBool condv7668
          if condb7669 then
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
          let condv7680 ← (do
            let a0 ← (do
              let r ← (pure sym)
              pure (Clj.symbolField r "ns"))
            let a1 ← (pure Value.nil)
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb7681 ← Clj.asBool condv7680
          if condb7681 then
            do
              let b ← (do
                let a0 ← (pure sym)
                Clj.ARun.referenceLocalV a0)
              do
                let condv7682 ← (do
                  let a0 ← (pure b)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                let condb7683 ← Clj.asBool condv7682
                if condb7683 then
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
                      let condv7670 ← (do
                        let x ← (pure o)
                        let b ← Clj.isInstance x "clojure.lang.Var"
                        pure (Value.bool b))
                      let condb7671 ← Clj.asBool condv7670
                      if condb7671 then
                        do
                          let v ← (pure o)
                          do
                            let condv7674 ← (do
                              let a0 ← (do
                                let a0 ← (pure v)
                                Compiler_isMacro call [a0])
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let condb7675 ← Clj.asBool condv7674
                            if condb7675 then
                              Clj.externalV "Java throw at line None"
                            else
                              do
                                let condv7672 ← (do
                                  let a0 ← (do
                                    let a0 ← (do
                                      let r ← (pure v)
                                      pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                    Clj.getV a0 a1)
                                  pure (Value.bool (Clj.truthy a0)))
                                let condb7673 ← Clj.asBool condv7672
                                if condb7673 then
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
                          let condv7676 ← (do
                            let x ← (pure o)
                            let b ← Clj.isInstance x "java.lang.Class"
                            pure (Value.bool b))
                          let condb7677 ← Clj.asBool condv7676
                          if condb7677 then
                            do
                              let a0 ← (pure o)
                              ConstantExpr_new call [a0]
                          else
                            do
                              let condv7678 ← (do
                                let x ← (pure o)
                                let b ← Clj.isInstance x "clojure.lang.Symbol"
                                pure (Value.bool b))
                              let condb7679 ← Clj.asBool condv7678
                              if condb7679 then
                                Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                              else
                                Clj.externalV "Java throw at line None"
          else
            do
              let condv7688 ← ((do
                let andx7684 ← (do
                let a0 ← (do
                  let a0 ← (pure sym)
                  Clj.externalV "unmodeled static: clojure.lang.Compiler/namespaceFor")
                let a1 ← (pure Value.nil)
                pure (Value.bool (Clj.identicalV a0 a1)))
                let andp7685 ← Clj.asBool andx7684
                if andp7685 then
                  (do
                    let andy7686 ← (do
                let x ← (do
                  let a0 ← (do
                    let r ← (pure sym)
                    pure (Clj.symbolField r "name"))
                  Clj.externalV "unmodeled static: clojure.lang.Util/isPosDigit")
                let b ← Clj.asBool x
                pure (Value.bool (!b)))
                    let andq7687 ← Clj.asBool andy7686
                    pure (Value.bool andq7687))
                else pure (Value.bool false)))
              let condb7689 ← Clj.asBool condv7688
              if condb7689 then
                do
                  let nsSym ← (do
                    let a0 ← (do
                      let r ← (pure sym)
                      pure (Clj.symbolField r "ns"))
                    Clj.externalV "unmodeled static: clojure.lang.Symbol/intern")
                  do
                    let c ← (pure Value.nil)
                    do
                      let condv7690 ← (do
                        let a0 ← (pure c)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7691 ← Clj.asBool condv7690
                      if condb7691 then
                        do
                          let condv7692 ← (do
                            let a0 ← (do
                              let a0 ← (pure c)
                              let a1 ← (do
                                let r ← (pure sym)
                                pure (Clj.symbolField r "name"))
                              let a2 ← (pure (Value.bool true))
                              Clj.externalV "unmodeled static: clojure.lang.Reflector/getField")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb7693 ← Clj.asBool condv7692
                          if condb7693 then
                            do
                              let maybeOverloads ← (do
                                let a0 ← (pure c)
                                let a1 ← (do
                                  let r ← (pure sym)
                                  pure (Clj.symbolField r "name"))
                                let a2 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/STATIC")
                                Clj.externalV "unmodeled static: clojure.lang.Compiler.QualifiedMethodExpr/methodOverloads")
                              do
                                let condv7694 ← (do
                                  let r ← (pure maybeOverloads)
                                  Clj.listEmptyV r)
                                let condb7695 ← Clj.asBool condv7694
                                if condb7695 then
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
                            let condv7670 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "clojure.lang.Var"
                              pure (Value.bool b))
                            let condb7671 ← Clj.asBool condv7670
                            if condb7671 then
                              do
                                let v ← (pure o)
                                do
                                  let condv7674 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure v)
                                      Compiler_isMacro call [a0])
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb7675 ← Clj.asBool condv7674
                                  if condb7675 then
                                    Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let condv7672 ← (do
                                        let a0 ← (do
                                          let a0 ← (do
                                            let r ← (pure v)
                                            pure Value.nil)
                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                          Clj.getV a0 a1)
                                        pure (Value.bool (Clj.truthy a0)))
                                      let condb7673 ← Clj.asBool condv7672
                                      if condb7673 then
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
                                let condv7676 ← (do
                                  let x ← (pure o)
                                  let b ← Clj.isInstance x "java.lang.Class"
                                  pure (Value.bool b))
                                let condb7677 ← Clj.asBool condv7676
                                if condb7677 then
                                  do
                                    let a0 ← (pure o)
                                    ConstantExpr_new call [a0]
                                else
                                  do
                                    let condv7678 ← (do
                                      let x ← (pure o)
                                      let b ← Clj.isInstance x "clojure.lang.Symbol"
                                      pure (Value.bool b))
                                    let condb7679 ← Clj.asBool condv7678
                                    if condb7679 then
                                      Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                                    else
                                      Clj.externalV "Java throw at line None"
              else
                do
                  let o ← (do
                    let a0 ← (pure sym)
                    Compiler_resolve call [a0])
                  do
                    let condv7670 ← (do
                      let x ← (pure o)
                      let b ← Clj.isInstance x "clojure.lang.Var"
                      pure (Value.bool b))
                    let condb7671 ← Clj.asBool condv7670
                    if condb7671 then
                      do
                        let v ← (pure o)
                        do
                          let condv7674 ← (do
                            let a0 ← (do
                              let a0 ← (pure v)
                              Compiler_isMacro call [a0])
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb7675 ← Clj.asBool condv7674
                          if condb7675 then
                            Clj.externalV "Java throw at line None"
                          else
                            do
                              let condv7672 ← (do
                                let a0 ← (do
                                  let a0 ← (do
                                    let r ← (pure v)
                                    pure Value.nil)
                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                  Clj.getV a0 a1)
                                pure (Value.bool (Clj.truthy a0)))
                              let condb7673 ← Clj.asBool condv7672
                              if condb7673 then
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
                        let condv7676 ← (do
                          let x ← (pure o)
                          let b ← Clj.isInstance x "java.lang.Class"
                          pure (Value.bool b))
                        let condb7677 ← Clj.asBool condv7676
                        if condb7677 then
                          do
                            let a0 ← (pure o)
                            ConstantExpr_new call [a0]
                        else
                          do
                            let condv7678 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "clojure.lang.Symbol"
                              pure (Value.bool b))
                            let condb7679 ← Clj.asBool condv7678
                            if condb7679 then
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
  | "clojure.lang.Compiler.LetFnExpr.Parser", "parse" => some (LetFnExprParser_parse call recv args)
  | "clojure.lang.Compiler.LetExpr", "emit" => some (LetExpr_emit call recv args)
  | "clojure.lang.Compiler.LetExpr", "doEmit" => some (LetExpr_doEmit call recv args)
  | "clojure.lang.Compiler.LetExpr.Parser", "parse" => some (LetExprParser_parse call recv args)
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
