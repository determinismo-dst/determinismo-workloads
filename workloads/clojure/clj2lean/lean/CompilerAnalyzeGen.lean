import Clj

set_option linter.unusedVariables false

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
                                        call r "get" [])
                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.InvokeExpr/onKey")
                                      Clj.getV a0 a1)
                                    do
                                      let this ← (do
                                        let v ← (do
                                          let a0 ← (pure pon)
                                          let a1 ← (pure (Value.bool false))
                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.HostExpr/maybeClass")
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
                                                call r "get" [])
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
  partial def KeywordExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.KeywordExpr/val" args.length)
    else
      Clj.jfield this "k"
  partial def NumberExpr_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler.NumberExpr/parse" args.length)
    else
      let form := args.getD 0 Value.nil
      do
        let condv35 ← ((do
          let andx31 ← ((do
          let andx27 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Integer"
          pure (Value.bool b))
          let andp28 ← Clj.asBool andx27
          if andp28 then
            pure (Value.bool true)
          else
            (do
              let andy29 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Double"
          pure (Value.bool b))
              let andq30 ← Clj.asBool andy29
              pure (Value.bool andq30))))
          let andp32 ← Clj.asBool andx31
          if andp32 then
            pure (Value.bool true)
          else
            (do
              let andy33 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Long"
          pure (Value.bool b))
              let andq34 ← Clj.asBool andy33
              pure (Value.bool andq34))))
        let condb36 ← Clj.asBool condv35
        if condb36 then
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
          let condv61 ← (do
            let a0 ← (pure argCount)
            let a1 ← (pure (Value.long 1))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb62 ← Clj.asBool condv61
          if condb62 then
            do
              let exData ← (Clj.externalV "unmodeled new: clojure.lang.PersistentArrayMap")
              Clj.externalV "Java throw at line None"
          else
            do
              let v ← (do
                let a0 ← (pure form)
                Clj.secondV a0)
              do
                let condv55 ← (do
                  let a0 ← (pure v)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb56 ← Clj.asBool condv55
                if condb56 then
                  pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
                else
                  do
                    let condv57 ← (do
                      let a0 ← (pure v)
                      let a1 ← (pure (Value.bool true))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb58 ← Clj.asBool condv57
                    if condb58 then
                      pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
                    else
                      do
                        let condv59 ← (do
                          let a0 ← (pure v)
                          let a1 ← (pure (Value.bool false))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let condb60 ← Clj.asBool condv59
                        if condb60 then
                          pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                        else
                          do
                            let condv37 ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "java.lang.Number"
                              pure (Value.bool b))
                            let condb38 ← Clj.asBool condv37
                            if condb38 then
                              do
                                let a0 ← (pure v)
                                NumberExpr_parse call [a0]
                            else
                              do
                                let condv39 ← (do
                                  let x ← (pure v)
                                  let b ← Clj.isInstance x "java.lang.String"
                                  pure (Value.bool b))
                                let condb40 ← Clj.asBool condv39
                                if condb40 then
                                  do
                                    let a0 ← (pure v)
                                    StringExpr_new call [a0]
                                else
                                  do
                                    let condv53 ← ((do
                                      let andx49 ← ((do
                                      let andx41 ← (do
                                      let x ← (pure v)
                                      let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                      pure (Value.bool b))
                                      let andp42 ← Clj.asBool andx41
                                      if andp42 then
                                        (do
                                          let andy43 ← (do
                                      let a0 ← (do
                                        let r ← (pure v)
                                        Clj.javaCountV r)
                                      let a1 ← (pure (Value.long 0))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let andq44 ← Clj.asBool andy43
                                          pure (Value.bool andq44))
                                      else pure (Value.bool false)))
                                      let andp50 ← Clj.asBool andx49
                                      if andp50 then
                                        (do
                                          let andy51 ← ((do
                                      let andx45 ← (do
                                      let x ← (do
                                        let x ← (pure v)
                                        let b ← Clj.isInstance x "clojure.lang.IObj"
                                        pure (Value.bool b))
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                      let andp46 ← Clj.asBool andx45
                                      if andp46 then
                                        pure (Value.bool true)
                                      else
                                        (do
                                          let andy47 ← (do
                                      let a0 ← (do
                                        let r ← (pure v)
                                        pure Value.nil)
                                      let a1 ← (pure Value.nil)
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let andq48 ← Clj.asBool andy47
                                          pure (Value.bool andq48))))
                                          let andq52 ← Clj.asBool andy51
                                          pure (Value.bool andq52))
                                      else pure (Value.bool false)))
                                    let condb54 ← Clj.asBool condv53
                                    if condb54 then
                                      do
                                        let a0 ← (pure v)
                                        EmptyExpr_new call [a0]
                                    else
                                      do
                                        let a0 ← (pure v)
                                        ConstantExpr_new call [a0]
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
          let condv63 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb64 ← Clj.asBool condv63
          if condb64 then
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
  partial def BooleanExpr_val (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.BooleanExpr/val" args.length)
    else
      (do
        let condx65 ← (Clj.jfield this "val")
        let condp66 ← Clj.asBool condx65
        if condp66 then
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
        let condv67 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "STATEMENT"))
          pure (Value.bool ((!Clj.identicalV a0 a1))))
        let condb68 ← Clj.asBool condv67
        if condb68 then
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
  partial def ThrowExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.ThrowExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let condv69 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "EVAL"))
          pure (Value.bool (Clj.identicalV a0 a1)))
        let condb70 ← Clj.asBool condv69
        if condb70 then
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
            let condv71 ← (do
              let a0 ← (do
                let a0 ← (pure form)
                Clj.javaCountV a0)
              let a1 ← (pure (Value.long 1))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb72 ← Clj.asBool condv71
            if condb72 then
              Clj.externalV "Java throw at line None"
            else
              do
                let condv73 ← (do
                  let a0 ← (do
                    let a0 ← (pure form)
                    Clj.javaCountV a0)
                  let a1 ← (pure (Value.long 2))
                  Clj.gt a0 a1)
                let condb74 ← Clj.asBool condv73
                if condb74 then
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
          let condv77 ← (do
            let a0 ← (do
              let r ← (pure form)
              Clj.javaCountV r)
            let a1 ← (pure (Value.long 4))
            Clj.gt a0 a1)
          let condb78 ← Clj.asBool condv77
          if condb78 then
            Clj.externalV "Java throw at line None"
          else
            do
              let condv79 ← (do
                let a0 ← (do
                  let r ← (pure form)
                  Clj.javaCountV r)
                let a1 ← (pure (Value.long 3))
                Clj.lt a0 a1)
              let condb80 ← Clj.asBool condv79
              if condb80 then
                Clj.externalV "Java throw at line None"
              else
                do
                  let branch ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                  do
                    let testexpr ← (do
                      let a0 ← ((do
                        let condx75 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp76 ← Clj.asBool condx75
                        if condp76 then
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
  partial def IfExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.IfExpr/eval" args.length)
    else
      do
        let t ← (do
          let r ← (Clj.jfield this "testExpr")
          call r "eval" [])
        do
          let condv85 ← ((do
            let andx81 ← (do
            let a0 ← (pure t)
            let a1 ← (pure Value.nil)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
            let andp82 ← Clj.asBool andx81
            if andp82 then
              (do
                let andy83 ← (do
            let a0 ← (pure t)
            let a1 ← (pure (Value.bool false))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
                let andq84 ← Clj.asBool andy83
                pure (Value.bool andq84))
            else pure (Value.bool false)))
          let condb86 ← Clj.asBool condv85
          if condb86 then
            do
              let r ← (Clj.jfield this "thenExpr")
              call r "eval" []
          else
            do
              let r ← (Clj.jfield this "elseExpr")
              call r "eval" []
  partial def EmptyExpr_eval (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 0 then
      ARun.err (.arity "clojure.lang.Compiler.EmptyExpr/eval" args.length)
    else
      Clj.jfield this "coll"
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
                let condv87 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb88 ← Clj.asBool condv87
                if condb88 then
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
                        let condv101 ← (do
                          let a0 ← (pure s)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb102 ← Clj.asBool condv101
                        if condb102 then
                          do
                            let e ← (do
                              let r ← (pure s)
                              Clj.firstV r)
                            do
                              let k ← (do
                                let a0 ← ((do
                                  let condx89 ← (do
                                  let a0 ← (pure context)
                                  let a1 ← (pure (Value.kw "EVAL"))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                  let condp90 ← Clj.asBool condx89
                                  if condp90 then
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
                                    let condx91 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let condp92 ← Clj.asBool condx91
                                    if condp92 then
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
                                      let condv95 ← (do
                                        let x ← (pure k)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                        pure (Value.bool b))
                                      let condb96 ← Clj.asBool condv95
                                      if condb96 then
                                        do
                                          let kval ← (do
                                            let r ← (pure k)
                                            call r "eval" [])
                                          do
                                            let condv97 ← (do
                                              let r ← (pure constantKeys)
                                              let a0 ← (pure kval)
                                              Clj.containsV r a0)
                                            let condb98 ← Clj.asBool condv97
                                            if condb98 then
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
                                        let condv99 ← (do
                                          let x ← (do
                                            let x ← (pure v)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                        let condb100 ← Clj.asBool condv99
                                        if condb100 then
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
                      let condv107 ← ((do
                        let andx103 ← (do
                        let x ← (pure form)
                        let b ← Clj.isInstance x "clojure.lang.IObj"
                        pure (Value.bool b))
                        let andp104 ← Clj.asBool andx103
                        if andp104 then
                          (do
                            let andy105 ← (do
                        let a0 ← (do
                          let r ← (pure form)
                          pure Value.nil)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let andq106 ← Clj.asBool andy105
                            pure (Value.bool andq106))
                        else pure (Value.bool false)))
                      let condb108 ← Clj.asBool condv107
                      if condb108 then
                        do
                          let a0 ← (pure ret)
                          let a1 ← (do
                            let a0 ← ((do
                              let condx109 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                              let condp110 ← Clj.asBool condx109
                              if condp110 then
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
                          let condv111 ← (pure keysConstant)
                          let condb112 ← Clj.asBool condv111
                          if condb112 then
                            do
                              let condv117 ← (do
                                let x ← (pure allConstantKeysUnique)
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb118 ← Clj.asBool condv117
                              if condb118 then
                                Clj.externalV "Java throw at line None"
                              else
                                do
                                  let condv113 ← (pure valsConstant)
                                  let condb114 ← Clj.asBool condv113
                                  if condb114 then
                                    do
                                      let mut m := (← (pure (Value.mapv [])))
                                      do
                                        let mut i := (← (pure (Value.long 0)))
                                        do
                                          let mut done2 := false
                                          while !done2 do
                                            do
                                              let condv115 ← (do
                                                let a0 ← (pure i)
                                                let a1 ← (do
                                                  let r ← (pure keyvals)
                                                  Clj.javaCountV r)
                                                Clj.lt a0 a1)
                                              let condb116 ← Clj.asBool condv115
                                              if condb116 then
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
                let condv119 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "keyvals")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb120 ← Clj.asBool condv119
                if condb120 then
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
                  let condv125 ← (do
                    let a0 ← (pure s)
                    let a1 ← (pure Value.nil)
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let condb126 ← Clj.asBool condv125
                  if condb126 then
                    do
                      let e ← (do
                        let r ← (pure s)
                        Clj.firstV r)
                      do
                        let expr ← (do
                          let a0 ← ((do
                            let condx121 ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "EVAL"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                            let condp122 ← Clj.asBool condx121
                            if condp122 then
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
                            let condv123 ← (do
                              let x ← (do
                                let x ← (pure expr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                pure (Value.bool b))
                              let b ← Clj.asBool x
                              pure (Value.bool (!b)))
                            let condb124 ← Clj.asBool condv123
                            if condb124 then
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
                let condv131 ← ((do
                  let andx127 ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let andp128 ← Clj.asBool andx127
                  if andp128 then
                    (do
                      let andy129 ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let andq130 ← Clj.asBool andy129
                      pure (Value.bool andq130))
                  else pure (Value.bool false)))
                let condb132 ← Clj.asBool condv131
                if condb132 then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let condx133 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp134 ← Clj.asBool condx133
                        if condp134 then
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
                    let condv135 ← (pure constant)
                    let condb136 ← Clj.asBool condv135
                    if condb136 then
                      do
                        let mut set := (← (pure (Value.setv [])))
                        do
                          let mut i := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let condv137 ← (do
                                  let a0 ← (pure i)
                                  let a1 ← (do
                                    let r ← (pure keys)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let condb138 ← Clj.asBool condv137
                                if condb138 then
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
                let condv139 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "keys")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb140 ← Clj.asBool condv139
                if condb140 then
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
                  let condv145 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (pure form)
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb146 ← Clj.asBool condv145
                  if condb146 then
                    do
                      let v ← (do
                        let a0 ← ((do
                          let condx141 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let condp142 ← Clj.asBool condx141
                          if condp142 then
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
                          let condv143 ← (do
                            let x ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                              pure (Value.bool b))
                            let b ← Clj.asBool x
                            pure (Value.bool (!b)))
                          let condb144 ← Clj.asBool condv143
                          if condb144 then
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
                let condv151 ← ((do
                  let andx147 ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let andp148 ← Clj.asBool andx147
                  if andp148 then
                    (do
                      let andy149 ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let andq150 ← Clj.asBool andy149
                      pure (Value.bool andq150))
                  else pure (Value.bool false)))
                let condb152 ← Clj.asBool condv151
                if condb152 then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let condx153 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp154 ← Clj.asBool condx153
                        if condp154 then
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
                    let condv155 ← (pure constant)
                    let condb156 ← Clj.asBool condv155
                    if condb156 then
                      do
                        let mut rv := (← (pure (Value.vec [])))
                        do
                          let mut i_157 := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let condv158 ← (do
                                  let a0 ← (pure i_157)
                                  let a1 ← (do
                                    let r ← (pure args)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let condb159 ← Clj.asBool condv158
                                if condb159 then
                                  do
                                    let ve ← (do
                                      let r ← (pure args)
                                      let a0 ← (pure i_157)
                                      Clj.vectorNthV r a0)
                                    do
                                      rv := (← (do
                                        let r ← (pure rv)
                                        let a0 ← (do
                                          let r ← (pure ve)
                                          call r "val" [])
                                        Clj.conjV r a0))
                                      do
                                        i_157 := (← (Clj.intAdd i_157 (Value.long 1)))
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
                let condv160 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb161 ← Clj.asBool condv160
                if condb161 then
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
  partial def InvokeExpr_parse (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.InvokeExpr/parse" args.length)
    else
      let mut context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let tailPosition ← (pure (Value.bool false))
        do
          let condv236 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "EVAL"))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb237 ← Clj.asBool condv236
          if condb237 then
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
              let condv308 ← ((do
                let andx242 ← ((do
                let andx238 ← (do
                let x ← (pure fexpr)
                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                pure (Value.bool b))
                let andp239 ← Clj.asBool andx238
                if andp239 then
                  (do
                    let andy240 ← (do
                let r ← (do
                  let o ← (pure fexpr)
                  Clj.jfield o "var")
                let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/INSTANCE")
                Clj.equivV r a0)
                    let andq241 ← Clj.asBool andy240
                    pure (Value.bool andq241))
                else pure (Value.bool false)))
                let andp243 ← Clj.asBool andx242
                if andp243 then
                  (do
                    let andy244 ← (do
                let a0 ← (do
                  let a0 ← (pure form)
                  Clj.javaCountV a0)
                let a1 ← (pure (Value.long 3))
                pure (Value.bool (Clj.identicalV a0 a1)))
                    let andq245 ← Clj.asBool andy244
                    pure (Value.bool andq245))
                else pure (Value.bool false)))
              let condb309 ← Clj.asBool condv308
              if condb309 then
                do
                  let sexpr ← (do
                    let a0 ← (pure (Value.kw "EXPRESSION"))
                    let a1 ← (do
                      let a0 ← (pure form)
                      Clj.secondV a0)
                    Compiler_analyze_2 call [a0, a1])
                  do
                    let condv310 ← (do
                      let x ← (pure sexpr)
                      let b ← Clj.isInstance x "clojure.lang.Compiler.ConstantExpr"
                      pure (Value.bool b))
                    let condb311 ← Clj.asBool condv310
                    if condb311 then
                      do
                        let val ← (do
                          let r ← (pure sexpr)
                          call r "val" [])
                        do
                          let condv312 ← (do
                            let x ← (pure val)
                            let b ← Clj.isInstance x "java.lang.Class"
                            pure (Value.bool b))
                          let condb313 ← Clj.asBool condv312
                          if condb313 then
                            Clj.externalV "unmodeled new: clojure.lang.Compiler.InstanceOfExpr"
                          else
                            do
                              let condv294 ← ((do
                                let andx250 ← ((do
                                let andx246 ← (do
                                let a0 ← (pure (Value.bool false))
                                let b ← Clj.asBool a0
                                pure (Value.bool b))
                                let andp247 ← Clj.asBool andx246
                                if andp247 then
                                  (do
                                    let andy248 ← (do
                                let x ← (pure fexpr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                pure (Value.bool b))
                                    let andq249 ← Clj.asBool andy248
                                    pure (Value.bool andq249))
                                else pure (Value.bool false)))
                                let andp251 ← Clj.asBool andx250
                                if andp251 then
                                  (do
                                    let andy252 ← (do
                                let a0 ← (pure context)
                                let a1 ← (pure (Value.kw "EVAL"))
                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                    let andq253 ← Clj.asBool andy252
                                    pure (Value.bool andq253))
                                else pure (Value.bool false)))
                              let condb295 ← Clj.asBool condv294
                              if condb295 then
                                do
                                  let v ← (do
                                    let o ← (pure fexpr)
                                    Clj.jfield o "var")
                                  do
                                    let condv300 ← ((do
                                      let andx296 ← (do
                                      let x ← (do
                                        let r ← (pure v)
                                        call r "isDynamic" [])
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                      let andp297 ← Clj.asBool andx296
                                      if andp297 then
                                        (do
                                          let andy298 ← (do
                                      let x ← (do
                                        let a0 ← (do
                                          let a0 ← (do
                                            let r ← (pure v)
                                            pure Value.nil)
                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/redefKey")
                                          let a2 ← (pure (Value.bool false))
                                          Clj.externalV "unmodeled static: clojure.lang.RT/get")
                                        let b ← Clj.asBool a0
                                        pure (Value.bool b))
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                          let andq299 ← Clj.asBool andy298
                                          pure (Value.bool andq299))
                                      else pure (Value.bool false)))
                                    let condb301 ← Clj.asBool condv300
                                    if condb301 then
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
                                                      let condx304 ← (do
                                                      let a0 ← (pure formtag)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let condp305 ← Clj.asBool condx304
                                                      if condp305 then
                                                        pure formtag
                                                      else
                                                        (do
                                                          let condx302 ← (do
                                                          let a0 ← (pure sigtag)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condp303 ← Clj.asBool condx302
                                                          if condp303 then
                                                            pure sigtag
                                                          else
                                                            pure vtag)))
                                                    let a3 ← (pure tailPosition)
                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                                  do
                                                    let condv306 ← (do
                                                      let a0 ← (pure ret)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb307 ← Clj.asBool condv306
                                                    if condb307 then
                                                      pure ret
                                                    else
                                                      do
                                                        let condv284 ← ((do
                                                          let andx254 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                          pure (Value.bool b))
                                                          let andp255 ← Clj.asBool andx254
                                                          if andp255 then
                                                            (do
                                                              let andy256 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (pure (Value.kw "EVAL"))
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let andq257 ← Clj.asBool andy256
                                                              pure (Value.bool andq257))
                                                          else pure (Value.bool false)))
                                                        let condb285 ← Clj.asBool condv284
                                                        if condb285 then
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
                                                                  let mut s_286 := (← (do
                                                                    let a0 ← (pure arglists)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done4 := false
                                                                    while !done4 do
                                                                      do
                                                                        let condv292 ← (do
                                                                          let a0 ← (pure s_286)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb293 ← Clj.asBool condv292
                                                                        if condb293 then
                                                                          do
                                                                            let mut args_287 := (← (do
                                                                              let r ← (pure s_286)
                                                                              Clj.firstV r))
                                                                            do
                                                                              let condv288 ← (do
                                                                                let a0 ← (do
                                                                                  let r ← (pure args_287)
                                                                                  Clj.javaCountV r)
                                                                                let a1 ← (pure arity)
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let condb289 ← Clj.asBool condv288
                                                                              if condb289 then
                                                                                do
                                                                                  let primc ← (pure Value.nil)
                                                                                  do
                                                                                    let condv290 ← (do
                                                                                      let a0 ← (pure primc)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb291 ← Clj.asBool condv290
                                                                                    if condb291 then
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
                                                                                  s_286 := (← (do
                                                                                    let r ← (pure s_286)
                                                                                    Clj.nextV r))
                                                                                  pure ()
                                                                        else
                                                                          done4 := true
                                                                  do
                                                                    let condv282 ← ((do
                                                                      let andx262 ← ((do
                                                                      let andx258 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                      pure (Value.bool b))
                                                                      let andp259 ← Clj.asBool andx258
                                                                      if andp259 then
                                                                        (do
                                                                          let andy260 ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure form)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 2))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andq261 ← Clj.asBool andy260
                                                                          pure (Value.bool andq261))
                                                                      else pure (Value.bool false)))
                                                                      let andp263 ← Clj.asBool andx262
                                                                      if andp263 then
                                                                        (do
                                                                          let andy264 ← (pure (Value.bool false))
                                                                          let andq265 ← Clj.asBool andy264
                                                                          pure (Value.bool andq265))
                                                                      else pure (Value.bool false)))
                                                                    let condb283 ← Clj.asBool condv282
                                                                    if condb283 then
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
                                                                        let mut args_266 := (← (pure (Value.vec [])))
                                                                        do
                                                                          let mut s_267 := (← (do
                                                                            let a0 ← (do
                                                                              let r ← (pure form)
                                                                              Clj.nextV r)
                                                                            Clj.seqV a0))
                                                                          do
                                                                            let mut done3 := false
                                                                            while !done3 do
                                                                              do
                                                                                let condv268 ← (do
                                                                                  let a0 ← (pure s_267)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let condb269 ← Clj.asBool condv268
                                                                                if condb269 then
                                                                                  do
                                                                                    args_266 := (← (do
                                                                                      let r ← (pure args_266)
                                                                                      let a0 ← (do
                                                                                        let a0 ← (pure context)
                                                                                        let a1 ← (do
                                                                                          let r ← (pure s_267)
                                                                                          Clj.firstV r)
                                                                                        Compiler_analyze_2 call [a0, a1])
                                                                                      Clj.conjV r a0))
                                                                                    do
                                                                                      s_267 := (← (do
                                                                                        let r ← (pure s_267)
                                                                                        Clj.nextV r))
                                                                                      pure ()
                                                                                else
                                                                                  done3 := true
                                                                          do
                                                                            let condv278 ← (do
                                                                              let x ← (pure fexpr)
                                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                              pure (Value.bool b))
                                                                            let condb279 ← Clj.asBool condv278
                                                                            if condb279 then
                                                                              do
                                                                                let condv280 ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args_266)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let condb281 ← Clj.asBool condv280
                                                                                if condb281 then
                                                                                  pure fexpr
                                                                                else
                                                                                  Clj.externalV "Java throw at line None"
                                                                            else
                                                                              do
                                                                                let condv270 ← (do
                                                                                  let x ← (pure fexpr)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                                  pure (Value.bool b))
                                                                                let condb271 ← Clj.asBool condv270
                                                                                if condb271 then
                                                                                  do
                                                                                    let qmexpr ← (pure fexpr)
                                                                                    do
                                                                                      let condv276 ← ((do
                                                                                        let andx272 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure qmexpr)
                                                                                          Clj.jfield o "kind")
                                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andp273 ← Clj.asBool andx272
                                                                                        if andp273 then
                                                                                          (do
                                                                                            let andy274 ← (do
                                                                                        let a0 ← (do
                                                                                          let a0 ← (pure args_266)
                                                                                          Clj.javaCountV a0)
                                                                                        let a1 ← (pure (Value.long 0))
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let andq275 ← Clj.asBool andy274
                                                                                            pure (Value.bool andq275))
                                                                                        else pure (Value.bool false)))
                                                                                      let condb277 ← Clj.asBool condv276
                                                                                      if condb277 then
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
                                                                                          let a6 ← (pure args_266)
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
                                                                                    let a5 ← (pure args_266)
                                                                                    let a6 ← (pure tailPosition)
                                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                        else
                                                          do
                                                            let condv282 ← ((do
                                                              let andx262 ← ((do
                                                              let andx258 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                              pure (Value.bool b))
                                                              let andp259 ← Clj.asBool andx258
                                                              if andp259 then
                                                                (do
                                                                  let andy260 ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure form)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 2))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andq261 ← Clj.asBool andy260
                                                                  pure (Value.bool andq261))
                                                              else pure (Value.bool false)))
                                                              let andp263 ← Clj.asBool andx262
                                                              if andp263 then
                                                                (do
                                                                  let andy264 ← (pure (Value.bool false))
                                                                  let andq265 ← Clj.asBool andy264
                                                                  pure (Value.bool andq265))
                                                              else pure (Value.bool false)))
                                                            let condb283 ← Clj.asBool condv282
                                                            if condb283 then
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
                                                                let mut args_266 := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut s_267 := (← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure form)
                                                                      Clj.nextV r)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done3 := false
                                                                    while !done3 do
                                                                      do
                                                                        let condv268 ← (do
                                                                          let a0 ← (pure s_267)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb269 ← Clj.asBool condv268
                                                                        if condb269 then
                                                                          do
                                                                            args_266 := (← (do
                                                                              let r ← (pure args_266)
                                                                              let a0 ← (do
                                                                                let a0 ← (pure context)
                                                                                let a1 ← (do
                                                                                  let r ← (pure s_267)
                                                                                  Clj.firstV r)
                                                                                Compiler_analyze_2 call [a0, a1])
                                                                              Clj.conjV r a0))
                                                                            do
                                                                              s_267 := (← (do
                                                                                let r ← (pure s_267)
                                                                                Clj.nextV r))
                                                                              pure ()
                                                                        else
                                                                          done3 := true
                                                                  do
                                                                    let condv278 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                      pure (Value.bool b))
                                                                    let condb279 ← Clj.asBool condv278
                                                                    if condb279 then
                                                                      do
                                                                        let condv280 ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args_266)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let condb281 ← Clj.asBool condv280
                                                                        if condb281 then
                                                                          pure fexpr
                                                                        else
                                                                          Clj.externalV "Java throw at line None"
                                                                    else
                                                                      do
                                                                        let condv270 ← (do
                                                                          let x ← (pure fexpr)
                                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                          pure (Value.bool b))
                                                                        let condb271 ← Clj.asBool condv270
                                                                        if condb271 then
                                                                          do
                                                                            let qmexpr ← (pure fexpr)
                                                                            do
                                                                              let condv276 ← ((do
                                                                                let andx272 ← (do
                                                                                let a0 ← (do
                                                                                  let o ← (pure qmexpr)
                                                                                  Clj.jfield o "kind")
                                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let andp273 ← Clj.asBool andx272
                                                                                if andp273 then
                                                                                  (do
                                                                                    let andy274 ← (do
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure args_266)
                                                                                  Clj.javaCountV a0)
                                                                                let a1 ← (pure (Value.long 0))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andq275 ← Clj.asBool andy274
                                                                                    pure (Value.bool andq275))
                                                                                else pure (Value.bool false)))
                                                                              let condb277 ← Clj.asBool condv276
                                                                              if condb277 then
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
                                                                                  let a6 ← (pure args_266)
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
                                                                            let a5 ← (pure args_266)
                                                                            let a6 ← (pure tailPosition)
                                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                    else
                                      do
                                        let condv284 ← ((do
                                          let andx254 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                          pure (Value.bool b))
                                          let andp255 ← Clj.asBool andx254
                                          if andp255 then
                                            (do
                                              let andy256 ← (do
                                          let a0 ← (pure context)
                                          let a1 ← (pure (Value.kw "EVAL"))
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let andq257 ← Clj.asBool andy256
                                              pure (Value.bool andq257))
                                          else pure (Value.bool false)))
                                        let condb285 ← Clj.asBool condv284
                                        if condb285 then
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
                                                  let mut s_286 := (← (do
                                                    let a0 ← (pure arglists)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done4 := false
                                                    while !done4 do
                                                      do
                                                        let condv292 ← (do
                                                          let a0 ← (pure s_286)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb293 ← Clj.asBool condv292
                                                        if condb293 then
                                                          do
                                                            let mut args_287 := (← (do
                                                              let r ← (pure s_286)
                                                              Clj.firstV r))
                                                            do
                                                              let condv288 ← (do
                                                                let a0 ← (do
                                                                  let r ← (pure args_287)
                                                                  Clj.javaCountV r)
                                                                let a1 ← (pure arity)
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let condb289 ← Clj.asBool condv288
                                                              if condb289 then
                                                                do
                                                                  let primc ← (pure Value.nil)
                                                                  do
                                                                    let condv290 ← (do
                                                                      let a0 ← (pure primc)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb291 ← Clj.asBool condv290
                                                                    if condb291 then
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
                                                                  s_286 := (← (do
                                                                    let r ← (pure s_286)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                        else
                                                          done4 := true
                                                  do
                                                    let condv282 ← ((do
                                                      let andx262 ← ((do
                                                      let andx258 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                      pure (Value.bool b))
                                                      let andp259 ← Clj.asBool andx258
                                                      if andp259 then
                                                        (do
                                                          let andy260 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure form)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 2))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andq261 ← Clj.asBool andy260
                                                          pure (Value.bool andq261))
                                                      else pure (Value.bool false)))
                                                      let andp263 ← Clj.asBool andx262
                                                      if andp263 then
                                                        (do
                                                          let andy264 ← (pure (Value.bool false))
                                                          let andq265 ← Clj.asBool andy264
                                                          pure (Value.bool andq265))
                                                      else pure (Value.bool false)))
                                                    let condb283 ← Clj.asBool condv282
                                                    if condb283 then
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
                                                        let mut args_266 := (← (pure (Value.vec [])))
                                                        do
                                                          let mut s_267 := (← (do
                                                            let a0 ← (do
                                                              let r ← (pure form)
                                                              Clj.nextV r)
                                                            Clj.seqV a0))
                                                          do
                                                            let mut done3 := false
                                                            while !done3 do
                                                              do
                                                                let condv268 ← (do
                                                                  let a0 ← (pure s_267)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb269 ← Clj.asBool condv268
                                                                if condb269 then
                                                                  do
                                                                    args_266 := (← (do
                                                                      let r ← (pure args_266)
                                                                      let a0 ← (do
                                                                        let a0 ← (pure context)
                                                                        let a1 ← (do
                                                                          let r ← (pure s_267)
                                                                          Clj.firstV r)
                                                                        Compiler_analyze_2 call [a0, a1])
                                                                      Clj.conjV r a0))
                                                                    do
                                                                      s_267 := (← (do
                                                                        let r ← (pure s_267)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                                else
                                                                  done3 := true
                                                          do
                                                            let condv278 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                              pure (Value.bool b))
                                                            let condb279 ← Clj.asBool condv278
                                                            if condb279 then
                                                              do
                                                                let condv280 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_266)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let condb281 ← Clj.asBool condv280
                                                                if condb281 then
                                                                  pure fexpr
                                                                else
                                                                  Clj.externalV "Java throw at line None"
                                                            else
                                                              do
                                                                let condv270 ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                  pure (Value.bool b))
                                                                let condb271 ← Clj.asBool condv270
                                                                if condb271 then
                                                                  do
                                                                    let qmexpr ← (pure fexpr)
                                                                    do
                                                                      let condv276 ← ((do
                                                                        let andx272 ← (do
                                                                        let a0 ← (do
                                                                          let o ← (pure qmexpr)
                                                                          Clj.jfield o "kind")
                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andp273 ← Clj.asBool andx272
                                                                        if andp273 then
                                                                          (do
                                                                            let andy274 ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure args_266)
                                                                          Clj.javaCountV a0)
                                                                        let a1 ← (pure (Value.long 0))
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let andq275 ← Clj.asBool andy274
                                                                            pure (Value.bool andq275))
                                                                        else pure (Value.bool false)))
                                                                      let condb277 ← Clj.asBool condv276
                                                                      if condb277 then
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
                                                                          let a6 ← (pure args_266)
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
                                                                    let a5 ← (pure args_266)
                                                                    let a6 ← (pure tailPosition)
                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                        else
                                          do
                                            let condv282 ← ((do
                                              let andx262 ← ((do
                                              let andx258 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                              pure (Value.bool b))
                                              let andp259 ← Clj.asBool andx258
                                              if andp259 then
                                                (do
                                                  let andy260 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure form)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 2))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let andq261 ← Clj.asBool andy260
                                                  pure (Value.bool andq261))
                                              else pure (Value.bool false)))
                                              let andp263 ← Clj.asBool andx262
                                              if andp263 then
                                                (do
                                                  let andy264 ← (pure (Value.bool false))
                                                  let andq265 ← Clj.asBool andy264
                                                  pure (Value.bool andq265))
                                              else pure (Value.bool false)))
                                            let condb283 ← Clj.asBool condv282
                                            if condb283 then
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
                                                let mut args_266 := (← (pure (Value.vec [])))
                                                do
                                                  let mut s_267 := (← (do
                                                    let a0 ← (do
                                                      let r ← (pure form)
                                                      Clj.nextV r)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done3 := false
                                                    while !done3 do
                                                      do
                                                        let condv268 ← (do
                                                          let a0 ← (pure s_267)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb269 ← Clj.asBool condv268
                                                        if condb269 then
                                                          do
                                                            args_266 := (← (do
                                                              let r ← (pure args_266)
                                                              let a0 ← (do
                                                                let a0 ← (pure context)
                                                                let a1 ← (do
                                                                  let r ← (pure s_267)
                                                                  Clj.firstV r)
                                                                Compiler_analyze_2 call [a0, a1])
                                                              Clj.conjV r a0))
                                                            do
                                                              s_267 := (← (do
                                                                let r ← (pure s_267)
                                                                Clj.nextV r))
                                                              pure ()
                                                        else
                                                          done3 := true
                                                  do
                                                    let condv278 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                      pure (Value.bool b))
                                                    let condb279 ← Clj.asBool condv278
                                                    if condb279 then
                                                      do
                                                        let condv280 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_266)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb281 ← Clj.asBool condv280
                                                        if condb281 then
                                                          pure fexpr
                                                        else
                                                          Clj.externalV "Java throw at line None"
                                                    else
                                                      do
                                                        let condv270 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                          pure (Value.bool b))
                                                        let condb271 ← Clj.asBool condv270
                                                        if condb271 then
                                                          do
                                                            let qmexpr ← (pure fexpr)
                                                            do
                                                              let condv276 ← ((do
                                                                let andx272 ← (do
                                                                let a0 ← (do
                                                                  let o ← (pure qmexpr)
                                                                  Clj.jfield o "kind")
                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andp273 ← Clj.asBool andx272
                                                                if andp273 then
                                                                  (do
                                                                    let andy274 ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args_266)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andq275 ← Clj.asBool andy274
                                                                    pure (Value.bool andq275))
                                                                else pure (Value.bool false)))
                                                              let condb277 ← Clj.asBool condv276
                                                              if condb277 then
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
                                                                  let a6 ← (pure args_266)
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
                                                            let a5 ← (pure args_266)
                                                            let a6 ← (pure tailPosition)
                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let condv284 ← ((do
                                    let andx254 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                    let andp255 ← Clj.asBool andx254
                                    if andp255 then
                                      (do
                                        let andy256 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let andq257 ← Clj.asBool andy256
                                        pure (Value.bool andq257))
                                    else pure (Value.bool false)))
                                  let condb285 ← Clj.asBool condv284
                                  if condb285 then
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
                                            let mut s_286 := (← (do
                                              let a0 ← (pure arglists)
                                              Clj.seqV a0))
                                            do
                                              let mut done4 := false
                                              while !done4 do
                                                do
                                                  let condv292 ← (do
                                                    let a0 ← (pure s_286)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb293 ← Clj.asBool condv292
                                                  if condb293 then
                                                    do
                                                      let mut args_287 := (← (do
                                                        let r ← (pure s_286)
                                                        Clj.firstV r))
                                                      do
                                                        let condv288 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_287)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure arity)
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb289 ← Clj.asBool condv288
                                                        if condb289 then
                                                          do
                                                            let primc ← (pure Value.nil)
                                                            do
                                                              let condv290 ← (do
                                                                let a0 ← (pure primc)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb291 ← Clj.asBool condv290
                                                              if condb291 then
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
                                                            s_286 := (← (do
                                                              let r ← (pure s_286)
                                                              Clj.nextV r))
                                                            pure ()
                                                  else
                                                    done4 := true
                                            do
                                              let condv282 ← ((do
                                                let andx262 ← ((do
                                                let andx258 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let andp259 ← Clj.asBool andx258
                                                if andp259 then
                                                  (do
                                                    let andy260 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andq261 ← Clj.asBool andy260
                                                    pure (Value.bool andq261))
                                                else pure (Value.bool false)))
                                                let andp263 ← Clj.asBool andx262
                                                if andp263 then
                                                  (do
                                                    let andy264 ← (pure (Value.bool false))
                                                    let andq265 ← Clj.asBool andy264
                                                    pure (Value.bool andq265))
                                                else pure (Value.bool false)))
                                              let condb283 ← Clj.asBool condv282
                                              if condb283 then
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
                                                  let mut args_266 := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s_267 := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done3 := false
                                                      while !done3 do
                                                        do
                                                          let condv268 ← (do
                                                            let a0 ← (pure s_267)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condb269 ← Clj.asBool condv268
                                                          if condb269 then
                                                            do
                                                              args_266 := (← (do
                                                                let r ← (pure args_266)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s_267)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s_267 := (← (do
                                                                  let r ← (pure s_267)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done3 := true
                                                    do
                                                      let condv278 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let condb279 ← Clj.asBool condv278
                                                      if condb279 then
                                                        do
                                                          let condv280 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_266)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let condb281 ← Clj.asBool condv280
                                                          if condb281 then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let condv270 ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let condb271 ← Clj.asBool condv270
                                                          if condb271 then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let condv276 ← ((do
                                                                  let andx272 ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andp273 ← Clj.asBool andx272
                                                                  if andp273 then
                                                                    (do
                                                                      let andy274 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_266)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let andq275 ← Clj.asBool andy274
                                                                      pure (Value.bool andq275))
                                                                  else pure (Value.bool false)))
                                                                let condb277 ← Clj.asBool condv276
                                                                if condb277 then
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
                                                                    let a6 ← (pure args_266)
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
                                                              let a5 ← (pure args_266)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let condv282 ← ((do
                                        let andx262 ← ((do
                                        let andx258 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let andp259 ← Clj.asBool andx258
                                        if andp259 then
                                          (do
                                            let andy260 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andq261 ← Clj.asBool andy260
                                            pure (Value.bool andq261))
                                        else pure (Value.bool false)))
                                        let andp263 ← Clj.asBool andx262
                                        if andp263 then
                                          (do
                                            let andy264 ← (pure (Value.bool false))
                                            let andq265 ← Clj.asBool andy264
                                            pure (Value.bool andq265))
                                        else pure (Value.bool false)))
                                      let condb283 ← Clj.asBool condv282
                                      if condb283 then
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
                                          let mut args_266 := (← (pure (Value.vec [])))
                                          do
                                            let mut s_267 := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done3 := false
                                              while !done3 do
                                                do
                                                  let condv268 ← (do
                                                    let a0 ← (pure s_267)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb269 ← Clj.asBool condv268
                                                  if condb269 then
                                                    do
                                                      args_266 := (← (do
                                                        let r ← (pure args_266)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s_267)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s_267 := (← (do
                                                          let r ← (pure s_267)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done3 := true
                                            do
                                              let condv278 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let condb279 ← Clj.asBool condv278
                                              if condb279 then
                                                do
                                                  let condv280 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_266)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb281 ← Clj.asBool condv280
                                                  if condb281 then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let condv270 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let condb271 ← Clj.asBool condv270
                                                  if condb271 then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let condv276 ← ((do
                                                          let andx272 ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andp273 ← Clj.asBool andx272
                                                          if andp273 then
                                                            (do
                                                              let andy274 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_266)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq275 ← Clj.asBool andy274
                                                              pure (Value.bool andq275))
                                                          else pure (Value.bool false)))
                                                        let condb277 ← Clj.asBool condv276
                                                        if condb277 then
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
                                                            let a6 ← (pure args_266)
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
                                                      let a5 ← (pure args_266)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                    else
                      do
                        let condv294 ← ((do
                          let andx250 ← ((do
                          let andx246 ← (do
                          let a0 ← (pure (Value.bool false))
                          let b ← Clj.asBool a0
                          pure (Value.bool b))
                          let andp247 ← Clj.asBool andx246
                          if andp247 then
                            (do
                              let andy248 ← (do
                          let x ← (pure fexpr)
                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                          pure (Value.bool b))
                              let andq249 ← Clj.asBool andy248
                              pure (Value.bool andq249))
                          else pure (Value.bool false)))
                          let andp251 ← Clj.asBool andx250
                          if andp251 then
                            (do
                              let andy252 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andq253 ← Clj.asBool andy252
                              pure (Value.bool andq253))
                          else pure (Value.bool false)))
                        let condb295 ← Clj.asBool condv294
                        if condb295 then
                          do
                            let v ← (do
                              let o ← (pure fexpr)
                              Clj.jfield o "var")
                            do
                              let condv300 ← ((do
                                let andx296 ← (do
                                let x ← (do
                                  let r ← (pure v)
                                  call r "isDynamic" [])
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                                let andp297 ← Clj.asBool andx296
                                if andp297 then
                                  (do
                                    let andy298 ← (do
                                let x ← (do
                                  let a0 ← (do
                                    let a0 ← (do
                                      let r ← (pure v)
                                      pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/redefKey")
                                    let a2 ← (pure (Value.bool false))
                                    Clj.externalV "unmodeled static: clojure.lang.RT/get")
                                  let b ← Clj.asBool a0
                                  pure (Value.bool b))
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                                    let andq299 ← Clj.asBool andy298
                                    pure (Value.bool andq299))
                                else pure (Value.bool false)))
                              let condb301 ← Clj.asBool condv300
                              if condb301 then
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
                                                let condx304 ← (do
                                                let a0 ← (pure formtag)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let condp305 ← Clj.asBool condx304
                                                if condp305 then
                                                  pure formtag
                                                else
                                                  (do
                                                    let condx302 ← (do
                                                    let a0 ← (pure sigtag)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condp303 ← Clj.asBool condx302
                                                    if condp303 then
                                                      pure sigtag
                                                    else
                                                      pure vtag)))
                                              let a3 ← (pure tailPosition)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                            do
                                              let condv306 ← (do
                                                let a0 ← (pure ret)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb307 ← Clj.asBool condv306
                                              if condb307 then
                                                pure ret
                                              else
                                                do
                                                  let condv284 ← ((do
                                                    let andx254 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                    pure (Value.bool b))
                                                    let andp255 ← Clj.asBool andx254
                                                    if andp255 then
                                                      (do
                                                        let andy256 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure (Value.kw "EVAL"))
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let andq257 ← Clj.asBool andy256
                                                        pure (Value.bool andq257))
                                                    else pure (Value.bool false)))
                                                  let condb285 ← Clj.asBool condv284
                                                  if condb285 then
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
                                                            let mut s_286 := (← (do
                                                              let a0 ← (pure arglists)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done4 := false
                                                              while !done4 do
                                                                do
                                                                  let condv292 ← (do
                                                                    let a0 ← (pure s_286)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb293 ← Clj.asBool condv292
                                                                  if condb293 then
                                                                    do
                                                                      let mut args_287 := (← (do
                                                                        let r ← (pure s_286)
                                                                        Clj.firstV r))
                                                                      do
                                                                        let condv288 ← (do
                                                                          let a0 ← (do
                                                                            let r ← (pure args_287)
                                                                            Clj.javaCountV r)
                                                                          let a1 ← (pure arity)
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let condb289 ← Clj.asBool condv288
                                                                        if condb289 then
                                                                          do
                                                                            let primc ← (pure Value.nil)
                                                                            do
                                                                              let condv290 ← (do
                                                                                let a0 ← (pure primc)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let condb291 ← Clj.asBool condv290
                                                                              if condb291 then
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
                                                                            s_286 := (← (do
                                                                              let r ← (pure s_286)
                                                                              Clj.nextV r))
                                                                            pure ()
                                                                  else
                                                                    done4 := true
                                                            do
                                                              let condv282 ← ((do
                                                                let andx262 ← ((do
                                                                let andx258 ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                pure (Value.bool b))
                                                                let andp259 ← Clj.asBool andx258
                                                                if andp259 then
                                                                  (do
                                                                    let andy260 ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure form)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 2))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andq261 ← Clj.asBool andy260
                                                                    pure (Value.bool andq261))
                                                                else pure (Value.bool false)))
                                                                let andp263 ← Clj.asBool andx262
                                                                if andp263 then
                                                                  (do
                                                                    let andy264 ← (pure (Value.bool false))
                                                                    let andq265 ← Clj.asBool andy264
                                                                    pure (Value.bool andq265))
                                                                else pure (Value.bool false)))
                                                              let condb283 ← Clj.asBool condv282
                                                              if condb283 then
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
                                                                  let mut args_266 := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut s_267 := (← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure form)
                                                                        Clj.nextV r)
                                                                      Clj.seqV a0))
                                                                    do
                                                                      let mut done3 := false
                                                                      while !done3 do
                                                                        do
                                                                          let condv268 ← (do
                                                                            let a0 ← (pure s_267)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let condb269 ← Clj.asBool condv268
                                                                          if condb269 then
                                                                            do
                                                                              args_266 := (← (do
                                                                                let r ← (pure args_266)
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (do
                                                                                    let r ← (pure s_267)
                                                                                    Clj.firstV r)
                                                                                  Compiler_analyze_2 call [a0, a1])
                                                                                Clj.conjV r a0))
                                                                              do
                                                                                s_267 := (← (do
                                                                                  let r ← (pure s_267)
                                                                                  Clj.nextV r))
                                                                                pure ()
                                                                          else
                                                                            done3 := true
                                                                    do
                                                                      let condv278 ← (do
                                                                        let x ← (pure fexpr)
                                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                        pure (Value.bool b))
                                                                      let condb279 ← Clj.asBool condv278
                                                                      if condb279 then
                                                                        do
                                                                          let condv280 ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args_266)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let condb281 ← Clj.asBool condv280
                                                                          if condb281 then
                                                                            pure fexpr
                                                                          else
                                                                            Clj.externalV "Java throw at line None"
                                                                      else
                                                                        do
                                                                          let condv270 ← (do
                                                                            let x ← (pure fexpr)
                                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                            pure (Value.bool b))
                                                                          let condb271 ← Clj.asBool condv270
                                                                          if condb271 then
                                                                            do
                                                                              let qmexpr ← (pure fexpr)
                                                                              do
                                                                                let condv276 ← ((do
                                                                                  let andx272 ← (do
                                                                                  let a0 ← (do
                                                                                    let o ← (pure qmexpr)
                                                                                    Clj.jfield o "kind")
                                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp273 ← Clj.asBool andx272
                                                                                  if andp273 then
                                                                                    (do
                                                                                      let andy274 ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args_266)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq275 ← Clj.asBool andy274
                                                                                      pure (Value.bool andq275))
                                                                                  else pure (Value.bool false)))
                                                                                let condb277 ← Clj.asBool condv276
                                                                                if condb277 then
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
                                                                                    let a6 ← (pure args_266)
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
                                                                              let a5 ← (pure args_266)
                                                                              let a6 ← (pure tailPosition)
                                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                  else
                                                    do
                                                      let condv282 ← ((do
                                                        let andx262 ← ((do
                                                        let andx258 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                        pure (Value.bool b))
                                                        let andp259 ← Clj.asBool andx258
                                                        if andp259 then
                                                          (do
                                                            let andy260 ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure form)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 2))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andq261 ← Clj.asBool andy260
                                                            pure (Value.bool andq261))
                                                        else pure (Value.bool false)))
                                                        let andp263 ← Clj.asBool andx262
                                                        if andp263 then
                                                          (do
                                                            let andy264 ← (pure (Value.bool false))
                                                            let andq265 ← Clj.asBool andy264
                                                            pure (Value.bool andq265))
                                                        else pure (Value.bool false)))
                                                      let condb283 ← Clj.asBool condv282
                                                      if condb283 then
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
                                                          let mut args_266 := (← (pure (Value.vec [])))
                                                          do
                                                            let mut s_267 := (← (do
                                                              let a0 ← (do
                                                                let r ← (pure form)
                                                                Clj.nextV r)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done3 := false
                                                              while !done3 do
                                                                do
                                                                  let condv268 ← (do
                                                                    let a0 ← (pure s_267)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb269 ← Clj.asBool condv268
                                                                  if condb269 then
                                                                    do
                                                                      args_266 := (← (do
                                                                        let r ← (pure args_266)
                                                                        let a0 ← (do
                                                                          let a0 ← (pure context)
                                                                          let a1 ← (do
                                                                            let r ← (pure s_267)
                                                                            Clj.firstV r)
                                                                          Compiler_analyze_2 call [a0, a1])
                                                                        Clj.conjV r a0))
                                                                      do
                                                                        s_267 := (← (do
                                                                          let r ← (pure s_267)
                                                                          Clj.nextV r))
                                                                        pure ()
                                                                  else
                                                                    done3 := true
                                                            do
                                                              let condv278 ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                pure (Value.bool b))
                                                              let condb279 ← Clj.asBool condv278
                                                              if condb279 then
                                                                do
                                                                  let condv280 ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args_266)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let condb281 ← Clj.asBool condv280
                                                                  if condb281 then
                                                                    pure fexpr
                                                                  else
                                                                    Clj.externalV "Java throw at line None"
                                                              else
                                                                do
                                                                  let condv270 ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                    pure (Value.bool b))
                                                                  let condb271 ← Clj.asBool condv270
                                                                  if condb271 then
                                                                    do
                                                                      let qmexpr ← (pure fexpr)
                                                                      do
                                                                        let condv276 ← ((do
                                                                          let andx272 ← (do
                                                                          let a0 ← (do
                                                                            let o ← (pure qmexpr)
                                                                            Clj.jfield o "kind")
                                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andp273 ← Clj.asBool andx272
                                                                          if andp273 then
                                                                            (do
                                                                              let andy274 ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args_266)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let andq275 ← Clj.asBool andy274
                                                                              pure (Value.bool andq275))
                                                                          else pure (Value.bool false)))
                                                                        let condb277 ← Clj.asBool condv276
                                                                        if condb277 then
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
                                                                            let a6 ← (pure args_266)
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
                                                                      let a5 ← (pure args_266)
                                                                      let a6 ← (pure tailPosition)
                                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let condv284 ← ((do
                                    let andx254 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                    let andp255 ← Clj.asBool andx254
                                    if andp255 then
                                      (do
                                        let andy256 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let andq257 ← Clj.asBool andy256
                                        pure (Value.bool andq257))
                                    else pure (Value.bool false)))
                                  let condb285 ← Clj.asBool condv284
                                  if condb285 then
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
                                            let mut s_286 := (← (do
                                              let a0 ← (pure arglists)
                                              Clj.seqV a0))
                                            do
                                              let mut done4 := false
                                              while !done4 do
                                                do
                                                  let condv292 ← (do
                                                    let a0 ← (pure s_286)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb293 ← Clj.asBool condv292
                                                  if condb293 then
                                                    do
                                                      let mut args_287 := (← (do
                                                        let r ← (pure s_286)
                                                        Clj.firstV r))
                                                      do
                                                        let condv288 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_287)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure arity)
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb289 ← Clj.asBool condv288
                                                        if condb289 then
                                                          do
                                                            let primc ← (pure Value.nil)
                                                            do
                                                              let condv290 ← (do
                                                                let a0 ← (pure primc)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb291 ← Clj.asBool condv290
                                                              if condb291 then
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
                                                            s_286 := (← (do
                                                              let r ← (pure s_286)
                                                              Clj.nextV r))
                                                            pure ()
                                                  else
                                                    done4 := true
                                            do
                                              let condv282 ← ((do
                                                let andx262 ← ((do
                                                let andx258 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let andp259 ← Clj.asBool andx258
                                                if andp259 then
                                                  (do
                                                    let andy260 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andq261 ← Clj.asBool andy260
                                                    pure (Value.bool andq261))
                                                else pure (Value.bool false)))
                                                let andp263 ← Clj.asBool andx262
                                                if andp263 then
                                                  (do
                                                    let andy264 ← (pure (Value.bool false))
                                                    let andq265 ← Clj.asBool andy264
                                                    pure (Value.bool andq265))
                                                else pure (Value.bool false)))
                                              let condb283 ← Clj.asBool condv282
                                              if condb283 then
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
                                                  let mut args_266 := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s_267 := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done3 := false
                                                      while !done3 do
                                                        do
                                                          let condv268 ← (do
                                                            let a0 ← (pure s_267)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condb269 ← Clj.asBool condv268
                                                          if condb269 then
                                                            do
                                                              args_266 := (← (do
                                                                let r ← (pure args_266)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s_267)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s_267 := (← (do
                                                                  let r ← (pure s_267)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done3 := true
                                                    do
                                                      let condv278 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let condb279 ← Clj.asBool condv278
                                                      if condb279 then
                                                        do
                                                          let condv280 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_266)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let condb281 ← Clj.asBool condv280
                                                          if condb281 then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let condv270 ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let condb271 ← Clj.asBool condv270
                                                          if condb271 then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let condv276 ← ((do
                                                                  let andx272 ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andp273 ← Clj.asBool andx272
                                                                  if andp273 then
                                                                    (do
                                                                      let andy274 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_266)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let andq275 ← Clj.asBool andy274
                                                                      pure (Value.bool andq275))
                                                                  else pure (Value.bool false)))
                                                                let condb277 ← Clj.asBool condv276
                                                                if condb277 then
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
                                                                    let a6 ← (pure args_266)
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
                                                              let a5 ← (pure args_266)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let condv282 ← ((do
                                        let andx262 ← ((do
                                        let andx258 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let andp259 ← Clj.asBool andx258
                                        if andp259 then
                                          (do
                                            let andy260 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andq261 ← Clj.asBool andy260
                                            pure (Value.bool andq261))
                                        else pure (Value.bool false)))
                                        let andp263 ← Clj.asBool andx262
                                        if andp263 then
                                          (do
                                            let andy264 ← (pure (Value.bool false))
                                            let andq265 ← Clj.asBool andy264
                                            pure (Value.bool andq265))
                                        else pure (Value.bool false)))
                                      let condb283 ← Clj.asBool condv282
                                      if condb283 then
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
                                          let mut args_266 := (← (pure (Value.vec [])))
                                          do
                                            let mut s_267 := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done3 := false
                                              while !done3 do
                                                do
                                                  let condv268 ← (do
                                                    let a0 ← (pure s_267)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb269 ← Clj.asBool condv268
                                                  if condb269 then
                                                    do
                                                      args_266 := (← (do
                                                        let r ← (pure args_266)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s_267)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s_267 := (← (do
                                                          let r ← (pure s_267)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done3 := true
                                            do
                                              let condv278 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let condb279 ← Clj.asBool condv278
                                              if condb279 then
                                                do
                                                  let condv280 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_266)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb281 ← Clj.asBool condv280
                                                  if condb281 then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let condv270 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let condb271 ← Clj.asBool condv270
                                                  if condb271 then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let condv276 ← ((do
                                                          let andx272 ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andp273 ← Clj.asBool andx272
                                                          if andp273 then
                                                            (do
                                                              let andy274 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_266)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq275 ← Clj.asBool andy274
                                                              pure (Value.bool andq275))
                                                          else pure (Value.bool false)))
                                                        let condb277 ← Clj.asBool condv276
                                                        if condb277 then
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
                                                            let a6 ← (pure args_266)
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
                                                      let a5 ← (pure args_266)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let condv284 ← ((do
                              let andx254 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                              let andp255 ← Clj.asBool andx254
                              if andp255 then
                                (do
                                  let andy256 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let andq257 ← Clj.asBool andy256
                                  pure (Value.bool andq257))
                              else pure (Value.bool false)))
                            let condb285 ← Clj.asBool condv284
                            if condb285 then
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
                                      let mut s_286 := (← (do
                                        let a0 ← (pure arglists)
                                        Clj.seqV a0))
                                      do
                                        let mut done4 := false
                                        while !done4 do
                                          do
                                            let condv292 ← (do
                                              let a0 ← (pure s_286)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb293 ← Clj.asBool condv292
                                            if condb293 then
                                              do
                                                let mut args_287 := (← (do
                                                  let r ← (pure s_286)
                                                  Clj.firstV r))
                                                do
                                                  let condv288 ← (do
                                                    let a0 ← (do
                                                      let r ← (pure args_287)
                                                      Clj.javaCountV r)
                                                    let a1 ← (pure arity)
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb289 ← Clj.asBool condv288
                                                  if condb289 then
                                                    do
                                                      let primc ← (pure Value.nil)
                                                      do
                                                        let condv290 ← (do
                                                          let a0 ← (pure primc)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb291 ← Clj.asBool condv290
                                                        if condb291 then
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
                                                      s_286 := (← (do
                                                        let r ← (pure s_286)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              done4 := true
                                      do
                                        let condv282 ← ((do
                                          let andx262 ← ((do
                                          let andx258 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let andp259 ← Clj.asBool andx258
                                          if andp259 then
                                            (do
                                              let andy260 ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq261 ← Clj.asBool andy260
                                              pure (Value.bool andq261))
                                          else pure (Value.bool false)))
                                          let andp263 ← Clj.asBool andx262
                                          if andp263 then
                                            (do
                                              let andy264 ← (pure (Value.bool false))
                                              let andq265 ← Clj.asBool andy264
                                              pure (Value.bool andq265))
                                          else pure (Value.bool false)))
                                        let condb283 ← Clj.asBool condv282
                                        if condb283 then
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
                                            let mut args_266 := (← (pure (Value.vec [])))
                                            do
                                              let mut s_267 := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done3 := false
                                                while !done3 do
                                                  do
                                                    let condv268 ← (do
                                                      let a0 ← (pure s_267)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb269 ← Clj.asBool condv268
                                                    if condb269 then
                                                      do
                                                        args_266 := (← (do
                                                          let r ← (pure args_266)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s_267)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s_267 := (← (do
                                                            let r ← (pure s_267)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done3 := true
                                              do
                                                let condv278 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let condb279 ← Clj.asBool condv278
                                                if condb279 then
                                                  do
                                                    let condv280 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_266)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let condb281 ← Clj.asBool condv280
                                                    if condb281 then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let condv270 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let condb271 ← Clj.asBool condv270
                                                    if condb271 then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let condv276 ← ((do
                                                            let andx272 ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andp273 ← Clj.asBool andx272
                                                            if andp273 then
                                                              (do
                                                                let andy274 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_266)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andq275 ← Clj.asBool andy274
                                                                pure (Value.bool andq275))
                                                            else pure (Value.bool false)))
                                                          let condb277 ← Clj.asBool condv276
                                                          if condb277 then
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
                                                              let a6 ← (pure args_266)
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
                                                        let a5 ← (pure args_266)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let condv282 ← ((do
                                  let andx262 ← ((do
                                  let andx258 ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                  pure (Value.bool b))
                                  let andp259 ← Clj.asBool andx258
                                  if andp259 then
                                    (do
                                      let andy260 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure form)
                                    Clj.javaCountV a0)
                                  let a1 ← (pure (Value.long 2))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                      let andq261 ← Clj.asBool andy260
                                      pure (Value.bool andq261))
                                  else pure (Value.bool false)))
                                  let andp263 ← Clj.asBool andx262
                                  if andp263 then
                                    (do
                                      let andy264 ← (pure (Value.bool false))
                                      let andq265 ← Clj.asBool andy264
                                      pure (Value.bool andq265))
                                  else pure (Value.bool false)))
                                let condb283 ← Clj.asBool condv282
                                if condb283 then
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
                                    let mut args_266 := (← (pure (Value.vec [])))
                                    do
                                      let mut s_267 := (← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.seqV a0))
                                      do
                                        let mut done3 := false
                                        while !done3 do
                                          do
                                            let condv268 ← (do
                                              let a0 ← (pure s_267)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb269 ← Clj.asBool condv268
                                            if condb269 then
                                              do
                                                args_266 := (← (do
                                                  let r ← (pure args_266)
                                                  let a0 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let r ← (pure s_267)
                                                      Clj.firstV r)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.conjV r a0))
                                                do
                                                  s_267 := (← (do
                                                    let r ← (pure s_267)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
                                              done3 := true
                                      do
                                        let condv278 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                          pure (Value.bool b))
                                        let condb279 ← Clj.asBool condv278
                                        if condb279 then
                                          do
                                            let condv280 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_266)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb281 ← Clj.asBool condv280
                                            if condb281 then
                                              pure fexpr
                                            else
                                              Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv270 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                              pure (Value.bool b))
                                            let condb271 ← Clj.asBool condv270
                                            if condb271 then
                                              do
                                                let qmexpr ← (pure fexpr)
                                                do
                                                  let condv276 ← ((do
                                                    let andx272 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure qmexpr)
                                                      Clj.jfield o "kind")
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andp273 ← Clj.asBool andx272
                                                    if andp273 then
                                                      (do
                                                        let andy274 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_266)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let andq275 ← Clj.asBool andy274
                                                        pure (Value.bool andq275))
                                                    else pure (Value.bool false)))
                                                  let condb277 ← Clj.asBool condv276
                                                  if condb277 then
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
                                                      let a6 ← (pure args_266)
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
                                                let a5 ← (pure args_266)
                                                let a6 ← (pure tailPosition)
                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
              else
                do
                  let condv294 ← ((do
                    let andx250 ← ((do
                    let andx246 ← (do
                    let a0 ← (pure (Value.bool false))
                    let b ← Clj.asBool a0
                    pure (Value.bool b))
                    let andp247 ← Clj.asBool andx246
                    if andp247 then
                      (do
                        let andy248 ← (do
                    let x ← (pure fexpr)
                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                    pure (Value.bool b))
                        let andq249 ← Clj.asBool andy248
                        pure (Value.bool andq249))
                    else pure (Value.bool false)))
                    let andp251 ← Clj.asBool andx250
                    if andp251 then
                      (do
                        let andy252 ← (do
                    let a0 ← (pure context)
                    let a1 ← (pure (Value.kw "EVAL"))
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let andq253 ← Clj.asBool andy252
                        pure (Value.bool andq253))
                    else pure (Value.bool false)))
                  let condb295 ← Clj.asBool condv294
                  if condb295 then
                    do
                      let v ← (do
                        let o ← (pure fexpr)
                        Clj.jfield o "var")
                      do
                        let condv300 ← ((do
                          let andx296 ← (do
                          let x ← (do
                            let r ← (pure v)
                            call r "isDynamic" [])
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                          let andp297 ← Clj.asBool andx296
                          if andp297 then
                            (do
                              let andy298 ← (do
                          let x ← (do
                            let a0 ← (do
                              let a0 ← (do
                                let r ← (pure v)
                                pure Value.nil)
                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/redefKey")
                              let a2 ← (pure (Value.bool false))
                              Clj.externalV "unmodeled static: clojure.lang.RT/get")
                            let b ← Clj.asBool a0
                            pure (Value.bool b))
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                              let andq299 ← Clj.asBool andy298
                              pure (Value.bool andq299))
                          else pure (Value.bool false)))
                        let condb301 ← Clj.asBool condv300
                        if condb301 then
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
                                          let condx304 ← (do
                                          let a0 ← (pure formtag)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let condp305 ← Clj.asBool condx304
                                          if condp305 then
                                            pure formtag
                                          else
                                            (do
                                              let condx302 ← (do
                                              let a0 ← (pure sigtag)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condp303 ← Clj.asBool condx302
                                              if condp303 then
                                                pure sigtag
                                              else
                                                pure vtag)))
                                        let a3 ← (pure tailPosition)
                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                      do
                                        let condv306 ← (do
                                          let a0 ← (pure ret)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb307 ← Clj.asBool condv306
                                        if condb307 then
                                          pure ret
                                        else
                                          do
                                            let condv284 ← ((do
                                              let andx254 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                              pure (Value.bool b))
                                              let andp255 ← Clj.asBool andx254
                                              if andp255 then
                                                (do
                                                  let andy256 ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (pure (Value.kw "EVAL"))
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let andq257 ← Clj.asBool andy256
                                                  pure (Value.bool andq257))
                                              else pure (Value.bool false)))
                                            let condb285 ← Clj.asBool condv284
                                            if condb285 then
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
                                                      let mut s_286 := (← (do
                                                        let a0 ← (pure arglists)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done4 := false
                                                        while !done4 do
                                                          do
                                                            let condv292 ← (do
                                                              let a0 ← (pure s_286)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb293 ← Clj.asBool condv292
                                                            if condb293 then
                                                              do
                                                                let mut args_287 := (← (do
                                                                  let r ← (pure s_286)
                                                                  Clj.firstV r))
                                                                do
                                                                  let condv288 ← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure args_287)
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure arity)
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let condb289 ← Clj.asBool condv288
                                                                  if condb289 then
                                                                    do
                                                                      let primc ← (pure Value.nil)
                                                                      do
                                                                        let condv290 ← (do
                                                                          let a0 ← (pure primc)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb291 ← Clj.asBool condv290
                                                                        if condb291 then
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
                                                                      s_286 := (← (do
                                                                        let r ← (pure s_286)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                            else
                                                              done4 := true
                                                      do
                                                        let condv282 ← ((do
                                                          let andx262 ← ((do
                                                          let andx258 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                          pure (Value.bool b))
                                                          let andp259 ← Clj.asBool andx258
                                                          if andp259 then
                                                            (do
                                                              let andy260 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure form)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 2))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq261 ← Clj.asBool andy260
                                                              pure (Value.bool andq261))
                                                          else pure (Value.bool false)))
                                                          let andp263 ← Clj.asBool andx262
                                                          if andp263 then
                                                            (do
                                                              let andy264 ← (pure (Value.bool false))
                                                              let andq265 ← Clj.asBool andy264
                                                              pure (Value.bool andq265))
                                                          else pure (Value.bool false)))
                                                        let condb283 ← Clj.asBool condv282
                                                        if condb283 then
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
                                                            let mut args_266 := (← (pure (Value.vec [])))
                                                            do
                                                              let mut s_267 := (← (do
                                                                let a0 ← (do
                                                                  let r ← (pure form)
                                                                  Clj.nextV r)
                                                                Clj.seqV a0))
                                                              do
                                                                let mut done3 := false
                                                                while !done3 do
                                                                  do
                                                                    let condv268 ← (do
                                                                      let a0 ← (pure s_267)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb269 ← Clj.asBool condv268
                                                                    if condb269 then
                                                                      do
                                                                        args_266 := (← (do
                                                                          let r ← (pure args_266)
                                                                          let a0 ← (do
                                                                            let a0 ← (pure context)
                                                                            let a1 ← (do
                                                                              let r ← (pure s_267)
                                                                              Clj.firstV r)
                                                                            Compiler_analyze_2 call [a0, a1])
                                                                          Clj.conjV r a0))
                                                                        do
                                                                          s_267 := (← (do
                                                                            let r ← (pure s_267)
                                                                            Clj.nextV r))
                                                                          pure ()
                                                                    else
                                                                      done3 := true
                                                              do
                                                                let condv278 ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                  pure (Value.bool b))
                                                                let condb279 ← Clj.asBool condv278
                                                                if condb279 then
                                                                  do
                                                                    let condv280 ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args_266)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let condb281 ← Clj.asBool condv280
                                                                    if condb281 then
                                                                      pure fexpr
                                                                    else
                                                                      Clj.externalV "Java throw at line None"
                                                                else
                                                                  do
                                                                    let condv270 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                      pure (Value.bool b))
                                                                    let condb271 ← Clj.asBool condv270
                                                                    if condb271 then
                                                                      do
                                                                        let qmexpr ← (pure fexpr)
                                                                        do
                                                                          let condv276 ← ((do
                                                                            let andx272 ← (do
                                                                            let a0 ← (do
                                                                              let o ← (pure qmexpr)
                                                                              Clj.jfield o "kind")
                                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let andp273 ← Clj.asBool andx272
                                                                            if andp273 then
                                                                              (do
                                                                                let andy274 ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args_266)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let andq275 ← Clj.asBool andy274
                                                                                pure (Value.bool andq275))
                                                                            else pure (Value.bool false)))
                                                                          let condb277 ← Clj.asBool condv276
                                                                          if condb277 then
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
                                                                              let a6 ← (pure args_266)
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
                                                                        let a5 ← (pure args_266)
                                                                        let a6 ← (pure tailPosition)
                                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                            else
                                              do
                                                let condv282 ← ((do
                                                  let andx262 ← ((do
                                                  let andx258 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                  pure (Value.bool b))
                                                  let andp259 ← Clj.asBool andx258
                                                  if andp259 then
                                                    (do
                                                      let andy260 ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure form)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 2))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let andq261 ← Clj.asBool andy260
                                                      pure (Value.bool andq261))
                                                  else pure (Value.bool false)))
                                                  let andp263 ← Clj.asBool andx262
                                                  if andp263 then
                                                    (do
                                                      let andy264 ← (pure (Value.bool false))
                                                      let andq265 ← Clj.asBool andy264
                                                      pure (Value.bool andq265))
                                                  else pure (Value.bool false)))
                                                let condb283 ← Clj.asBool condv282
                                                if condb283 then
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
                                                    let mut args_266 := (← (pure (Value.vec [])))
                                                    do
                                                      let mut s_267 := (← (do
                                                        let a0 ← (do
                                                          let r ← (pure form)
                                                          Clj.nextV r)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done3 := false
                                                        while !done3 do
                                                          do
                                                            let condv268 ← (do
                                                              let a0 ← (pure s_267)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb269 ← Clj.asBool condv268
                                                            if condb269 then
                                                              do
                                                                args_266 := (← (do
                                                                  let r ← (pure args_266)
                                                                  let a0 ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (do
                                                                      let r ← (pure s_267)
                                                                      Clj.firstV r)
                                                                    Compiler_analyze_2 call [a0, a1])
                                                                  Clj.conjV r a0))
                                                                do
                                                                  s_267 := (← (do
                                                                    let r ← (pure s_267)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                            else
                                                              done3 := true
                                                      do
                                                        let condv278 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                          pure (Value.bool b))
                                                        let condb279 ← Clj.asBool condv278
                                                        if condb279 then
                                                          do
                                                            let condv280 ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args_266)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let condb281 ← Clj.asBool condv280
                                                            if condb281 then
                                                              pure fexpr
                                                            else
                                                              Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let condv270 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                              pure (Value.bool b))
                                                            let condb271 ← Clj.asBool condv270
                                                            if condb271 then
                                                              do
                                                                let qmexpr ← (pure fexpr)
                                                                do
                                                                  let condv276 ← ((do
                                                                    let andx272 ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure qmexpr)
                                                                      Clj.jfield o "kind")
                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andp273 ← Clj.asBool andx272
                                                                    if andp273 then
                                                                      (do
                                                                        let andy274 ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args_266)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andq275 ← Clj.asBool andy274
                                                                        pure (Value.bool andq275))
                                                                    else pure (Value.bool false)))
                                                                  let condb277 ← Clj.asBool condv276
                                                                  if condb277 then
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
                                                                      let a6 ← (pure args_266)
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
                                                                let a5 ← (pure args_266)
                                                                let a6 ← (pure tailPosition)
                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let condv284 ← ((do
                              let andx254 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                              let andp255 ← Clj.asBool andx254
                              if andp255 then
                                (do
                                  let andy256 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let andq257 ← Clj.asBool andy256
                                  pure (Value.bool andq257))
                              else pure (Value.bool false)))
                            let condb285 ← Clj.asBool condv284
                            if condb285 then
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
                                      let mut s_286 := (← (do
                                        let a0 ← (pure arglists)
                                        Clj.seqV a0))
                                      do
                                        let mut done4 := false
                                        while !done4 do
                                          do
                                            let condv292 ← (do
                                              let a0 ← (pure s_286)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb293 ← Clj.asBool condv292
                                            if condb293 then
                                              do
                                                let mut args_287 := (← (do
                                                  let r ← (pure s_286)
                                                  Clj.firstV r))
                                                do
                                                  let condv288 ← (do
                                                    let a0 ← (do
                                                      let r ← (pure args_287)
                                                      Clj.javaCountV r)
                                                    let a1 ← (pure arity)
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb289 ← Clj.asBool condv288
                                                  if condb289 then
                                                    do
                                                      let primc ← (pure Value.nil)
                                                      do
                                                        let condv290 ← (do
                                                          let a0 ← (pure primc)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb291 ← Clj.asBool condv290
                                                        if condb291 then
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
                                                      s_286 := (← (do
                                                        let r ← (pure s_286)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              done4 := true
                                      do
                                        let condv282 ← ((do
                                          let andx262 ← ((do
                                          let andx258 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let andp259 ← Clj.asBool andx258
                                          if andp259 then
                                            (do
                                              let andy260 ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq261 ← Clj.asBool andy260
                                              pure (Value.bool andq261))
                                          else pure (Value.bool false)))
                                          let andp263 ← Clj.asBool andx262
                                          if andp263 then
                                            (do
                                              let andy264 ← (pure (Value.bool false))
                                              let andq265 ← Clj.asBool andy264
                                              pure (Value.bool andq265))
                                          else pure (Value.bool false)))
                                        let condb283 ← Clj.asBool condv282
                                        if condb283 then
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
                                            let mut args_266 := (← (pure (Value.vec [])))
                                            do
                                              let mut s_267 := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done3 := false
                                                while !done3 do
                                                  do
                                                    let condv268 ← (do
                                                      let a0 ← (pure s_267)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb269 ← Clj.asBool condv268
                                                    if condb269 then
                                                      do
                                                        args_266 := (← (do
                                                          let r ← (pure args_266)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s_267)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s_267 := (← (do
                                                            let r ← (pure s_267)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done3 := true
                                              do
                                                let condv278 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let condb279 ← Clj.asBool condv278
                                                if condb279 then
                                                  do
                                                    let condv280 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_266)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let condb281 ← Clj.asBool condv280
                                                    if condb281 then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let condv270 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let condb271 ← Clj.asBool condv270
                                                    if condb271 then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let condv276 ← ((do
                                                            let andx272 ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andp273 ← Clj.asBool andx272
                                                            if andp273 then
                                                              (do
                                                                let andy274 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_266)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andq275 ← Clj.asBool andy274
                                                                pure (Value.bool andq275))
                                                            else pure (Value.bool false)))
                                                          let condb277 ← Clj.asBool condv276
                                                          if condb277 then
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
                                                              let a6 ← (pure args_266)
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
                                                        let a5 ← (pure args_266)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let condv282 ← ((do
                                  let andx262 ← ((do
                                  let andx258 ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                  pure (Value.bool b))
                                  let andp259 ← Clj.asBool andx258
                                  if andp259 then
                                    (do
                                      let andy260 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure form)
                                    Clj.javaCountV a0)
                                  let a1 ← (pure (Value.long 2))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                      let andq261 ← Clj.asBool andy260
                                      pure (Value.bool andq261))
                                  else pure (Value.bool false)))
                                  let andp263 ← Clj.asBool andx262
                                  if andp263 then
                                    (do
                                      let andy264 ← (pure (Value.bool false))
                                      let andq265 ← Clj.asBool andy264
                                      pure (Value.bool andq265))
                                  else pure (Value.bool false)))
                                let condb283 ← Clj.asBool condv282
                                if condb283 then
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
                                    let mut args_266 := (← (pure (Value.vec [])))
                                    do
                                      let mut s_267 := (← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.seqV a0))
                                      do
                                        let mut done3 := false
                                        while !done3 do
                                          do
                                            let condv268 ← (do
                                              let a0 ← (pure s_267)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb269 ← Clj.asBool condv268
                                            if condb269 then
                                              do
                                                args_266 := (← (do
                                                  let r ← (pure args_266)
                                                  let a0 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let r ← (pure s_267)
                                                      Clj.firstV r)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.conjV r a0))
                                                do
                                                  s_267 := (← (do
                                                    let r ← (pure s_267)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
                                              done3 := true
                                      do
                                        let condv278 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                          pure (Value.bool b))
                                        let condb279 ← Clj.asBool condv278
                                        if condb279 then
                                          do
                                            let condv280 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_266)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb281 ← Clj.asBool condv280
                                            if condb281 then
                                              pure fexpr
                                            else
                                              Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv270 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                              pure (Value.bool b))
                                            let condb271 ← Clj.asBool condv270
                                            if condb271 then
                                              do
                                                let qmexpr ← (pure fexpr)
                                                do
                                                  let condv276 ← ((do
                                                    let andx272 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure qmexpr)
                                                      Clj.jfield o "kind")
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andp273 ← Clj.asBool andx272
                                                    if andp273 then
                                                      (do
                                                        let andy274 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_266)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let andq275 ← Clj.asBool andy274
                                                        pure (Value.bool andq275))
                                                    else pure (Value.bool false)))
                                                  let condb277 ← Clj.asBool condv276
                                                  if condb277 then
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
                                                      let a6 ← (pure args_266)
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
                                                let a5 ← (pure args_266)
                                                let a6 ← (pure tailPosition)
                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                  else
                    do
                      let condv284 ← ((do
                        let andx254 ← (do
                        let x ← (pure fexpr)
                        let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                        pure (Value.bool b))
                        let andp255 ← Clj.asBool andx254
                        if andp255 then
                          (do
                            let andy256 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let andq257 ← Clj.asBool andy256
                            pure (Value.bool andq257))
                        else pure (Value.bool false)))
                      let condb285 ← Clj.asBool condv284
                      if condb285 then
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
                                let mut s_286 := (← (do
                                  let a0 ← (pure arglists)
                                  Clj.seqV a0))
                                do
                                  let mut done4 := false
                                  while !done4 do
                                    do
                                      let condv292 ← (do
                                        let a0 ← (pure s_286)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb293 ← Clj.asBool condv292
                                      if condb293 then
                                        do
                                          let mut args_287 := (← (do
                                            let r ← (pure s_286)
                                            Clj.firstV r))
                                          do
                                            let condv288 ← (do
                                              let a0 ← (do
                                                let r ← (pure args_287)
                                                Clj.javaCountV r)
                                              let a1 ← (pure arity)
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb289 ← Clj.asBool condv288
                                            if condb289 then
                                              do
                                                let primc ← (pure Value.nil)
                                                do
                                                  let condv290 ← (do
                                                    let a0 ← (pure primc)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb291 ← Clj.asBool condv290
                                                  if condb291 then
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
                                                s_286 := (← (do
                                                  let r ← (pure s_286)
                                                  Clj.nextV r))
                                                pure ()
                                      else
                                        done4 := true
                                do
                                  let condv282 ← ((do
                                    let andx262 ← ((do
                                    let andx258 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                    pure (Value.bool b))
                                    let andp259 ← Clj.asBool andx258
                                    if andp259 then
                                      (do
                                        let andy260 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure form)
                                      Clj.javaCountV a0)
                                    let a1 ← (pure (Value.long 2))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let andq261 ← Clj.asBool andy260
                                        pure (Value.bool andq261))
                                    else pure (Value.bool false)))
                                    let andp263 ← Clj.asBool andx262
                                    if andp263 then
                                      (do
                                        let andy264 ← (pure (Value.bool false))
                                        let andq265 ← Clj.asBool andy264
                                        pure (Value.bool andq265))
                                    else pure (Value.bool false)))
                                  let condb283 ← Clj.asBool condv282
                                  if condb283 then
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
                                      let mut args_266 := (← (pure (Value.vec [])))
                                      do
                                        let mut s_267 := (← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.nextV r)
                                          Clj.seqV a0))
                                        do
                                          let mut done3 := false
                                          while !done3 do
                                            do
                                              let condv268 ← (do
                                                let a0 ← (pure s_267)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb269 ← Clj.asBool condv268
                                              if condb269 then
                                                do
                                                  args_266 := (← (do
                                                    let r ← (pure args_266)
                                                    let a0 ← (do
                                                      let a0 ← (pure context)
                                                      let a1 ← (do
                                                        let r ← (pure s_267)
                                                        Clj.firstV r)
                                                      Compiler_analyze_2 call [a0, a1])
                                                    Clj.conjV r a0))
                                                  do
                                                    s_267 := (← (do
                                                      let r ← (pure s_267)
                                                      Clj.nextV r))
                                                    pure ()
                                              else
                                                done3 := true
                                        do
                                          let condv278 ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                            pure (Value.bool b))
                                          let condb279 ← Clj.asBool condv278
                                          if condb279 then
                                            do
                                              let condv280 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure args_266)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 0))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let condb281 ← Clj.asBool condv280
                                              if condb281 then
                                                pure fexpr
                                              else
                                                Clj.externalV "Java throw at line None"
                                          else
                                            do
                                              let condv270 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                pure (Value.bool b))
                                              let condb271 ← Clj.asBool condv270
                                              if condb271 then
                                                do
                                                  let qmexpr ← (pure fexpr)
                                                  do
                                                    let condv276 ← ((do
                                                      let andx272 ← (do
                                                      let a0 ← (do
                                                        let o ← (pure qmexpr)
                                                        Clj.jfield o "kind")
                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let andp273 ← Clj.asBool andx272
                                                      if andp273 then
                                                        (do
                                                          let andy274 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_266)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andq275 ← Clj.asBool andy274
                                                          pure (Value.bool andq275))
                                                      else pure (Value.bool false)))
                                                    let condb277 ← Clj.asBool condv276
                                                    if condb277 then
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
                                                        let a6 ← (pure args_266)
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
                                                  let a5 ← (pure args_266)
                                                  let a6 ← (pure tailPosition)
                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                      else
                        do
                          let condv282 ← ((do
                            let andx262 ← ((do
                            let andx258 ← (do
                            let x ← (pure fexpr)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                            pure (Value.bool b))
                            let andp259 ← Clj.asBool andx258
                            if andp259 then
                              (do
                                let andy260 ← (do
                            let a0 ← (do
                              let a0 ← (pure form)
                              Clj.javaCountV a0)
                            let a1 ← (pure (Value.long 2))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                                let andq261 ← Clj.asBool andy260
                                pure (Value.bool andq261))
                            else pure (Value.bool false)))
                            let andp263 ← Clj.asBool andx262
                            if andp263 then
                              (do
                                let andy264 ← (pure (Value.bool false))
                                let andq265 ← Clj.asBool andy264
                                pure (Value.bool andq265))
                            else pure (Value.bool false)))
                          let condb283 ← Clj.asBool condv282
                          if condb283 then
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
                              let mut args_266 := (← (pure (Value.vec [])))
                              do
                                let mut s_267 := (← (do
                                  let a0 ← (do
                                    let r ← (pure form)
                                    Clj.nextV r)
                                  Clj.seqV a0))
                                do
                                  let mut done3 := false
                                  while !done3 do
                                    do
                                      let condv268 ← (do
                                        let a0 ← (pure s_267)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb269 ← Clj.asBool condv268
                                      if condb269 then
                                        do
                                          args_266 := (← (do
                                            let r ← (pure args_266)
                                            let a0 ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (do
                                                let r ← (pure s_267)
                                                Clj.firstV r)
                                              Compiler_analyze_2 call [a0, a1])
                                            Clj.conjV r a0))
                                          do
                                            s_267 := (← (do
                                              let r ← (pure s_267)
                                              Clj.nextV r))
                                            pure ()
                                      else
                                        done3 := true
                                do
                                  let condv278 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                    pure (Value.bool b))
                                  let condb279 ← Clj.asBool condv278
                                  if condb279 then
                                    do
                                      let condv280 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure args_266)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 0))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                      let condb281 ← Clj.asBool condv280
                                      if condb281 then
                                        pure fexpr
                                      else
                                        Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let condv270 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                        pure (Value.bool b))
                                      let condb271 ← Clj.asBool condv270
                                      if condb271 then
                                        do
                                          let qmexpr ← (pure fexpr)
                                          do
                                            let condv276 ← ((do
                                              let andx272 ← (do
                                              let a0 ← (do
                                                let o ← (pure qmexpr)
                                                Clj.jfield o "kind")
                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andp273 ← Clj.asBool andx272
                                              if andp273 then
                                                (do
                                                  let andy274 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_266)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let andq275 ← Clj.asBool andy274
                                                  pure (Value.bool andq275))
                                              else pure (Value.bool false)))
                                            let condb277 ← Clj.asBool condv276
                                            if condb277 then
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
                                                let a6 ← (pure args_266)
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
                                          let a5 ← (pure args_266)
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
                  let condv314 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (Clj.jfield this "args")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb315 ← Clj.asBool condv314
                  if condb315 then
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
            let condv2512 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "LETFN_EXPRESSION"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb2513 ← Clj.asBool condv2512
            if condb2513 then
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
                        let condv3615 ← (do
                          let a0 ← (do
                            let r ← (do
                              let r ← (pure form)
                              Clj.firstV r)
                            pure Value.nil)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb3616 ← Clj.asBool condv3615
                        if condb3616 then
                          do
                            do
                              let v ← (do
                                let a0 ← (do
                                  let a0 ← (pure Value.nil)
                                  let a1 ← (pure (Value.kw "kw"))
                                  Clj.getV a0 a1)
                                let b ← Clj.asBool a0
                                pure (Value.bool b))
                              fn := (← (Clj.jset fn "onceOnly" v))
                            pure ()
                        else
                          pure ()
                        do
                          let basename ← (do
                            let a0 ← ((do
                              let condx3617 ← (do
                              let a0 ← (pure enclosingMethod)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let condp3618 ← Clj.asBool condx3617
                              if condp3618 then
                                do
                                  let o ← (do
                                    let o ← (pure enclosingMethod)
                                    Clj.jfield o "objx")
                                  Clj.jfield o "name"
                              else
                                do
                                  let a0 ← (do
                                    let r ← (do
                                      let o ← (pure (Value.jobj "clojure.lang.Namespace" [("name", Value.jobj "clojure.lang.Symbol" [("name", Value.str "user"), ("ns", Value.nil)])]))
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
                            let mut nm_3619 := (← (pure Value.nil))
                            do
                              let condv4166 ← (do
                                let x ← (do
                                  let a0 ← (pure form)
                                  Clj.secondV a0)
                                let b ← Clj.isInstance x "clojure.lang.Symbol"
                                pure (Value.bool b))
                              let condb4167 ← Clj.asBool condv4166
                              if condb4167 then
                                do
                                  nm_3619 := (← (do
                                    let a0 ← (pure form)
                                    Clj.secondV a0))
                                  do
                                    name := (← (do
                                      let a0 ← (do
                                        let a0 ← (do
                                          let r ← (pure nm_3619)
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
                                  let condv4168 ← (do
                                    let a0 ← (pure name)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                  let condb4169 ← Clj.asBool condv4168
                                  if condb4169 then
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
                                      let condv4170 ← (do
                                        let a0 ← (pure enclosingMethod)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb4171 ← Clj.asBool condv4170
                                      if condb4171 then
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
                                            name := (← (Clj.intAdd name v))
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
                                            let condv4444 ← (do
                                              let a0 ← (pure nm_3619)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb4445 ← Clj.asBool condv4444
                                            if condb4445 then
                                              do
                                                do
                                                  let v ← (do
                                                    let r ← (pure nm_3619)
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
                                              let condv4581 ← (do
                                                let x ← (do
                                                  let a0 ← (pure form)
                                                  Clj.secondV a0)
                                                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                pure (Value.bool b))
                                              let condb4582 ← Clj.asBool condv4581
                                              if condb4582 then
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
                                                    let mut methodArray_4583 := (← (do
                                                      let n ← (do
                                                        let a0 ← (pure (Value.long 20))
                                                        let a1 ← (pure (Value.long 1))
                                                        Clj.intAdd a0 a1)
                                                      let i ← Clj.asLong n
                                                      pure (Clj.jarrayNew i.toNat)))
                                                    do
                                                      let mut variadicMethod_4584 := (← (pure Value.nil))
                                                      do
                                                        let mut usesThis_4585 := (← (pure (Value.bool false)))
                                                        do
                                                          let mut s_4586 := (← (do
                                                            let a0 ← (pure form)
                                                            Clj.nextV a0))
                                                          do
                                                            let mut done218 := false
                                                            while !done218 do
                                                              do
                                                                let condv4605 ← (do
                                                                  let a0 ← (pure s_4586)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb4606 ← Clj.asBool condv4605
                                                                if condb4606 then
                                                                  do
                                                                    let f ← (do
                                                                      let a0 ← (pure fn)
                                                                      let a1 ← (do
                                                                        let a0 ← (pure s_4586)
                                                                        Clj.firstV a0)
                                                                      let a2 ← (pure rettag)
                                                                      FnMethod_parse call [a0, a1, a2])
                                                                    do
                                                                      let condv4595 ← (do
                                                                        let o ← (pure f)
                                                                        Clj.jfield o "usesThis")
                                                                      let condb4596 ← Clj.asBool condv4595
                                                                      if condb4596 then
                                                                        do
                                                                          usesThis_4585 := (← (pure (Value.bool true)))
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let condv4599 ← (do
                                                                          let r ← (pure f)
                                                                          let p ← Clj.jfield r "restParm"
                                                                          pure (Value.bool (!Clj.identicalV p Value.nil)))
                                                                        let condb4600 ← Clj.asBool condv4599
                                                                        if condb4600 then
                                                                          do
                                                                            let condv4601 ← (do
                                                                              let a0 ← (pure variadicMethod_4584)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb4602 ← Clj.asBool condv4601
                                                                            if condb4602 then
                                                                              do
                                                                                variadicMethod_4584 := (← (pure f))
                                                                                do
                                                                                  let condv4597 ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "prim")
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let condb4598 ← Clj.asBool condv4597
                                                                                  if condb4598 then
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
                                                                                    s_4586 := (← (do
                                                                                      let a0 ← (pure s_4586)
                                                                                      Clj.nextV a0))
                                                                                    pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                        else
                                                                          do
                                                                            let condv4603 ← (do
                                                                              let a0 ← (do
                                                                                let a ← (pure methodArray_4583)
                                                                                let i ← (do
                                                                                  let r ← (do
                                                                                    let o ← (pure f)
                                                                                    Clj.jfield o "reqParms")
                                                                                  Clj.javaCountV r)
                                                                                Clj.jarrayGet a i)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb4604 ← Clj.asBool condv4603
                                                                            if condb4604 then
                                                                              do
                                                                                methodArray_4583 := (← (do
                                                                                  let a ← (pure methodArray_4583)
                                                                                  let i ← (do
                                                                                    let r ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "reqParms")
                                                                                    Clj.javaCountV r)
                                                                                  let v ← (pure f)
                                                                                  Clj.jarraySet a i v))
                                                                                do
                                                                                  let condv4597 ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "prim")
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let condb4598 ← Clj.asBool condv4597
                                                                                  if condb4598 then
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
                                                                                    s_4586 := (← (do
                                                                                      let a0 ← (pure s_4586)
                                                                                      Clj.nextV a0))
                                                                                    pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  done218 := true
                                                          do
                                                            let condv4711 ← (do
                                                              let a0 ← (pure variadicMethod_4584)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb4712 ← Clj.asBool condv4711
                                                            if condb4712 then
                                                              do
                                                                let mut i_4713 := (← (do
                                                                  let a0 ← (do
                                                                    let r ← (do
                                                                      let o ← (pure variadicMethod_4584)
                                                                      Clj.jfield o "reqParms")
                                                                    Clj.javaCountV r)
                                                                  let a1 ← (pure (Value.long 1))
                                                                  Clj.intAdd a0 a1))
                                                                do
                                                                  let mut done224 := false
                                                                  while !done224 do
                                                                    do
                                                                      let condv4716 ← (do
                                                                        let a0 ← (pure i_4713)
                                                                        let a1 ← (pure (Value.long 20))
                                                                        Clj.lte a0 a1)
                                                                      let condb4717 ← Clj.asBool condv4716
                                                                      if condb4717 then
                                                                        do
                                                                          let condv4714 ← (do
                                                                            let a0 ← (do
                                                                              let a ← (pure methodArray_4583)
                                                                              let i ← (pure i_4713)
                                                                              Clj.jarrayGet a i)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let condb4715 ← Clj.asBool condv4714
                                                                          if condb4715 then
                                                                            do
                                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                                          else
                                                                            do
                                                                              i_4713 := (← (Clj.intAdd i_4713 (Value.long 1)))
                                                                              pure ()
                                                                      else
                                                                        done224 := true
                                                                do
                                                                  do
                                                                    let v ← ((do
                                                                      let andx4611 ← ((do
                                                                      let andx4607 ← (do
                                                                      let x ← (do
                                                                        let o ← (pure fn)
                                                                        Clj.jfield o "hasEnclosingMethod")
                                                                      let b ← Clj.asBool x
                                                                      pure (Value.bool (!b)))
                                                                      let andp4608 ← Clj.asBool andx4607
                                                                      if andp4608 then
                                                                        (do
                                                                          let andy4609 ← (do
                                                                      let a0 ← (do
                                                                        let r ← (do
                                                                          let o ← (pure fn)
                                                                          Clj.jfield o "closes")
                                                                        Clj.javaCountV r)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andq4610 ← Clj.asBool andy4609
                                                                          pure (Value.bool andq4610))
                                                                      else pure (Value.bool false)))
                                                                      let andp4612 ← Clj.asBool andx4611
                                                                      if andp4612 then
                                                                        (do
                                                                          let andy4613 ← (do
                                                                      let x ← (pure usesThis_4585)
                                                                      let b ← Clj.asBool x
                                                                      pure (Value.bool (!b)))
                                                                          let andq4614 ← Clj.asBool andy4613
                                                                          pure (Value.bool andq4614))
                                                                      else pure (Value.bool false)))
                                                                    fn := (← (Clj.jset fn "canBeDirect" v))
                                                                  do
                                                                    let mut methods_4615 := (← (pure Value.nil))
                                                                    do
                                                                      let mut i_4616 := (← (pure (Value.long 0)))
                                                                      do
                                                                        let mut done219 := false
                                                                        while !done219 do
                                                                          do
                                                                            let condv4619 ← (do
                                                                              let a0 ← (pure i_4616)
                                                                              let a1 ← (do
                                                                                let o ← (pure methodArray_4583)
                                                                                Clj.jarrayLength o)
                                                                              Clj.lt a0 a1)
                                                                            let condb4620 ← Clj.asBool condv4619
                                                                            if condb4620 then
                                                                              do
                                                                                let condv4617 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (pure methodArray_4583)
                                                                                    let i ← (pure i_4616)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let condb4618 ← Clj.asBool condv4617
                                                                                if condb4618 then
                                                                                  do
                                                                                    methods_4615 := (← (do
                                                                                      let a0 ← (pure methods_4615)
                                                                                      let a1 ← (do
                                                                                        let a ← (pure methodArray_4583)
                                                                                        let i ← (pure i_4616)
                                                                                        Clj.jarrayGet a i)
                                                                                      Clj.conjV a0 a1))
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                                                                do
                                                                                  i_4616 := (← (Clj.intAdd i_4616 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              done219 := true
                                                                      do
                                                                        let condv4665 ← (do
                                                                          let a0 ← (pure variadicMethod_4584)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb4666 ← Clj.asBool condv4665
                                                                        if condb4666 then
                                                                          do
                                                                            methods_4615 := (← (do
                                                                              let a0 ← (pure methods_4615)
                                                                              let a1 ← (pure variadicMethod_4584)
                                                                              Clj.conjV a0 a1))
                                                                            pure ()
                                                                        else
                                                                          pure ()
                                                                        do
                                                                          let condv4686 ← (do
                                                                            let o ← (pure fn)
                                                                            Clj.jfield o "canBeDirect")
                                                                          let condb4687 ← Clj.asBool condv4686
                                                                          if condb4687 then
                                                                            do
                                                                              do
                                                                                let srcv ← (pure methods_4615)
                                                                                let xs223 ← Clj.seqList srcv
                                                                                let mut idx223 := 0
                                                                                while idx223 < xs223.length do
                                                                                  do
                                                                                    let fm := xs223.getD idx223 Value.nil
                                                                                    do
                                                                                      let condv4688 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure fm)
                                                                                          Clj.jfield o "locals")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                      let condb4689 ← Clj.asBool condv4688
                                                                                      if condb4689 then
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
                                                                                                  let condv4690 ← (do
                                                                                                    let o ← (pure lb)
                                                                                                    Clj.jfield o "isArg")
                                                                                                  let condb4691 ← Clj.asBool condv4690
                                                                                                  if condb4691 then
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
                                                                              let v ← (pure methods_4615)
                                                                              fn := (← (Clj.jset fn "methods" v))
                                                                            do
                                                                              do
                                                                                let v ← (pure variadicMethod_4584)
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
                                                                                              let mut fmeta_4692 := (← (pure Value.nil))
                                                                                              do
                                                                                                let condv4701 ← (do
                                                                                                  let a0 ← (pure fmeta_4692)
                                                                                                  let a1 ← (pure Value.nil)
                                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                                let condb4702 ← Clj.asBool condv4701
                                                                                                if condb4702 then
                                                                                                  do
                                                                                                    fmeta_4692 := (← (do
                                                                                                      let r ← (do
                                                                                                        let r ← (do
                                                                                                          let r ← (do
                                                                                                            let r ← (pure fmeta_4692)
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
                                                                                                        let a0 ← (pure fmeta_4692)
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
                                                                                                        let condv4707 ← (do
                                                                                                          let o ← (pure fn)
                                                                                                          Clj.jfield o "hasMeta")
                                                                                                        let condb4708 ← Clj.asBool condv4707
                                                                                                        if condb4708 then
                                                                                                          do
                                                                                                            let a0 ← (pure fn)
                                                                                                            let a1 ← (do
                                                                                                              let a0 ← ((do
                                                                                                                let condx4709 ← (do
                                                                                                                let a0 ← (pure context)
                                                                                                                let a1 ← (pure (Value.kw "EVAL"))
                                                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                                let condp4710 ← Clj.asBool condx4709
                                                                                                                if condp4710 then
                                                                                                                  pure context
                                                                                                                else
                                                                                                                  pure (Value.kw "EXPRESSION")))
                                                                                                              let a1 ← (pure fmeta_4692)
                                                                                                              MapExpr_parse call [a0, a1])
                                                                                                            MetaExpr_new call [a0, a1]
                                                                                                        else
                                                                                                          pure fn
                                                            else
                                                              do
                                                                do
                                                                  let v ← ((do
                                                                    let andx4611 ← ((do
                                                                    let andx4607 ← (do
                                                                    let x ← (do
                                                                      let o ← (pure fn)
                                                                      Clj.jfield o "hasEnclosingMethod")
                                                                    let b ← Clj.asBool x
                                                                    pure (Value.bool (!b)))
                                                                    let andp4608 ← Clj.asBool andx4607
                                                                    if andp4608 then
                                                                      (do
                                                                        let andy4609 ← (do
                                                                    let a0 ← (do
                                                                      let r ← (do
                                                                        let o ← (pure fn)
                                                                        Clj.jfield o "closes")
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andq4610 ← Clj.asBool andy4609
                                                                        pure (Value.bool andq4610))
                                                                    else pure (Value.bool false)))
                                                                    let andp4612 ← Clj.asBool andx4611
                                                                    if andp4612 then
                                                                      (do
                                                                        let andy4613 ← (do
                                                                    let x ← (pure usesThis_4585)
                                                                    let b ← Clj.asBool x
                                                                    pure (Value.bool (!b)))
                                                                        let andq4614 ← Clj.asBool andy4613
                                                                        pure (Value.bool andq4614))
                                                                    else pure (Value.bool false)))
                                                                  fn := (← (Clj.jset fn "canBeDirect" v))
                                                                do
                                                                  let mut methods_4615 := (← (pure Value.nil))
                                                                  do
                                                                    let mut i_4616 := (← (pure (Value.long 0)))
                                                                    do
                                                                      let mut done219 := false
                                                                      while !done219 do
                                                                        do
                                                                          let condv4619 ← (do
                                                                            let a0 ← (pure i_4616)
                                                                            let a1 ← (do
                                                                              let o ← (pure methodArray_4583)
                                                                              Clj.jarrayLength o)
                                                                            Clj.lt a0 a1)
                                                                          let condb4620 ← Clj.asBool condv4619
                                                                          if condb4620 then
                                                                            do
                                                                              let condv4617 ← (do
                                                                                let a0 ← (do
                                                                                  let a ← (pure methodArray_4583)
                                                                                  let i ← (pure i_4616)
                                                                                  Clj.jarrayGet a i)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let condb4618 ← Clj.asBool condv4617
                                                                              if condb4618 then
                                                                                do
                                                                                  methods_4615 := (← (do
                                                                                    let a0 ← (pure methods_4615)
                                                                                    let a1 ← (do
                                                                                      let a ← (pure methodArray_4583)
                                                                                      let i ← (pure i_4616)
                                                                                      Clj.jarrayGet a i)
                                                                                    Clj.conjV a0 a1))
                                                                                  pure ()
                                                                              else
                                                                                pure ()
                                                                              do
                                                                                i_4616 := (← (Clj.intAdd i_4616 (Value.long 1)))
                                                                                pure ()
                                                                          else
                                                                            done219 := true
                                                                    do
                                                                      let condv4665 ← (do
                                                                        let a0 ← (pure variadicMethod_4584)
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let condb4666 ← Clj.asBool condv4665
                                                                      if condb4666 then
                                                                        do
                                                                          methods_4615 := (← (do
                                                                            let a0 ← (pure methods_4615)
                                                                            let a1 ← (pure variadicMethod_4584)
                                                                            Clj.conjV a0 a1))
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let condv4686 ← (do
                                                                          let o ← (pure fn)
                                                                          Clj.jfield o "canBeDirect")
                                                                        let condb4687 ← Clj.asBool condv4686
                                                                        if condb4687 then
                                                                          do
                                                                            do
                                                                              let srcv ← (pure methods_4615)
                                                                              let xs223 ← Clj.seqList srcv
                                                                              let mut idx223 := 0
                                                                              while idx223 < xs223.length do
                                                                                do
                                                                                  let fm := xs223.getD idx223 Value.nil
                                                                                  do
                                                                                    let condv4688 ← (do
                                                                                      let a0 ← (do
                                                                                        let o ← (pure fm)
                                                                                        Clj.jfield o "locals")
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb4689 ← Clj.asBool condv4688
                                                                                    if condb4689 then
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
                                                                                                let condv4690 ← (do
                                                                                                  let o ← (pure lb)
                                                                                                  Clj.jfield o "isArg")
                                                                                                let condb4691 ← Clj.asBool condv4690
                                                                                                if condb4691 then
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
                                                                            let v ← (pure methods_4615)
                                                                            fn := (← (Clj.jset fn "methods" v))
                                                                          do
                                                                            do
                                                                              let v ← (pure variadicMethod_4584)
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
                                                                                            let mut fmeta_4692 := (← (pure Value.nil))
                                                                                            do
                                                                                              let condv4701 ← (do
                                                                                                let a0 ← (pure fmeta_4692)
                                                                                                let a1 ← (pure Value.nil)
                                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                              let condb4702 ← Clj.asBool condv4701
                                                                                              if condb4702 then
                                                                                                do
                                                                                                  fmeta_4692 := (← (do
                                                                                                    let r ← (do
                                                                                                      let r ← (do
                                                                                                        let r ← (do
                                                                                                          let r ← (pure fmeta_4692)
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
                                                                                                      let a0 ← (pure fmeta_4692)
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
                                                                                                      let condv4707 ← (do
                                                                                                        let o ← (pure fn)
                                                                                                        Clj.jfield o "hasMeta")
                                                                                                      let condb4708 ← Clj.asBool condv4707
                                                                                                      if condb4708 then
                                                                                                        do
                                                                                                          let a0 ← (pure fn)
                                                                                                          let a1 ← (do
                                                                                                            let a0 ← ((do
                                                                                                              let condx4709 ← (do
                                                                                                              let a0 ← (pure context)
                                                                                                              let a1 ← (pure (Value.kw "EVAL"))
                                                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                              let condp4710 ← Clj.asBool condx4709
                                                                                                              if condp4710 then
                                                                                                                pure context
                                                                                                              else
                                                                                                                pure (Value.kw "EXPRESSION")))
                                                                                                            let a1 ← (pure fmeta_4692)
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
                          let condv5872 ← (do
                            let a0 ← (do
                              let o ← (pure method)
                              Clj.jfield o "prim")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb5873 ← Clj.asBool condv5872
                          if condb5873 then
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
                            let condv6452 ← (do
                              let x ← (pure rettag)
                              let b ← Clj.isInstance x "java.lang.String"
                              pure (Value.bool b))
                            let condb6453 ← Clj.asBool condv6452
                            if condb6453 then
                              do
                                rettag := (← (do
                                  let a0 ← (pure Value.nil)
                                  let a1 ← (pure rettag)
                                  Clj.externalV "unmodeled static: clojure.lang.Symbol/intern"))
                                pure ()
                            else
                              pure ()
                            do
                              let condv6742 ← (do
                                let x ← (do
                                  let x ← (pure rettag)
                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                  pure (Value.bool b))
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb6743 ← Clj.asBool condv6742
                              if condb6743 then
                                do
                                  rettag := (← (pure Value.nil))
                                  pure ()
                              else
                                pure ()
                              do
                                let condv6884 ← (do
                                  let a0 ← (pure rettag)
                                  let a1 ← (pure Value.nil)
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let condb6885 ← Clj.asBool condv6884
                                if condb6885 then
                                  do
                                    let retstr ← (do
                                      let r ← (pure rettag)
                                      pure (Clj.symbolField r "name"))
                                    do
                                      let condv6890 ← (do
                                        let x ← ((do
                                          let andx6886 ← (do
                                          let r ← (pure retstr)
                                          let a0 ← (pure (Value.str "long"))
                                          Clj.equivV r a0)
                                          let andp6887 ← Clj.asBool andx6886
                                          if andp6887 then
                                            pure (Value.bool true)
                                          else
                                            (do
                                              let andy6888 ← (do
                                          let r ← (pure retstr)
                                          let a0 ← (pure (Value.str "double"))
                                          Clj.equivV r a0)
                                              let andq6889 ← Clj.asBool andy6888
                                              pure (Value.bool andq6889))))
                                        let b ← Clj.asBool x
                                        pure (Value.bool (!b)))
                                      let condb6891 ← Clj.asBool condv6890
                                      if condb6891 then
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
                                    let condv7024 ← (pure (Value.bool false))
                                    let condb7025 ← Clj.asBool condv7024
                                    if condb7025 then
                                      do
                                        let condv7030 ← (do
                                          let x ← ((do
                                            let andx7026 ← (do
                                            let a0 ← (do
                                              let o ← (pure method)
                                              Clj.jfield o "retClass")
                                            let a1 ← (pure (Value.str "double"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andp7027 ← Clj.asBool andx7026
                                            if andp7027 then
                                              pure (Value.bool true)
                                            else
                                              (do
                                                let andy7028 ← (do
                                            let a0 ← (do
                                              let o ← (pure method)
                                              Clj.jfield o "retClass")
                                            let a1 ← (pure (Value.str "long"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let andq7029 ← Clj.asBool andy7028
                                                pure (Value.bool andq7029))))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                        let condb7031 ← Clj.asBool condv7030
                                        if condb7031 then
                                          Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv6957 ← (do
                                              let a0 ← (do
                                                let o ← (pure objx)
                                                Clj.jfield o "thisName")
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb6958 ← Clj.asBool condv6957
                                            if condb6958 then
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
                                              let mut state_6959 := (← (pure (Value.kw "REQ")))
                                              do
                                                let mut argLocals_6960 := (← (pure (Value.vec [])))
                                                do
                                                  let argtypes ← (pure (Value.vec []))
                                                  do
                                                    let argclasses ← (pure (Value.vec []))
                                                    do
                                                      let mut i_6961 := (← (pure (Value.long 0)))
                                                      do
                                                        let mut done63 := false
                                                        while !done63 do
                                                          do
                                                            let condv7009 ← (do
                                                              let a0 ← (pure i_6961)
                                                              let a1 ← (do
                                                                let r ← (pure parms)
                                                                Clj.javaCountV r)
                                                              Clj.lt a0 a1)
                                                            let condb7010 ← Clj.asBool condv7009
                                                            if condb7010 then
                                                              do
                                                                let condv7007 ← (do
                                                                  let x ← (do
                                                                    let x ← (do
                                                                      let r ← (pure parms)
                                                                      let a0 ← (pure i_6961)
                                                                      Clj.vectorNthV r a0)
                                                                    let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool x
                                                                  pure (Value.bool (!b)))
                                                                let condb7008 ← Clj.asBool condv7007
                                                                if condb7008 then
                                                                  do
                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  do
                                                                    let p ← (do
                                                                      let r ← (pure parms)
                                                                      let a0 ← (pure i_6961)
                                                                      Clj.vectorNthV r a0)
                                                                    do
                                                                      let condv7005 ← (do
                                                                        let a0 ← (do
                                                                          let r ← (pure p)
                                                                          pure (Clj.symbolField r "ns"))
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let condb7006 ← Clj.asBool condv7005
                                                                      if condb7006 then
                                                                        do
                                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                                      else
                                                                        do
                                                                          let condv6962 ← (do
                                                                            let r ← (pure p)
                                                                            let a0 ← (pure (Value.sym "&"))
                                                                            Clj.equivV r a0)
                                                                          let condb6963 ← Clj.asBool condv6962
                                                                          if condb6963 then
                                                                            do
                                                                              let condv6964 ← (do
                                                                                let a0 ← (pure state_6959)
                                                                                let a1 ← (pure (Value.kw "REQ"))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let condb6965 ← Clj.asBool condv6964
                                                                              if condb6965 then
                                                                                do
                                                                                  state_6959 := (← (pure (Value.kw "REST")))
                                                                                  do
                                                                                    i_6961 := (← (Clj.intAdd i_6961 (Value.long 1)))
                                                                                    pure ()
                                                                              else
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                          else
                                                                            do
                                                                              let mut pc_6966 := (← (pure Value.nil))
                                                                              do
                                                                                let condv7003 ← ((do
                                                                                  let andx6971 ← (pure (Value.bool false))
                                                                                  let andp6972 ← Clj.asBool andx6971
                                                                                  if andp6972 then
                                                                                    (do
                                                                                      let andy6973 ← (do
                                                                                  let x ← ((do
                                                                                    let andx6967 ← (do
                                                                                    let a0 ← (pure pc_6966)
                                                                                    let a1 ← (pure (Value.str "double"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp6968 ← Clj.asBool andx6967
                                                                                    if andp6968 then
                                                                                      pure (Value.bool true)
                                                                                    else
                                                                                      (do
                                                                                        let andy6969 ← (do
                                                                                    let a0 ← (pure pc_6966)
                                                                                    let a1 ← (pure (Value.str "long"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andq6970 ← Clj.asBool andy6969
                                                                                        pure (Value.bool andq6970))))
                                                                                  let b ← Clj.asBool x
                                                                                  pure (Value.bool (!b)))
                                                                                      let andq6974 ← Clj.asBool andy6973
                                                                                      pure (Value.bool andq6974))
                                                                                  else pure (Value.bool false)))
                                                                                let condb7004 ← Clj.asBool condv7003
                                                                                if condb7004 then
                                                                                  do
                                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                                else
                                                                                  do
                                                                                    let condv7001 ← ((do
                                                                                      let andx6975 ← (do
                                                                                      let a0 ← (pure state_6959)
                                                                                      let a1 ← (pure (Value.kw "REST"))
                                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andp6976 ← Clj.asBool andx6975
                                                                                      if andp6976 then
                                                                                        (do
                                                                                          let andy6977 ← (do
                                                                                      let a0 ← (pure Value.nil)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                          let andq6978 ← Clj.asBool andy6977
                                                                                          pure (Value.bool andq6978))
                                                                                      else pure (Value.bool false)))
                                                                                    let condb7002 ← Clj.asBool condv7001
                                                                                    if condb7002 then
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                                    else
                                                                                      do
                                                                                        let condv6999 ← ((do
                                                                                          let andx6979 ← (do
                                                                                          let a0 ← (pure state_6959)
                                                                                          let a1 ← (pure (Value.kw "REST"))
                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let andp6980 ← Clj.asBool andx6979
                                                                                          if andp6980 then
                                                                                            (do
                                                                                              let andy6981 ← (do
                                                                                          let a0 ← (do
                                                                                            let o ← (pure method)
                                                                                            Clj.jfield o "prim")
                                                                                          let a1 ← (pure Value.nil)
                                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                              let andq6982 ← Clj.asBool andy6981
                                                                                              pure (Value.bool andq6982))
                                                                                          else pure (Value.bool false)))
                                                                                        let condb7000 ← Clj.asBool condv6999
                                                                                        if condb7000 then
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                        else
                                                                                          do
                                                                                            let condv6990 ← (do
                                                                                              let a0 ← (pure state_6959)
                                                                                              let a1 ← (pure (Value.kw "REST"))
                                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let condb6991 ← Clj.asBool condv6990
                                                                                            if condb6991 then
                                                                                              do
                                                                                                pc_6966 := (← (pure (Value.str "clojure.lang.ISeq")))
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
                                                                                                  let a0 ← (pure pc_6966)
                                                                                                  Clj.conjV r a0)
                                                                                                do
                                                                                                  let lb ← ((do
                                                                                                    let condx6994 ← (pure (Value.bool false))
                                                                                                    let condp6995 ← Clj.asBool condx6994
                                                                                                    if condp6995 then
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
                                                                                                          let condx6992 ← (do
                                                                                                          let a0 ← (pure state_6959)
                                                                                                          let a1 ← (pure (Value.kw "REST"))
                                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                          let condp6993 ← Clj.asBool condx6992
                                                                                                          if condp6993 then
                                                                                                            Clj.externalV "unmodeled static field: clojure.lang.Compiler/ISEQ"
                                                                                                          else
                                                                                                            pure Value.nil))
                                                                                                        let a2 ← (pure Value.nil)
                                                                                                        let a3 ← (pure (Value.bool true))
                                                                                                        Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                                                                  do
                                                                                                    argLocals_6960 := (← (do
                                                                                                      let r ← (pure argLocals_6960)
                                                                                                      let a0 ← (pure lb)
                                                                                                      Clj.conjV r a0))
                                                                                                    do
                                                                                                      let switchv6996 ← (pure state_6959)
                                                                                                      let labelv6997 ← (pure (Value.kw "REST"))
                                                                                                      let labelv6998 ← (pure (Value.kw "REQ"))
                                                                                                      if Clj.identicalV switchv6996 labelv6998 then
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
                                                                                                        if Clj.identicalV switchv6996 labelv6997 then
                                                                                                          do
                                                                                                            do
                                                                                                              let v ← (pure lb)
                                                                                                              method := (← (Clj.jset method "restParm" v))
                                                                                                            do
                                                                                                              state_6959 := (← (pure (Value.kw "DONE")))
                                                                                                              pure ()
                                                                                                        else
                                                                                                          if false then
                                                                                                            do
                                                                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                                                                          else
                                                                                                            do
                                                                                                              i_6961 := (← (Clj.intAdd i_6961 (Value.long 1)))
                                                                                                              pure ()
                                                                                                      do
                                                                                                        i_6961 := (← (Clj.intAdd i_6961 (Value.long 1)))
                                                                                                        pure ()
                                                            else
                                                              done63 := true
                                                      do
                                                        let condv7022 ← (do
                                                          let a0 ← (do
                                                            let r ← (do
                                                              let o ← (pure method)
                                                              Clj.jfield o "reqParms")
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure (Value.long 20))
                                                          Clj.gt a0 a1)
                                                        let condb7023 ← Clj.asBool condv7022
                                                        if condb7023 then
                                                          Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let _ ← (do
                                                              let a0 ← (pure argLocals_6960)
                                                              pure Value.nil)
                                                            do
                                                              do
                                                                let v ← (pure argLocals_6960)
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
                                                                    let condv7011 ← (do
                                                                      let a0 ← (do
                                                                        let o ← (pure method)
                                                                        Clj.jfield o "prim")
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb7012 ← Clj.asBool condv7011
                                                                    if condb7012 then
                                                                      do
                                                                        let mut i_7013 := (← (pure (Value.long 0)))
                                                                        do
                                                                          let mut done64 := false
                                                                          while !done64 do
                                                                            do
                                                                              let condv7020 ← (do
                                                                                let a0 ← (pure i_7013)
                                                                                let a1 ← (do
                                                                                  let o ← (do
                                                                                    let o ← (pure method)
                                                                                    Clj.jfield o "argclasses")
                                                                                  Clj.jarrayLength o)
                                                                                Clj.lt a0 a1)
                                                                              let condb7021 ← Clj.asBool condv7020
                                                                              if condb7021 then
                                                                                do
                                                                                  let condv7018 ← ((do
                                                                                    let andx7014 ← (do
                                                                                    let a0 ← (do
                                                                                      let a ← (do
                                                                                        let o ← (pure method)
                                                                                        Clj.jfield o "argclasses")
                                                                                      let i ← (pure i_7013)
                                                                                      Clj.jarrayGet a i)
                                                                                    let a1 ← (pure (Value.str "long"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7015 ← Clj.asBool andx7014
                                                                                    if andp7015 then
                                                                                      pure (Value.bool true)
                                                                                    else
                                                                                      (do
                                                                                        let andy7016 ← (do
                                                                                    let a0 ← (do
                                                                                      let a ← (do
                                                                                        let o ← (pure method)
                                                                                        Clj.jfield o "argclasses")
                                                                                      let i ← (pure i_7013)
                                                                                      Clj.jarrayGet a i)
                                                                                    let a1 ← (pure (Value.str "double"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andq7017 ← Clj.asBool andy7016
                                                                                        pure (Value.bool andq7017))))
                                                                                  let condb7019 ← Clj.asBool condv7018
                                                                                  if condb7019 then
                                                                                    do
                                                                                      let _ ← (Clj.ARun.getAndIncLocalNum)
                                                                                      pure ()
                                                                                  else
                                                                                    pure ()
                                                                                  do
                                                                                    i_7013 := (← (Clj.intAdd i_7013 (Value.long 1)))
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
                                          let condv6957 ← (do
                                            let a0 ← (do
                                              let o ← (pure objx)
                                              Clj.jfield o "thisName")
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let condb6958 ← Clj.asBool condv6957
                                          if condb6958 then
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
                                            let mut state_6959 := (← (pure (Value.kw "REQ")))
                                            do
                                              let mut argLocals_6960 := (← (pure (Value.vec [])))
                                              do
                                                let argtypes ← (pure (Value.vec []))
                                                do
                                                  let argclasses ← (pure (Value.vec []))
                                                  do
                                                    let mut i_6961 := (← (pure (Value.long 0)))
                                                    do
                                                      let mut done63 := false
                                                      while !done63 do
                                                        do
                                                          let condv7009 ← (do
                                                            let a0 ← (pure i_6961)
                                                            let a1 ← (do
                                                              let r ← (pure parms)
                                                              Clj.javaCountV r)
                                                            Clj.lt a0 a1)
                                                          let condb7010 ← Clj.asBool condv7009
                                                          if condb7010 then
                                                            do
                                                              let condv7007 ← (do
                                                                let x ← (do
                                                                  let x ← (do
                                                                    let r ← (pure parms)
                                                                    let a0 ← (pure i_6961)
                                                                    Clj.vectorNthV r a0)
                                                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                  pure (Value.bool b))
                                                                let b ← Clj.asBool x
                                                                pure (Value.bool (!b)))
                                                              let condb7008 ← Clj.asBool condv7007
                                                              if condb7008 then
                                                                do
                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                              else
                                                                do
                                                                  let p ← (do
                                                                    let r ← (pure parms)
                                                                    let a0 ← (pure i_6961)
                                                                    Clj.vectorNthV r a0)
                                                                  do
                                                                    let condv7005 ← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure p)
                                                                        pure (Clj.symbolField r "ns"))
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb7006 ← Clj.asBool condv7005
                                                                    if condb7006 then
                                                                      do
                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                    else
                                                                      do
                                                                        let condv6962 ← (do
                                                                          let r ← (pure p)
                                                                          let a0 ← (pure (Value.sym "&"))
                                                                          Clj.equivV r a0)
                                                                        let condb6963 ← Clj.asBool condv6962
                                                                        if condb6963 then
                                                                          do
                                                                            let condv6964 ← (do
                                                                              let a0 ← (pure state_6959)
                                                                              let a1 ← (pure (Value.kw "REQ"))
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb6965 ← Clj.asBool condv6964
                                                                            if condb6965 then
                                                                              do
                                                                                state_6959 := (← (pure (Value.kw "REST")))
                                                                                do
                                                                                  i_6961 := (← (Clj.intAdd i_6961 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                        else
                                                                          do
                                                                            let mut pc_6966 := (← (pure Value.nil))
                                                                            do
                                                                              let condv7003 ← ((do
                                                                                let andx6971 ← (pure (Value.bool false))
                                                                                let andp6972 ← Clj.asBool andx6971
                                                                                if andp6972 then
                                                                                  (do
                                                                                    let andy6973 ← (do
                                                                                let x ← ((do
                                                                                  let andx6967 ← (do
                                                                                  let a0 ← (pure pc_6966)
                                                                                  let a1 ← (pure (Value.str "double"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp6968 ← Clj.asBool andx6967
                                                                                  if andp6968 then
                                                                                    pure (Value.bool true)
                                                                                  else
                                                                                    (do
                                                                                      let andy6969 ← (do
                                                                                  let a0 ← (pure pc_6966)
                                                                                  let a1 ← (pure (Value.str "long"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq6970 ← Clj.asBool andy6969
                                                                                      pure (Value.bool andq6970))))
                                                                                let b ← Clj.asBool x
                                                                                pure (Value.bool (!b)))
                                                                                    let andq6974 ← Clj.asBool andy6973
                                                                                    pure (Value.bool andq6974))
                                                                                else pure (Value.bool false)))
                                                                              let condb7004 ← Clj.asBool condv7003
                                                                              if condb7004 then
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                              else
                                                                                do
                                                                                  let condv7001 ← ((do
                                                                                    let andx6975 ← (do
                                                                                    let a0 ← (pure state_6959)
                                                                                    let a1 ← (pure (Value.kw "REST"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp6976 ← Clj.asBool andx6975
                                                                                    if andp6976 then
                                                                                      (do
                                                                                        let andy6977 ← (do
                                                                                    let a0 ← (pure Value.nil)
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                        let andq6978 ← Clj.asBool andy6977
                                                                                        pure (Value.bool andq6978))
                                                                                    else pure (Value.bool false)))
                                                                                  let condb7002 ← Clj.asBool condv7001
                                                                                  if condb7002 then
                                                                                    do
                                                                                      let _ ← (Clj.externalV "Java throw at line None")
                                                                                  else
                                                                                    do
                                                                                      let condv6999 ← ((do
                                                                                        let andx6979 ← (do
                                                                                        let a0 ← (pure state_6959)
                                                                                        let a1 ← (pure (Value.kw "REST"))
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andp6980 ← Clj.asBool andx6979
                                                                                        if andp6980 then
                                                                                          (do
                                                                                            let andy6981 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure method)
                                                                                          Clj.jfield o "prim")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                            let andq6982 ← Clj.asBool andy6981
                                                                                            pure (Value.bool andq6982))
                                                                                        else pure (Value.bool false)))
                                                                                      let condb7000 ← Clj.asBool condv6999
                                                                                      if condb7000 then
                                                                                        do
                                                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                                                      else
                                                                                        do
                                                                                          let condv6990 ← (do
                                                                                            let a0 ← (pure state_6959)
                                                                                            let a1 ← (pure (Value.kw "REST"))
                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let condb6991 ← Clj.asBool condv6990
                                                                                          if condb6991 then
                                                                                            do
                                                                                              pc_6966 := (← (pure (Value.str "clojure.lang.ISeq")))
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
                                                                                                let a0 ← (pure pc_6966)
                                                                                                Clj.conjV r a0)
                                                                                              do
                                                                                                let lb ← ((do
                                                                                                  let condx6994 ← (pure (Value.bool false))
                                                                                                  let condp6995 ← Clj.asBool condx6994
                                                                                                  if condp6995 then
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
                                                                                                        let condx6992 ← (do
                                                                                                        let a0 ← (pure state_6959)
                                                                                                        let a1 ← (pure (Value.kw "REST"))
                                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                        let condp6993 ← Clj.asBool condx6992
                                                                                                        if condp6993 then
                                                                                                          Clj.externalV "unmodeled static field: clojure.lang.Compiler/ISEQ"
                                                                                                        else
                                                                                                          pure Value.nil))
                                                                                                      let a2 ← (pure Value.nil)
                                                                                                      let a3 ← (pure (Value.bool true))
                                                                                                      Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                                                                do
                                                                                                  argLocals_6960 := (← (do
                                                                                                    let r ← (pure argLocals_6960)
                                                                                                    let a0 ← (pure lb)
                                                                                                    Clj.conjV r a0))
                                                                                                  do
                                                                                                    let switchv6996 ← (pure state_6959)
                                                                                                    let labelv6997 ← (pure (Value.kw "REST"))
                                                                                                    let labelv6998 ← (pure (Value.kw "REQ"))
                                                                                                    if Clj.identicalV switchv6996 labelv6998 then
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
                                                                                                      if Clj.identicalV switchv6996 labelv6997 then
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (pure lb)
                                                                                                            method := (← (Clj.jset method "restParm" v))
                                                                                                          do
                                                                                                            state_6959 := (← (pure (Value.kw "DONE")))
                                                                                                            pure ()
                                                                                                      else
                                                                                                        if false then
                                                                                                          do
                                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                                        else
                                                                                                          do
                                                                                                            i_6961 := (← (Clj.intAdd i_6961 (Value.long 1)))
                                                                                                            pure ()
                                                                                                    do
                                                                                                      i_6961 := (← (Clj.intAdd i_6961 (Value.long 1)))
                                                                                                      pure ()
                                                          else
                                                            done63 := true
                                                    do
                                                      let condv7022 ← (do
                                                        let a0 ← (do
                                                          let r ← (do
                                                            let o ← (pure method)
                                                            Clj.jfield o "reqParms")
                                                          Clj.javaCountV r)
                                                        let a1 ← (pure (Value.long 20))
                                                        Clj.gt a0 a1)
                                                      let condb7023 ← Clj.asBool condv7022
                                                      if condb7023 then
                                                        Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let _ ← (do
                                                            let a0 ← (pure argLocals_6960)
                                                            pure Value.nil)
                                                          do
                                                            do
                                                              let v ← (pure argLocals_6960)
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
                                                                  let condv7011 ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure method)
                                                                      Clj.jfield o "prim")
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb7012 ← Clj.asBool condv7011
                                                                  if condb7012 then
                                                                    do
                                                                      let mut i_7013 := (← (pure (Value.long 0)))
                                                                      do
                                                                        let mut done64 := false
                                                                        while !done64 do
                                                                          do
                                                                            let condv7020 ← (do
                                                                              let a0 ← (pure i_7013)
                                                                              let a1 ← (do
                                                                                let o ← (do
                                                                                  let o ← (pure method)
                                                                                  Clj.jfield o "argclasses")
                                                                                Clj.jarrayLength o)
                                                                              Clj.lt a0 a1)
                                                                            let condb7021 ← Clj.asBool condv7020
                                                                            if condb7021 then
                                                                              do
                                                                                let condv7018 ← ((do
                                                                                  let andx7014 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (do
                                                                                      let o ← (pure method)
                                                                                      Clj.jfield o "argclasses")
                                                                                    let i ← (pure i_7013)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure (Value.str "long"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp7015 ← Clj.asBool andx7014
                                                                                  if andp7015 then
                                                                                    pure (Value.bool true)
                                                                                  else
                                                                                    (do
                                                                                      let andy7016 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (do
                                                                                      let o ← (pure method)
                                                                                      Clj.jfield o "argclasses")
                                                                                    let i ← (pure i_7013)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure (Value.str "double"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq7017 ← Clj.asBool andy7016
                                                                                      pure (Value.bool andq7017))))
                                                                                let condb7019 ← Clj.asBool condv7018
                                                                                if condb7019 then
                                                                                  do
                                                                                    let _ ← (Clj.ARun.getAndIncLocalNum)
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                                                                do
                                                                                  i_7013 := (← (Clj.intAdd i_7013 (Value.long 1)))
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
          let condv7046 ← (do
            let a0 ← (do
              let a0 ← (pure forms)
              Clj.firstV a0)
            let a1 ← (pure (Value.sym "do"))
            Clj.equivV a0 a1)
          let condb7047 ← Clj.asBool condv7046
          if condb7047 then
            do
              forms := (← (do
                let a0 ← (pure forms)
                Clj.nextV a0))
              pure ()
          else
            pure ()
          do
            let mut exprs_7048 := (← (pure (Value.vec [])))
            do
              do
                let mut done2 := false
                while !done2 do
                  do
                    let condv7059 ← (do
                      let a0 ← (pure forms)
                      let a1 ← (pure Value.nil)
                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let condb7060 ← Clj.asBool condv7059
                    if condb7060 then
                      do
                        let e ← ((do
                          let condx7057 ← ((do
                          let andx7053 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let andp7054 ← Clj.asBool andx7053
                          if andp7054 then
                            (do
                              let andy7055 ← ((do
                          let andx7049 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "STATEMENT"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7050 ← Clj.asBool andx7049
                          if andp7050 then
                            pure (Value.bool true)
                          else
                            (do
                              let andy7051 ← (do
                          let a0 ← (do
                            let r ← (pure forms)
                            Clj.nextV r)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andq7052 ← Clj.asBool andy7051
                              pure (Value.bool andq7052))))
                              let andq7056 ← Clj.asBool andy7055
                              pure (Value.bool andq7056))
                          else pure (Value.bool false)))
                          let condp7058 ← Clj.asBool condx7057
                          if condp7058 then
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
                          exprs_7048 := (← (do
                            let r ← (pure exprs_7048)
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
                let condv7061 ← (do
                  let a0 ← (do
                    let r ← (pure exprs_7048)
                    Clj.javaCountV r)
                  let a1 ← (pure (Value.long 0))
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb7062 ← Clj.asBool condv7061
                if condb7062 then
                  do
                    exprs_7048 := (← (do
                      let r ← (pure exprs_7048)
                      let a0 ← (pure (Value.jobj "clojure.lang.Compiler.NilExpr" []))
                      Clj.conjV r a0))
                    pure ()
                else
                  pure ()
                do
                  let a0 ← (pure exprs_7048)
                  BodyExpr_new call [a0]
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
            let condv7212 ← (do
              let x ← (do
                let x ← (do
                  let a0 ← (pure form)
                  Clj.secondV a0)
                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                pure (Value.bool b))
              let b ← Clj.asBool x
              pure (Value.bool (!b)))
            let condb7213 ← Clj.asBool condv7212
            if condb7213 then
              Clj.externalV "Java throw at line None"
            else
              do
                let bindings ← (do
                  let a0 ← (pure form)
                  Clj.secondV a0)
                do
                  let condv7210 ← (do
                    let a0 ← (do
                      let a0 ← (do
                        let r ← (pure bindings)
                        Clj.javaCountV r)
                      let a1 ← (pure (Value.long 2))
                      Clj.intRem a0 a1)
                    let a1 ← (pure (Value.long 0))
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let condb7211 ← Clj.asBool condv7210
                  if condb7211 then
                    Clj.externalV "Java throw at line None"
                  else
                    do
                      let body ← (do
                        let a0 ← (do
                          let a0 ← (pure form)
                          Clj.nextV a0)
                        Clj.nextV a0)
                      do
                        let condv7208 ← ((do
                          let andx7067 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7068 ← Clj.asBool andx7067
                          if andp7068 then
                            pure (Value.bool true)
                          else
                            (do
                              let andy7069 ← ((do
                          let andx7063 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EXPRESSION"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7064 ← Clj.asBool andx7063
                          if andp7064 then
                            (do
                              let andy7065 ← (pure isLoop)
                              let andq7066 ← Clj.asBool andy7065
                              pure (Value.bool andq7066))
                          else pure (Value.bool false)))
                              let andq7070 ← Clj.asBool andy7069
                              pure (Value.bool andq7070))))
                        let condb7209 ← Clj.asBool condv7208
                        if condb7209 then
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
                                          let condv7071 ← (do
                                            let a0 ← (pure i)
                                            let a1 ← (do
                                              let a0 ← (do
                                                let r ← (pure bindings)
                                                Clj.javaCountV r)
                                              let a1 ← (pure (Value.long 2))
                                              Clj.intDiv a0 a1)
                                            Clj.lt a0 a1)
                                          let condb7072 ← Clj.asBool condv7071
                                          if condb7072 then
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
                                            let condv7206 ← (pure (Value.bool true))
                                            let condb7207 ← Clj.asBool condv7206
                                            if !done2 && condb7207 then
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
                                                            let condv7136 ← (pure isLoop)
                                                            let condb7137 ← Clj.asBool condv7136
                                                            if condb7137 then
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
                                                                let mut bindingInits_7138 := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut loopLocals_7139 := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut i_7140 := (← (pure (Value.long 0)))
                                                                    do
                                                                      let mut done4 := false
                                                                      while !done4 do
                                                                        do
                                                                          let condv7174 ← (do
                                                                            let a0 ← (pure i_7140)
                                                                            let a1 ← (do
                                                                              let r ← (pure bindings)
                                                                              Clj.javaCountV r)
                                                                            Clj.lt a0 a1)
                                                                          let condb7175 ← Clj.asBool condv7174
                                                                          if condb7175 then
                                                                            do
                                                                              let condv7172 ← (do
                                                                                let x ← (do
                                                                                  let x ← (do
                                                                                    let r ← (pure bindings)
                                                                                    let a0 ← (pure i_7140)
                                                                                    Clj.vectorNthV r a0)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                                  pure (Value.bool b))
                                                                                let b ← Clj.asBool x
                                                                                pure (Value.bool (!b)))
                                                                              let condb7173 ← Clj.asBool condv7172
                                                                              if condb7173 then
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                              else
                                                                                do
                                                                                  let sym ← (do
                                                                                    let r ← (pure bindings)
                                                                                    let a0 ← (pure i_7140)
                                                                                    Clj.vectorNthV r a0)
                                                                                  do
                                                                                    let condv7170 ← (do
                                                                                      let a0 ← (do
                                                                                        let r ← (pure sym)
                                                                                        pure (Clj.symbolField r "ns"))
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb7171 ← Clj.asBool condv7170
                                                                                    if condb7171 then
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                                    else
                                                                                      do
                                                                                        let condv7168 ← (do
                                                                                          let r ← (pure sym)
                                                                                          let a0 ← (pure (Value.sym "&"))
                                                                                          Clj.equivV r a0)
                                                                                        let condb7169 ← Clj.asBool condv7168
                                                                                        if condb7169 then
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                        else
                                                                                          do
                                                                                            let mut init_7141 := (← (do
                                                                                              let a0 ← (pure (Value.kw "EXPRESSION"))
                                                                                              let a1 ← (do
                                                                                                let r ← (pure bindings)
                                                                                                let a0 ← (do
                                                                                                  let a0 ← (pure i_7140)
                                                                                                  let a1 ← (pure (Value.long 1))
                                                                                                  Clj.intAdd a0 a1)
                                                                                                Clj.vectorNthV r a0)
                                                                                              let a2 ← (do
                                                                                                let r ← (pure sym)
                                                                                                pure (Clj.symbolField r "name"))
                                                                                              Compiler_analyze_3 call [a0, a1, a2]))
                                                                                            do
                                                                                              let condv7148 ← (pure isLoop)
                                                                                              let condb7149 ← Clj.asBool condv7148
                                                                                              if condb7149 then
                                                                                                do
                                                                                                  let condv7154 ← ((do
                                                                                                    let andx7150 ← (do
                                                                                                    let a0 ← (pure recurMismatches)
                                                                                                    let a1 ← (pure Value.nil)
                                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                                    let andp7151 ← Clj.asBool andx7150
                                                                                                    if andp7151 then
                                                                                                      (do
                                                                                                        let andy7152 ← (do
                                                                                                    let a0 ← (do
                                                                                                      let r ← (pure recurMismatches)
                                                                                                      let a0 ← (do
                                                                                                        let a0 ← (pure i_7140)
                                                                                                        let a1 ← (pure (Value.long 2))
                                                                                                        Clj.intDiv a0 a1)
                                                                                                      Clj.vectorNthV r a0)
                                                                                                    let b ← Clj.asBool a0
                                                                                                    pure (Value.bool b))
                                                                                                        let andq7153 ← Clj.asBool andy7152
                                                                                                        pure (Value.bool andq7153))
                                                                                                    else pure (Value.bool false)))
                                                                                                  let condb7155 ← Clj.asBool condv7154
                                                                                                  if condb7155 then
                                                                                                    do
                                                                                                      init_7141 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                      do
                                                                                                        let condv7156 ← (do
                                                                                                          let a0 ← (do
                                                                                                            let r ← (Clj.externalV "unmodeled static field: clojure.lang.RT/WARN_ON_REFLECTION")
                                                                                                            pure Value.nil)
                                                                                                          let b ← Clj.asBool a0
                                                                                                          pure (Value.bool b))
                                                                                                        let condb7157 ← Clj.asBool condv7156
                                                                                                        if condb7157 then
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
                                                                                                      let condv7158 ← (do
                                                                                                        let a0 ← (pure Value.nil)
                                                                                                        let a1 ← (pure (Value.str "int"))
                                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                      let condb7159 ← Clj.asBool condv7158
                                                                                                      if condb7159 then
                                                                                                        do
                                                                                                          init_7141 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                          pure ()
                                                                                                      else
                                                                                                        do
                                                                                                          let condv7160 ← (do
                                                                                                            let a0 ← (pure Value.nil)
                                                                                                            let a1 ← (pure (Value.str "float"))
                                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                          let condb7161 ← Clj.asBool condv7160
                                                                                                          if condb7161 then
                                                                                                            do
                                                                                                              init_7141 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                              pure ()
                                                                                                          else
                                                                                                            pure ()
                                                                                                          pure ()
                                                                                                      pure ()
                                                                                                  pure ()
                                                                                              else
                                                                                                pure ()
                                                                                              do
                                                                                                let condv7164 ← (pure isLoop)
                                                                                                let condb7165 ← Clj.asBool condv7164
                                                                                                if condb7165 then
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
                                                                                                    let a2 ← (pure init_7141)
                                                                                                    let a3 ← (pure (Value.bool false))
                                                                                                    Clj.ARun.registerLocalV a0 a1 a2 a3)
                                                                                                  do
                                                                                                    let bi ← (do
                                                                                                      let a0 ← (pure lb)
                                                                                                      let a1 ← (pure init_7141)
                                                                                                      BindingInit_new call [a0, a1])
                                                                                                    do
                                                                                                      bindingInits_7138 := (← (do
                                                                                                        let r ← (pure bindingInits_7138)
                                                                                                        let a0 ← (pure bi)
                                                                                                        Clj.conjV r a0))
                                                                                                      do
                                                                                                        let condv7166 ← (pure isLoop)
                                                                                                        let condb7167 ← Clj.asBool condv7166
                                                                                                        if condb7167 then
                                                                                                          do
                                                                                                            loopLocals_7139 := (← (do
                                                                                                              let r ← (pure loopLocals_7139)
                                                                                                              let a0 ← (pure lb)
                                                                                                              Clj.conjV r a0))
                                                                                                            pure ()
                                                                                                        else
                                                                                                          pure ()
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (pure (Value.long 2))
                                                                                                            i_7140 := (← (Clj.intAdd i_7140 v))
                                                                                                          pure ()
                                                                          else
                                                                            done4 := true
                                                                    do
                                                                      let condv7190 ← (pure isLoop)
                                                                      let condb7191 ← Clj.asBool condv7190
                                                                      if condb7191 then
                                                                        do
                                                                          let _ ← (do
                                                                            let a0 ← (pure loopLocals_7139)
                                                                            pure Value.nil)
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let mut bodyExpr_7192 := Value.nil
                                                                        do
                                                                          let mut moreMismatches_7193 := (← (pure (Value.bool false)))
                                                                          do
                                                                            let condv7198 ← (pure isLoop)
                                                                            let condb7199 ← Clj.asBool condv7198
                                                                            if condb7199 then
                                                                              do
                                                                                let methodReturnContext ← ((do
                                                                                  let condx7200 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (pure (Value.kw "RETURN"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let condp7201 ← Clj.asBool condx7200
                                                                                  if condp7201 then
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
                                                                              bodyExpr_7192 := (← (do
                                                                                let r ← (do
                                                                                  BodyExprParser_new call [])
                                                                                let a0 ← ((do
                                                                                  let condx7202 ← (pure isLoop)
                                                                                  let condp7203 ← Clj.asBool condx7202
                                                                                  if condp7203 then
                                                                                    pure (Value.kw "RETURN")
                                                                                  else
                                                                                    pure context))
                                                                                let a1 ← (pure body)
                                                                                call r "parse" [a0, a1]))
                                                                              do
                                                                                let condv7204 ← (do
                                                                                  let x ← (pure moreMismatches_7193)
                                                                                  let b ← Clj.asBool x
                                                                                  pure (Value.bool (!b)))
                                                                                let condb7205 ← Clj.asBool condv7204
                                                                                if condb7205 then
                                                                                  do
                                                                                    result2 := (← (do
                                                                                      let a0 ← (pure bindingInits_7138)
                                                                                      let a1 ← (pure bodyExpr_7192)
                                                                                      let a2 ← (pure isLoop)
                                                                                      LetExpr_new call [a0, a1, a2]))
                                                                                    done2 := true
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                            else
                                              done2 := true
                                      if done2 then pure result2 else pure Value.nil
  partial def Compiler_analyze_3 (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 3 then
      ARun.err (.arity "clojure.lang.Compiler/analyze" args.length)
    else
      let context := args.getD 0 Value.nil
      let mut form := args.getD 1 Value.nil
      let name := args.getD 2 Value.nil
      do
        let condv7258 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "clojure.lang.LazySeq"
          pure (Value.bool b))
        let condb7259 ← Clj.asBool condv7258
        if condb7259 then
          do
            let mform ← (pure form)
            do
              form := (← (do
                let a0 ← (pure form)
                Clj.seqV a0))
              do
                let condv7260 ← (do
                  let a0 ← (pure form)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb7261 ← Clj.asBool condv7260
                if condb7261 then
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
          let condv7301 ← (do
            let a0 ← (pure form)
            let a1 ← (pure Value.nil)
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb7302 ← Clj.asBool condv7301
          if condb7302 then
            pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
          else
            do
              let condv7303 ← (do
                let a0 ← (pure form)
                let a1 ← (pure (Value.bool true))
                pure (Value.bool (Clj.identicalV a0 a1)))
              let condb7304 ← Clj.asBool condv7303
              if condb7304 then
                pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
              else
                do
                  let condv7305 ← (do
                    let a0 ← (pure form)
                    let a1 ← (pure (Value.bool false))
                    pure (Value.bool (Clj.identicalV a0 a1)))
                  let condb7306 ← Clj.asBool condv7305
                  if condb7306 then
                    pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                  else
                    do
                      let fclass ← (do
                        let r ← (pure form)
                        pure (Clj.classOfV r))
                      do
                        let condv7262 ← (do
                          let a0 ← (pure fclass)
                          let a1 ← (pure (Value.str "clojure.lang.Symbol"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let condb7263 ← Clj.asBool condv7262
                        if condb7263 then
                          do
                            let a0 ← (pure form)
                            Compiler_analyzeSymbol call [a0]
                        else
                          do
                            let condv7264 ← (do
                              let a0 ← (pure fclass)
                              let a1 ← (pure (Value.str "clojure.lang.Keyword"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let condb7265 ← Clj.asBool condv7264
                            if condb7265 then
                              do
                                let a0 ← (pure form)
                                KeywordExpr_new call [a0]
                            else
                              do
                                let condv7266 ← (do
                                  let x ← (pure form)
                                  let b ← Clj.isInstance x "java.lang.Number"
                                  pure (Value.bool b))
                                let condb7267 ← Clj.asBool condv7266
                                if condb7267 then
                                  do
                                    let a0 ← (pure form)
                                    NumberExpr_parse call [a0]
                                else
                                  do
                                    let condv7268 ← (do
                                      let a0 ← (pure fclass)
                                      let a1 ← (pure (Value.str "java.lang.String"))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                    let condb7269 ← Clj.asBool condv7268
                                    if condb7269 then
                                      do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          pure r)
                                        StringExpr_new call [a0]
                                    else
                                      do
                                        let condv7282 ← ((do
                                          let andx7278 ← ((do
                                          let andx7274 ← ((do
                                          let andx7270 ← (do
                                          let x ← (pure form)
                                          let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                          pure (Value.bool b))
                                          let andp7271 ← Clj.asBool andx7270
                                          if andp7271 then
                                            (do
                                              let andy7272 ← (do
                                          let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IRecord"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                              let andq7273 ← Clj.asBool andy7272
                                              pure (Value.bool andq7273))
                                          else pure (Value.bool false)))
                                          let andp7275 ← Clj.asBool andx7274
                                          if andp7275 then
                                            (do
                                              let andy7276 ← (do
                                          let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IType"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                              let andq7277 ← Clj.asBool andy7276
                                              pure (Value.bool andq7277))
                                          else pure (Value.bool false)))
                                          let andp7279 ← Clj.asBool andx7278
                                          if andp7279 then
                                            (do
                                              let andy7280 ← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.javaCountV r)
                                          let a1 ← (pure (Value.long 0))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq7281 ← Clj.asBool andy7280
                                              pure (Value.bool andq7281))
                                          else pure (Value.bool false)))
                                        let condb7283 ← Clj.asBool condv7282
                                        if condb7283 then
                                          do
                                            let mut ret_7284 := (← (do
                                              let a0 ← (pure form)
                                              EmptyExpr_new call [a0]))
                                            do
                                              let condv7285 ← (do
                                                let a0 ← (pure Value.nil)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb7286 ← Clj.asBool condv7285
                                              if condb7286 then
                                                do
                                                  ret_7284 := (← (do
                                                    let a0 ← (pure ret_7284)
                                                    let a1 ← (do
                                                      let a0 ← ((do
                                                        let condx7287 ← (do
                                                        let a0 ← (pure context)
                                                        let a1 ← (pure (Value.kw "EVAL"))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condp7288 ← Clj.asBool condx7287
                                                        if condp7288 then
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
                                              pure ret_7284
                                        else
                                          do
                                            let condv7289 ← (do
                                              let x ← (pure form)
                                              let b ← Clj.isInstance x "clojure.lang.ISeq"
                                              pure (Value.bool b))
                                            let condb7290 ← Clj.asBool condv7289
                                            if condb7290 then
                                              do
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                let a2 ← (pure name)
                                                Compiler_analyzeSeq call [a0, a1, a2]
                                            else
                                              do
                                                let condv7291 ← (do
                                                  let x ← (pure form)
                                                  let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                  pure (Value.bool b))
                                                let condb7292 ← Clj.asBool condv7291
                                                if condb7292 then
                                                  do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure form)
                                                    VectorExpr_parse call [a0, a1]
                                                else
                                                  do
                                                    let condv7293 ← (do
                                                      let x ← (pure form)
                                                      let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                      pure (Value.bool b))
                                                    let condb7294 ← Clj.asBool condv7293
                                                    if condb7294 then
                                                      do
                                                        let a0 ← (pure form)
                                                        ConstantExpr_new call [a0]
                                                    else
                                                      do
                                                        let condv7295 ← (do
                                                          let x ← (pure form)
                                                          let b ← Clj.isInstance x "clojure.lang.IType"
                                                          pure (Value.bool b))
                                                        let condb7296 ← Clj.asBool condv7295
                                                        if condb7296 then
                                                          do
                                                            let a0 ← (pure form)
                                                            ConstantExpr_new call [a0]
                                                        else
                                                          do
                                                            let condv7297 ← (do
                                                              let x ← (pure form)
                                                              let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                                                              pure (Value.bool b))
                                                            let condb7298 ← Clj.asBool condv7297
                                                            if condb7298 then
                                                              do
                                                                let a0 ← (pure context)
                                                                let a1 ← (pure form)
                                                                MapExpr_parse call [a0, a1]
                                                            else
                                                              do
                                                                let condv7299 ← (do
                                                                  let x ← (pure form)
                                                                  let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                                                                  pure (Value.bool b))
                                                                let condb7300 ← Clj.asBool condv7299
                                                                if condb7300 then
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
            let condv7343 ← ((do
              let andx7307 ← (do
              let a0 ← (pure Value.nil)
              let a1 ← (pure Value.nil)
              pure (Value.bool ((!Clj.identicalV a0 a1))))
              let andp7308 ← Clj.asBool andx7307
              if andp7308 then
                (do
                  let andy7309 ← (do
              let r ← (pure Value.nil)
              let a0 ← (pure (Value.kw "line"))
              Clj.containsV r a0)
                  let andq7310 ← Clj.asBool andy7309
                  pure (Value.bool andq7310))
              else pure (Value.bool false)))
            let condb7344 ← Clj.asBool condv7343
            if condb7344 then
              do
                line := (← (do
                  let r ← (pure Value.nil)
                  let a0 ← (pure (Value.kw "line"))
                  call r "valAt" [a0]))
                pure ()
            else
              pure ()
            do
              let condv7363 ← ((do
                let andx7345 ← (do
                let a0 ← (pure Value.nil)
                let a1 ← (pure Value.nil)
                pure (Value.bool ((!Clj.identicalV a0 a1))))
                let andp7346 ← Clj.asBool andx7345
                if andp7346 then
                  (do
                    let andy7347 ← (do
                let r ← (pure Value.nil)
                let a0 ← (pure (Value.kw "column"))
                Clj.containsV r a0)
                    let andq7348 ← Clj.asBool andy7347
                    pure (Value.bool andq7348))
                else pure (Value.bool false)))
              let condb7364 ← Clj.asBool condv7363
              if condb7364 then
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
                  let mut op_7365 := (← (pure Value.nil))
                  do
                    let me ← (do
                      let a0 ← (pure form)
                      pure a0)
                    do
                      let condv7377 ← (do
                        let a0 ← (pure me)
                        let a1 ← (pure form)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7378 ← Clj.asBool condv7377
                      if condb7378 then
                        do
                          let a0 ← (pure context)
                          let a1 ← (pure me)
                          let a2 ← (pure name)
                          Compiler_analyze_3 call [a0, a1, a2]
                      else
                        do
                          op_7365 := (← (do
                            let a0 ← (pure form)
                            Clj.firstV a0))
                          do
                            let condv7375 ← (do
                              let a0 ← (pure op_7365)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let condb7376 ← Clj.asBool condv7375
                            if condb7376 then
                              Clj.externalV "Java throw at line None"
                            else
                              do
                                let inline ← (pure Value.nil)
                                do
                                  let condv7371 ← (do
                                    let a0 ← (pure inline)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb7372 ← Clj.asBool condv7371
                                  if condb7372 then
                                    do
                                      let iform ← (do
                                        let r ← (pure inline)
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.nextV a0)
                                        Clj.xInvokeAnalyzed r a0)
                                      do
                                        let condv7373 ← (do
                                          let a0 ← (pure iform)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb7374 ← Clj.asBool condv7373
                                        if condb7374 then
                                          do
                                            let a0 ← (pure context)
                                            let a1 ← (do
                                              let a0 ← (pure form)
                                              let a1 ← (pure iform)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag")
                                            Compiler_analyze_2 call [a0, a1]
                                        else
                                          do
                                            let mut p_7366 := Value.nil
                                            do
                                              let condv7367 ← (do
                                                let r ← (pure op_7365)
                                                let a0 ← (pure (Value.sym "fn*"))
                                                Clj.equivV r a0)
                                              let condb7368 ← Clj.asBool condv7367
                                              if condb7368 then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure form)
                                                  let a2 ← (pure name)
                                                  FnExpr_parse call [a0, a1, a2]
                                              else
                                                do
                                                  p_7366 := (← (do
                                                    let a0 ← (pure op_7365)
                                                    match a0 with
                                                      | .sym "quote" => ConstantExprParser_new call []
                                                      | .sym "do" => BodyExprParser_new call []
                                                      | .sym "let*" => LetExprParser_new call []
                                                      | .sym "loop*" => LetExprParser_new call []
                                                      | .sym "if" => IfExprParser_new call []
                                                      | .sym "monitor-enter" => MonitorEnterExprParser_new call []
                                                      | .sym "monitor-exit" => MonitorExitExprParser_new call []
                                                      | .sym "throw" => ThrowExprParser_new call []
                                                      | _ => pure Value.nil))
                                                  let condv7369 ← (do
                                                    let a0 ← (pure p_7366)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb7370 ← Clj.asBool condv7369
                                                  if condb7370 then
                                                    do
                                                      let r ← (pure p_7366)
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
                                      let mut p_7366 := Value.nil
                                      do
                                        let condv7367 ← (do
                                          let r ← (pure op_7365)
                                          let a0 ← (pure (Value.sym "fn*"))
                                          Clj.equivV r a0)
                                        let condb7368 ← Clj.asBool condv7367
                                        if condb7368 then
                                          do
                                            let a0 ← (pure context)
                                            let a1 ← (pure form)
                                            let a2 ← (pure name)
                                            FnExpr_parse call [a0, a1, a2]
                                        else
                                          do
                                            p_7366 := (← (do
                                              let a0 ← (pure op_7365)
                                              match a0 with
                                                | .sym "quote" => ConstantExprParser_new call []
                                                | .sym "do" => BodyExprParser_new call []
                                                | .sym "let*" => LetExprParser_new call []
                                                | .sym "loop*" => LetExprParser_new call []
                                                | .sym "if" => IfExprParser_new call []
                                                | .sym "monitor-enter" => MonitorEnterExprParser_new call []
                                                | .sym "monitor-exit" => MonitorExitExprParser_new call []
                                                | .sym "throw" => ThrowExprParser_new call []
                                                | _ => pure Value.nil))
                                            let condv7369 ← (do
                                              let a0 ← (pure p_7366)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb7370 ← Clj.asBool condv7369
                                            if condb7370 then
                                              do
                                                let r ← (pure p_7366)
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                call r "parse" [a0, a1]
                                            else
                                              do
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                InvokeExpr_parse call [a0, a1]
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
  partial def Compiler_macroexpand1 (call : Value → String → List Value → ARun Value) (args : List Value) : ARun Value := do
    if args.length != 1 then
      ARun.err (.arity "clojure.lang.Compiler/macroexpand1" args.length)
    else
      let x := args.getD 0 Value.nil
      do
        let condv7379 ← (do
          let x ← (pure x)
          let b ← Clj.isInstance x "clojure.lang.ISeq"
          pure (Value.bool b))
        let condb7380 ← Clj.asBool condv7379
        if condb7380 then
          do
            let form ← (pure x)
            do
              let op ← (do
                let a0 ← (pure form)
                Clj.firstV a0)
              do
                let condv7403 ← (do
                  let a0 ← (pure op)
                  Compiler_isSpecial call [a0])
                let condb7404 ← Clj.asBool condv7403
                if condb7404 then
                  pure x
                else
                  do
                    let v ← (do
                      let a0 ← (pure op)
                      Clj.externalV "unmodeled static: clojure.lang.Compiler/isMacro")
                    do
                      let condv7381 ← (do
                        let a0 ← (pure v)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7382 ← Clj.asBool condv7381
                      if condb7382 then
                        do
                          let _ ← (do
                            let a0 ← (pure v)
                            let a1 ← (pure form)
                            Clj.externalV "unmodeled static: clojure.lang.Compiler/checkSpecs")
                          do
                            let args ← (do
                              let a0 ← (pure form)
                              let a1 ← (do
                                let a0 ← (do
                                  let r ← (pure (Value.kw "LOCAL_ENV"))
                                  call r "get" [])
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
                                  let condv7387 ← ((do
                                    let andx7383 ← (do
                                    let a0 ← (pure tag)
                                    let b ← Clj.asBool a0
                                    pure (Value.bool b))
                                    let andp7384 ← Clj.asBool andx7383
                                    if andp7384 then
                                      (do
                                        let andy7385 ← (do
                                    let x ← (do
                                      let r ← (pure tag)
                                      let a0 ← (pure Value.nil)
                                      Clj.equivV r a0)
                                    let b ← Clj.asBool x
                                    pure (Value.bool (!b)))
                                        let andq7386 ← Clj.asBool andy7385
                                        pure (Value.bool andq7386))
                                    else pure (Value.bool false)))
                                  let condb7388 ← Clj.asBool condv7387
                                  if condb7388 then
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
                          let condv7389 ← (do
                            let x ← (pure op)
                            let b ← Clj.isInstance x "clojure.lang.Symbol"
                            pure (Value.bool b))
                          let condb7390 ← Clj.asBool condv7389
                          if condb7390 then
                            do
                              let sym ← (pure op)
                              do
                                let sname ← (do
                                  let r ← (pure sym)
                                  pure (Clj.symbolField r "name"))
                                do
                                  let condv7395 ← ((do
                                    let andx7391 ← (do
                                    let a0 ← (do
                                      let r ← (do
                                        let r ← (pure sym)
                                        pure (Clj.symbolField r "name"))
                                      let a0 ← (pure (Value.long 0))
                                      call r "charAt" [a0])
                                    let a1 ← (pure (Value.long 46))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let andp7392 ← Clj.asBool andx7391
                                    if andp7392 then
                                      (do
                                        let andy7393 ← (do
                                    let a0 ← (do
                                      let r ← (pure sym)
                                      pure (Clj.symbolField r "ns"))
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let andq7394 ← Clj.asBool andy7393
                                        pure (Value.bool andq7394))
                                    else pure (Value.bool false)))
                                  let condb7396 ← Clj.asBool condv7395
                                  if condb7396 then
                                    do
                                      let condv7399 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.externalV "unmodeled static: clojure.lang.RT/length")
                                        let a1 ← (pure (Value.long 2))
                                        Clj.lt a0 a1)
                                      let condb7400 ← Clj.asBool condv7399
                                      if condb7400 then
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
                                              let condv7397 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure target)
                                                  let a1 ← (pure (Value.bool false))
                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.HostExpr/maybeClass")
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb7398 ← Clj.asBool condv7397
                                              if condb7398 then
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
                                        call r "lastIndexOf" [a0])
                                      do
                                        let condv7401 ← (do
                                          let a0 ← (pure idx)
                                          let a1 ← (do
                                            let a0 ← (do
                                              let r ← (pure sname)
                                              Clj.javaCountV r)
                                            let a1 ← (pure (Value.long 1))
                                            Clj.intSub a0 a1)
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                        let condb7402 ← Clj.asBool condv7401
                                        if condb7402 then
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
          pure a0)
        do
          let condv7405 ← (do
            let a0 ← (pure exf)
            let a1 ← (pure form)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb7406 ← Clj.asBool condv7405
          if condb7406 then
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
          let condv7417 ← (do
            let a0 ← (do
              let r ← (pure sym)
              pure (Clj.symbolField r "ns"))
            let a1 ← (pure Value.nil)
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb7418 ← Clj.asBool condv7417
          if condb7418 then
            do
              let b ← (do
                let a0 ← (pure sym)
                Clj.ARun.referenceLocalV a0)
              do
                let condv7419 ← (do
                  let a0 ← (pure b)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                let condb7420 ← Clj.asBool condv7419
                if condb7420 then
                  do
                    let a0 ← (pure b)
                    let a1 ← (pure tag)
                    pure (Value.jobj "clojure.lang.Compiler.LocalBindingExpr" [("b", a0), ("tag", a1)])
                else
                  do
                    let o ← (do
                      let a0 ← (pure sym)
                      Clj.externalV "unmodeled static: clojure.lang.Compiler/resolve")
                    do
                      let condv7407 ← (do
                        let x ← (pure o)
                        let b ← Clj.isInstance x "clojure.lang.Var"
                        pure (Value.bool b))
                      let condb7408 ← Clj.asBool condv7407
                      if condb7408 then
                        do
                          let v ← (pure o)
                          do
                            let condv7411 ← (do
                              let a0 ← (do
                                let a0 ← (pure v)
                                Clj.externalV "unmodeled static: clojure.lang.Compiler/isMacro")
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let condb7412 ← Clj.asBool condv7411
                            if condb7412 then
                              Clj.externalV "Java throw at line None"
                            else
                              do
                                let condv7409 ← (do
                                  let a0 ← (do
                                    let a0 ← (do
                                      let r ← (pure v)
                                      pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                    Clj.getV a0 a1)
                                  let b ← Clj.asBool a0
                                  pure (Value.bool b))
                                let condb7410 ← Clj.asBool condv7409
                                if condb7410 then
                                  do
                                    let a0 ← (pure (Value.kw "EXPRESSION"))
                                    let a1 ← (do
                                      let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/QUOTE")
                                      let a1 ← (do
                                        let r ← (pure v)
                                        call r "get" [])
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
                          let condv7413 ← (do
                            let x ← (pure o)
                            let b ← Clj.isInstance x "java.lang.Class"
                            pure (Value.bool b))
                          let condb7414 ← Clj.asBool condv7413
                          if condb7414 then
                            do
                              let a0 ← (pure o)
                              ConstantExpr_new call [a0]
                          else
                            do
                              let condv7415 ← (do
                                let x ← (pure o)
                                let b ← Clj.isInstance x "clojure.lang.Symbol"
                                pure (Value.bool b))
                              let condb7416 ← Clj.asBool condv7415
                              if condb7416 then
                                Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                              else
                                Clj.externalV "Java throw at line None"
          else
            do
              let condv7425 ← ((do
                let andx7421 ← (do
                let a0 ← (do
                  let a0 ← (pure sym)
                  Clj.externalV "unmodeled static: clojure.lang.Compiler/namespaceFor")
                let a1 ← (pure Value.nil)
                pure (Value.bool (Clj.identicalV a0 a1)))
                let andp7422 ← Clj.asBool andx7421
                if andp7422 then
                  (do
                    let andy7423 ← (do
                let x ← (do
                  let a0 ← (do
                    let r ← (pure sym)
                    pure (Clj.symbolField r "name"))
                  Clj.externalV "unmodeled static: clojure.lang.Util/isPosDigit")
                let b ← Clj.asBool x
                pure (Value.bool (!b)))
                    let andq7424 ← Clj.asBool andy7423
                    pure (Value.bool andq7424))
                else pure (Value.bool false)))
              let condb7426 ← Clj.asBool condv7425
              if condb7426 then
                do
                  let nsSym ← (do
                    let a0 ← (do
                      let r ← (pure sym)
                      pure (Clj.symbolField r "ns"))
                    Clj.externalV "unmodeled static: clojure.lang.Symbol/intern")
                  do
                    let c ← (do
                      let a0 ← (pure nsSym)
                      let a1 ← (pure (Value.bool false))
                      Clj.externalV "unmodeled static: clojure.lang.Compiler.HostExpr/maybeClass")
                    do
                      let condv7427 ← (do
                        let a0 ← (pure c)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7428 ← Clj.asBool condv7427
                      if condb7428 then
                        do
                          let condv7429 ← (do
                            let a0 ← (do
                              let a0 ← (pure c)
                              let a1 ← (do
                                let r ← (pure sym)
                                pure (Clj.symbolField r "name"))
                              let a2 ← (pure (Value.bool true))
                              Clj.externalV "unmodeled static: clojure.lang.Reflector/getField")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb7430 ← Clj.asBool condv7429
                          if condb7430 then
                            do
                              let maybeOverloads ← (do
                                let a0 ← (pure c)
                                let a1 ← (do
                                  let r ← (pure sym)
                                  pure (Clj.symbolField r "name"))
                                let a2 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/STATIC")
                                Clj.externalV "unmodeled static: clojure.lang.Compiler.QualifiedMethodExpr/methodOverloads")
                              do
                                let condv7431 ← (do
                                  let r ← (pure maybeOverloads)
                                  Clj.listEmptyV r)
                                let condb7432 ← Clj.asBool condv7431
                                if condb7432 then
                                  Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticFieldExpr"
                                else
                                  Clj.externalV "unmodeled new: clojure.lang.Compiler.QualifiedMethodExpr"
                          else
                            Clj.externalV "unmodeled new: clojure.lang.Compiler.QualifiedMethodExpr"
                      else
                        do
                          let o ← (do
                            let a0 ← (pure sym)
                            Clj.externalV "unmodeled static: clojure.lang.Compiler/resolve")
                          do
                            let condv7407 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "clojure.lang.Var"
                              pure (Value.bool b))
                            let condb7408 ← Clj.asBool condv7407
                            if condb7408 then
                              do
                                let v ← (pure o)
                                do
                                  let condv7411 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure v)
                                      Clj.externalV "unmodeled static: clojure.lang.Compiler/isMacro")
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb7412 ← Clj.asBool condv7411
                                  if condb7412 then
                                    Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let condv7409 ← (do
                                        let a0 ← (do
                                          let a0 ← (do
                                            let r ← (pure v)
                                            pure Value.nil)
                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                          Clj.getV a0 a1)
                                        let b ← Clj.asBool a0
                                        pure (Value.bool b))
                                      let condb7410 ← Clj.asBool condv7409
                                      if condb7410 then
                                        do
                                          let a0 ← (pure (Value.kw "EXPRESSION"))
                                          let a1 ← (do
                                            let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/QUOTE")
                                            let a1 ← (do
                                              let r ← (pure v)
                                              call r "get" [])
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
                                let condv7413 ← (do
                                  let x ← (pure o)
                                  let b ← Clj.isInstance x "java.lang.Class"
                                  pure (Value.bool b))
                                let condb7414 ← Clj.asBool condv7413
                                if condb7414 then
                                  do
                                    let a0 ← (pure o)
                                    ConstantExpr_new call [a0]
                                else
                                  do
                                    let condv7415 ← (do
                                      let x ← (pure o)
                                      let b ← Clj.isInstance x "clojure.lang.Symbol"
                                      pure (Value.bool b))
                                    let condb7416 ← Clj.asBool condv7415
                                    if condb7416 then
                                      Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                                    else
                                      Clj.externalV "Java throw at line None"
              else
                do
                  let o ← (do
                    let a0 ← (pure sym)
                    Clj.externalV "unmodeled static: clojure.lang.Compiler/resolve")
                  do
                    let condv7407 ← (do
                      let x ← (pure o)
                      let b ← Clj.isInstance x "clojure.lang.Var"
                      pure (Value.bool b))
                    let condb7408 ← Clj.asBool condv7407
                    if condb7408 then
                      do
                        let v ← (pure o)
                        do
                          let condv7411 ← (do
                            let a0 ← (do
                              let a0 ← (pure v)
                              Clj.externalV "unmodeled static: clojure.lang.Compiler/isMacro")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb7412 ← Clj.asBool condv7411
                          if condb7412 then
                            Clj.externalV "Java throw at line None"
                          else
                            do
                              let condv7409 ← (do
                                let a0 ← (do
                                  let a0 ← (do
                                    let r ← (pure v)
                                    pure Value.nil)
                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                  Clj.getV a0 a1)
                                let b ← Clj.asBool a0
                                pure (Value.bool b))
                              let condb7410 ← Clj.asBool condv7409
                              if condb7410 then
                                do
                                  let a0 ← (pure (Value.kw "EXPRESSION"))
                                  let a1 ← (do
                                    let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/QUOTE")
                                    let a1 ← (do
                                      let r ← (pure v)
                                      call r "get" [])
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
                        let condv7413 ← (do
                          let x ← (pure o)
                          let b ← Clj.isInstance x "java.lang.Class"
                          pure (Value.bool b))
                        let condb7414 ← Clj.asBool condv7413
                        if condb7414 then
                          do
                            let a0 ← (pure o)
                            ConstantExpr_new call [a0]
                        else
                          do
                            let condv7415 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "clojure.lang.Symbol"
                              pure (Value.bool b))
                            let condb7416 ← Clj.asBool condv7415
                            if condb7416 then
                              Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                            else
                              Clj.externalV "Java throw at line None"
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
  | "clojure.lang.Compiler.LiteralExpr", "eval" => some (LiteralExpr_eval call recv args)
  | "clojure.lang.Compiler.NumberExpr", "val" => some (NumberExpr_val call recv args)
  | "clojure.lang.Compiler.ConstantExpr", "val" => some (ConstantExpr_val call recv args)
  | "clojure.lang.Compiler.ConstantExpr.Parser", "parse" => some (ConstantExprParser_parse call recv args)
  | "clojure.lang.Compiler.NilExpr", "val" => some (NilExpr_val call recv args)
  | "clojure.lang.Compiler.NilExpr", "emit" => some (NilExpr_emit call recv args)
  | "clojure.lang.Compiler.BooleanExpr", "val" => some (BooleanExpr_val call recv args)
  | "clojure.lang.Compiler.StringExpr", "val" => some (StringExpr_val call recv args)
  | "clojure.lang.Compiler.StringExpr", "emit" => some (StringExpr_emit call recv args)
  | "clojure.lang.Compiler.MonitorEnterExpr.Parser", "parse" => some (MonitorEnterExprParser_parse call recv args)
  | "clojure.lang.Compiler.MonitorExitExpr.Parser", "parse" => some (MonitorExitExprParser_parse call recv args)
  | "clojure.lang.Compiler.ThrowExpr.Parser", "parse" => some (ThrowExprParser_parse call recv args)
  | "clojure.lang.Compiler.MetaExpr", "eval" => some (MetaExpr_eval call recv args)
  | "clojure.lang.Compiler.IfExpr", "eval" => some (IfExpr_eval call recv args)
  | "clojure.lang.Compiler.IfExpr.Parser", "parse" => some (IfExprParser_parse call recv args)
  | "clojure.lang.Compiler.EmptyExpr", "eval" => some (EmptyExpr_eval call recv args)
  | "clojure.lang.Compiler.ListExpr", "eval" => some (ListExpr_eval call recv args)
  | "clojure.lang.Compiler.MapExpr", "eval" => some (MapExpr_eval call recv args)
  | "clojure.lang.Compiler.SetExpr", "eval" => some (SetExpr_eval call recv args)
  | "clojure.lang.Compiler.VectorExpr", "eval" => some (VectorExpr_eval call recv args)
  | "clojure.lang.Compiler.InvokeExpr", "eval" => some (InvokeExpr_eval call recv args)
  | "clojure.lang.Compiler.BodyExpr", "eval" => some (BodyExpr_eval call recv args)
  | "clojure.lang.Compiler.BodyExpr.Parser", "parse" => some (BodyExprParser_parse call recv args)
  | "clojure.lang.Compiler.BindingInit", "binding" => some (BindingInit_binding call recv args)
  | "clojure.lang.Compiler.BindingInit", "init" => some (BindingInit_init call recv args)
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
      | _ => ARun.err (.type "Java call on a non-object")

end CompilerAnalyzeGen
