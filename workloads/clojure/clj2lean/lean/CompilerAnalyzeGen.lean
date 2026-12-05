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
  partial def ThrowExprParser_parse (call : Value → String → List Value → ARun Value) (this : Value) (args : List Value) : ARun Value := do
    if args.length != 2 then
      ARun.err (.arity "clojure.lang.Compiler.ThrowExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let condv83 ← (do
          let a0 ← (pure context)
          let a1 ← (pure (Value.kw "EVAL"))
          pure (Value.bool (Clj.identicalV a0 a1)))
        let condb84 ← Clj.asBool condv83
        if condb84 then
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
            let condv85 ← (do
              let a0 ← (do
                let a0 ← (pure form)
                Clj.javaCountV a0)
              let a1 ← (pure (Value.long 1))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb86 ← Clj.asBool condv85
            if condb86 then
              Clj.externalV "Java throw at line None"
            else
              do
                let condv87 ← (do
                  let a0 ← (do
                    let a0 ← (pure form)
                    Clj.javaCountV a0)
                  let a1 ← (pure (Value.long 2))
                  Clj.gt a0 a1)
                let condb88 ← Clj.asBool condv87
                if condb88 then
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
          let condv91 ← (do
            let a0 ← (do
              let r ← (pure form)
              Clj.javaCountV r)
            let a1 ← (pure (Value.long 4))
            Clj.gt a0 a1)
          let condb92 ← Clj.asBool condv91
          if condb92 then
            Clj.externalV "Java throw at line None"
          else
            do
              let condv93 ← (do
                let a0 ← (do
                  let r ← (pure form)
                  Clj.javaCountV r)
                let a1 ← (pure (Value.long 3))
                Clj.lt a0 a1)
              let condb94 ← Clj.asBool condv93
              if condb94 then
                Clj.externalV "Java throw at line None"
              else
                do
                  let branch ← (pure (Value.jobj "clojure.lang.Compiler.PathNode" []))
                  do
                    let testexpr ← (do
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
                let condv105 ← ((do
                  let andx95 ← (do
                  let x ← (Clj.jfield this "testExpr")
                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticMethodExpr"
                  pure (Value.bool b))
                  let andp96 ← Clj.asBool andx95
                  if andp96 then
                    (do
                      let andy97 ← (do
                  let r ← (Clj.jfield this "testExpr")
                  call r "canEmitIntrinsicPredicate" [])
                      let andq98 ← Clj.asBool andy97
                      pure (Value.bool andq98))
                  else pure (Value.bool false)))
                let condb106 ← Clj.asBool condv105
                if condb106 then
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
                    let condv107 ← (do
                      let a0 ← (pure Value.nil)
                      let a1 ← (pure (Value.str "boolean"))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb108 ← Clj.asBool condv107
                    if condb108 then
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
                  let condv111 ← (pure emitUnboxed)
                  let condb112 ← Clj.asBool condv111
                  if condb112 then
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
                            let condv113 ← (pure emitUnboxed)
                            let condb114 ← Clj.asBool condv113
                            if condb114 then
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
          let condv119 ← ((do
            let andx115 ← (do
            let a0 ← (pure t)
            let a1 ← (pure Value.nil)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
            let andp116 ← Clj.asBool andx115
            if andp116 then
              (do
                let andy117 ← (do
            let a0 ← (pure t)
            let a1 ← (pure (Value.bool false))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
                let andq118 ← Clj.asBool andy117
                pure (Value.bool andq118))
            else pure (Value.bool false)))
          let condb120 ← Clj.asBool condv119
          if condb120 then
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
        let condv123 ← (do
          let x ← (Clj.jfield this "coll")
          let b ← Clj.isInstance x "clojure.lang.IPersistentList"
          pure (Value.bool b))
        let condb124 ← Clj.asBool condv123
        if condb124 then
          do
            let _ ← (do
              let a0 ← (pure (Value.str "clojure.lang.PersistentList"))
              let a1 ← (pure (Value.str "EMPTY"))
              let a2 ← (pure (Value.str "clojure.lang.PersistentList$EmptyList"))
              Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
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
        else
          do
            let condv125 ← (do
              let x ← (Clj.jfield this "coll")
              let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
              pure (Value.bool b))
            let condb126 ← Clj.asBool condv125
            if condb126 then
              do
                let _ ← (do
                  let a0 ← (pure (Value.str "clojure.lang.PersistentVector"))
                  let a1 ← (pure (Value.str "EMPTY"))
                  let a2 ← (pure (Value.str "clojure.lang.PersistentVector"))
                  Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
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
            else
              do
                let condv127 ← (do
                  let x ← (Clj.jfield this "coll")
                  let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                  pure (Value.bool b))
                let condb128 ← Clj.asBool condv127
                if condb128 then
                  do
                    let _ ← (do
                      let a0 ← (pure (Value.str "clojure.lang.PersistentArrayMap"))
                      let a1 ← (pure (Value.str "EMPTY"))
                      let a2 ← (pure (Value.str "clojure.lang.PersistentArrayMap"))
                      Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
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
                else
                  do
                    let condv129 ← (do
                      let x ← (Clj.jfield this "coll")
                      let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                      pure (Value.bool b))
                    let condb130 ← Clj.asBool condv129
                    if condb130 then
                      do
                        let _ ← (do
                          let a0 ← (pure (Value.str "clojure.lang.PersistentHashSet"))
                          let a1 ← (pure (Value.str "EMPTY"))
                          let a2 ← (pure (Value.str "clojure.lang.PersistentHashSet"))
                          Clj.ARun.asmInvoke "getStatic" [a0, a1, a2])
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
            let condv131 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "STATEMENT"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb132 ← Clj.asBool condv131
            if condb132 then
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
                let condv133 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb134 ← Clj.asBool condv133
                if condb134 then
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
                    let condv139 ← (do
                      let a0 ← (pure i)
                      let a1 ← (do
                        let r ← (Clj.jfield this "keyvals")
                        Clj.javaCountV r)
                      Clj.lt a0 a1)
                    let condb140 ← Clj.asBool condv139
                    if condb140 then
                      do
                        let k ← (do
                          let r ← (Clj.jfield this "keyvals")
                          let a0 ← (pure i)
                          Clj.vectorNthV r a0)
                        do
                          let condv135 ← (do
                            let x ← (pure k)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                            pure (Value.bool b))
                          let condb136 ← Clj.asBool condv135
                          if condb136 then
                            do
                              let kval ← (do
                                let r ← (pure k)
                                call r "eval" [])
                              do
                                let condv137 ← (do
                                  let r ← (pure constantKeys)
                                  let a0 ← (pure kval)
                                  Clj.containsV r a0)
                                let condb138 ← Clj.asBool condv137
                                if condb138 then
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
                  let condv151 ← ((do
                    let andx145 ← ((do
                    let andx141 ← (pure allKeysConstant)
                    let andp142 ← Clj.asBool andx141
                    if andp142 then
                      (do
                        let andy143 ← (pure allConstantKeysUnique)
                        let andq144 ← Clj.asBool andy143
                        pure (Value.bool andq144))
                    else pure (Value.bool false)))
                    let andp146 ← Clj.asBool andx145
                    if andp146 then
                      pure (Value.bool true)
                    else
                      (do
                        let andy147 ← (do
                    let a0 ← (do
                      let r ← (Clj.jfield this "keyvals")
                      Clj.javaCountV r)
                    let a1 ← (pure (Value.long 2))
                    Clj.lte a0 a1)
                        let andq148 ← Clj.asBool andy147
                        pure (Value.bool andq148))))
                  let condb152 ← Clj.asBool condv151
                  if condb152 then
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
                    let condv153 ← (do
                      let a0 ← (pure context)
                      let a1 ← (pure (Value.kw "STATEMENT"))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let condb154 ← Clj.asBool condv153
                    if condb154 then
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
                        let condv167 ← (do
                          let a0 ← (pure s)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb168 ← Clj.asBool condv167
                        if condb168 then
                          do
                            let e ← (do
                              let r ← (pure s)
                              Clj.firstV r)
                            do
                              let k ← (do
                                let a0 ← ((do
                                  let condx155 ← (do
                                  let a0 ← (pure context)
                                  let a1 ← (pure (Value.kw "EVAL"))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                  let condp156 ← Clj.asBool condx155
                                  if condp156 then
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
                                    let condx157 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let condp158 ← Clj.asBool condx157
                                    if condp158 then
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
                                      let condv161 ← (do
                                        let x ← (pure k)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                        pure (Value.bool b))
                                      let condb162 ← Clj.asBool condv161
                                      if condb162 then
                                        do
                                          let kval ← (do
                                            let r ← (pure k)
                                            call r "eval" [])
                                          do
                                            let condv163 ← (do
                                              let r ← (pure constantKeys)
                                              let a0 ← (pure kval)
                                              Clj.containsV r a0)
                                            let condb164 ← Clj.asBool condv163
                                            if condb164 then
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
                                        let condv165 ← (do
                                          let x ← (do
                                            let x ← (pure v)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                        let condb166 ← Clj.asBool condv165
                                        if condb166 then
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
                      let condv173 ← ((do
                        let andx169 ← (do
                        let x ← (pure form)
                        let b ← Clj.isInstance x "clojure.lang.IObj"
                        pure (Value.bool b))
                        let andp170 ← Clj.asBool andx169
                        if andp170 then
                          (do
                            let andy171 ← (do
                        let a0 ← (do
                          let r ← (pure form)
                          pure Value.nil)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let andq172 ← Clj.asBool andy171
                            pure (Value.bool andq172))
                        else pure (Value.bool false)))
                      let condb174 ← Clj.asBool condv173
                      if condb174 then
                        do
                          let a0 ← (pure ret)
                          let a1 ← (do
                            let a0 ← ((do
                              let condx175 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                              let condp176 ← Clj.asBool condx175
                              if condp176 then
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
                          let condv177 ← (pure keysConstant)
                          let condb178 ← Clj.asBool condv177
                          if condb178 then
                            do
                              let condv183 ← (do
                                let x ← (pure allConstantKeysUnique)
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb184 ← Clj.asBool condv183
                              if condb184 then
                                Clj.externalV "Java throw at line None"
                              else
                                do
                                  let condv179 ← (pure valsConstant)
                                  let condb180 ← Clj.asBool condv179
                                  if condb180 then
                                    do
                                      let mut m := (← (pure (Value.mapv [])))
                                      do
                                        let mut i := (← (pure (Value.long 0)))
                                        do
                                          let mut done2 := false
                                          while !done2 do
                                            do
                                              let condv181 ← (do
                                                let a0 ← (pure i)
                                                let a1 ← (do
                                                  let r ← (pure keyvals)
                                                  Clj.javaCountV r)
                                                Clj.lt a0 a1)
                                              let condb182 ← Clj.asBool condv181
                                              if condb182 then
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
                let condv185 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "keyvals")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb186 ← Clj.asBool condv185
                if condb186 then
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
            let condv187 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "STATEMENT"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb188 ← Clj.asBool condv187
            if condb188 then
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
                  let condv193 ← (do
                    let a0 ← (pure s)
                    let a1 ← (pure Value.nil)
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let condb194 ← Clj.asBool condv193
                  if condb194 then
                    do
                      let e ← (do
                        let r ← (pure s)
                        Clj.firstV r)
                      do
                        let expr ← (do
                          let a0 ← ((do
                            let condx189 ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "EVAL"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                            let condp190 ← Clj.asBool condx189
                            if condp190 then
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
                            let condv191 ← (do
                              let x ← (do
                                let x ← (pure expr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                pure (Value.bool b))
                              let b ← Clj.asBool x
                              pure (Value.bool (!b)))
                            let condb192 ← Clj.asBool condv191
                            if condb192 then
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
                let condv199 ← ((do
                  let andx195 ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let andp196 ← Clj.asBool andx195
                  if andp196 then
                    (do
                      let andy197 ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let andq198 ← Clj.asBool andy197
                      pure (Value.bool andq198))
                  else pure (Value.bool false)))
                let condb200 ← Clj.asBool condv199
                if condb200 then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let condx201 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp202 ← Clj.asBool condx201
                        if condp202 then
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
                    let condv203 ← (pure constant)
                    let condb204 ← Clj.asBool condv203
                    if condb204 then
                      do
                        let mut set := (← (pure (Value.setv [])))
                        do
                          let mut i := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let condv205 ← (do
                                  let a0 ← (pure i)
                                  let a1 ← (do
                                    let r ← (pure keys)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let condb206 ← Clj.asBool condv205
                                if condb206 then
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
                let condv207 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "keys")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb208 ← Clj.asBool condv207
                if condb208 then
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
        let condv211 ← (do
          let a0 ← (do
            let r ← (Clj.jfield this "args")
            Clj.javaCountV r)
          let a1 ← (pure (Value.long 32))
          Clj.lte a0 a1)
        let condb212 ← Clj.asBool condv211
        if condb212 then
          do
            let mut i := (← (pure (Value.long 0)))
            do
              let mut done1 := false
              while !done1 do
                do
                  let condv213 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (Clj.jfield this "args")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb214 ← Clj.asBool condv213
                  if condb214 then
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
          let condv215 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb216 ← Clj.asBool condv215
          if condb216 then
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
                  let condv221 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (pure form)
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb222 ← Clj.asBool condv221
                  if condb222 then
                    do
                      let v ← (do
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
                          let a0 ← (pure i)
                          Clj.vectorNthV r a0)
                        Compiler_analyze_2 call [a0, a1])
                      do
                        args := (← (do
                          let r ← (pure args)
                          let a0 ← (pure v)
                          Clj.conjV r a0))
                        do
                          let condv219 ← (do
                            let x ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                              pure (Value.bool b))
                            let b ← Clj.asBool x
                            pure (Value.bool (!b)))
                          let condb220 ← Clj.asBool condv219
                          if condb220 then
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
                let condv227 ← ((do
                  let andx223 ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let andp224 ← Clj.asBool andx223
                  if andp224 then
                    (do
                      let andy225 ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let andq226 ← Clj.asBool andy225
                      pure (Value.bool andq226))
                  else pure (Value.bool false)))
                let condb228 ← Clj.asBool condv227
                if condb228 then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let condx229 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let condp230 ← Clj.asBool condx229
                        if condp230 then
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
                    let condv231 ← (pure constant)
                    let condb232 ← Clj.asBool condv231
                    if condb232 then
                      do
                        let mut rv := (← (pure (Value.vec [])))
                        do
                          let mut i_233 := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let condv234 ← (do
                                  let a0 ← (pure i_233)
                                  let a1 ← (do
                                    let r ← (pure args)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let condb235 ← Clj.asBool condv234
                                if condb235 then
                                  do
                                    let ve ← (do
                                      let r ← (pure args)
                                      let a0 ← (pure i_233)
                                      Clj.vectorNthV r a0)
                                    do
                                      rv := (← (do
                                        let r ← (pure rv)
                                        let a0 ← (do
                                          let r ← (pure ve)
                                          call r "val" [])
                                        Clj.conjV r a0))
                                      do
                                        i_233 := (← (Clj.intAdd i_233 (Value.long 1)))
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
                let condv236 ← (do
                  let a0 ← (pure i)
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.lt a0 a1)
                let condb237 ← Clj.asBool condv236
                if condb237 then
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
              let condv238 ← (do
                let a0 ← (pure i)
                let a1 ← (do
                  let a0 ← (pure (Value.long 20))
                  let a1 ← (do
                    let r ← (Clj.jfield this "args")
                    Clj.javaCountV r)
                  Clj.minV a0 a1)
                Clj.lt a0 a1)
              let condb239 ← Clj.asBool condv238
              if condb239 then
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
          let condv246 ← (do
            let a0 ← (do
              let r ← (Clj.jfield this "args")
              Clj.javaCountV r)
            let a1 ← (pure (Value.long 20))
            Clj.gt a0 a1)
          let condb247 ← Clj.asBool condv246
          if condb247 then
            do
              let mut restArgs := (← (pure (Value.vec [])))
              do
                let mut i_248 := (← (pure (Value.long 20)))
                do
                  let mut done2 := false
                  while !done2 do
                    do
                      let condv249 ← (do
                        let a0 ← (pure i_248)
                        let a1 ← (do
                          let r ← (Clj.jfield this "args")
                          Clj.javaCountV r)
                        Clj.lt a0 a1)
                      let condb250 ← Clj.asBool condv249
                      if condb250 then
                        do
                          restArgs := (← (do
                            let r ← (pure restArgs)
                            let a0 ← (do
                              let r ← (Clj.jfield this "args")
                              let a0 ← (pure i_248)
                              Clj.vectorNthV r a0)
                            Clj.conjV r a0))
                          do
                            i_248 := (← (Clj.intAdd i_248 (Value.long 1)))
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
              let condv255 ← ((do
                let andx251 ← (Clj.jfield this "tailPosition")
                let andp252 ← Clj.asBool andx251
                if andp252 then
                  (do
                    let andy253 ← (do
                let x ← (do
                  let o ← (pure objx)
                  Clj.jfield o "canBeDirect")
                let b ← Clj.asBool x
                pure (Value.bool (!b)))
                    let andq254 ← Clj.asBool andy253
                    pure (Value.bool andq254))
                else pure (Value.bool false)))
              let condb256 ← Clj.asBool condv255
              if condb256 then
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
        let condv259 ← (Clj.jfield this "isProtocol")
        let condb260 ← Clj.asBool condv259
        if condb260 then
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
          let condv261 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "STATEMENT"))
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb262 ← Clj.asBool condv261
          if condb262 then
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
          let condv337 ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "EVAL"))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb338 ← Clj.asBool condv337
          if condb338 then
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
              let condv409 ← ((do
                let andx343 ← ((do
                let andx339 ← (do
                let x ← (pure fexpr)
                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                pure (Value.bool b))
                let andp340 ← Clj.asBool andx339
                if andp340 then
                  (do
                    let andy341 ← (do
                let r ← (do
                  let o ← (pure fexpr)
                  Clj.jfield o "var")
                let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/INSTANCE")
                Clj.equivV r a0)
                    let andq342 ← Clj.asBool andy341
                    pure (Value.bool andq342))
                else pure (Value.bool false)))
                let andp344 ← Clj.asBool andx343
                if andp344 then
                  (do
                    let andy345 ← (do
                let a0 ← (do
                  let a0 ← (pure form)
                  Clj.javaCountV a0)
                let a1 ← (pure (Value.long 3))
                pure (Value.bool (Clj.identicalV a0 a1)))
                    let andq346 ← Clj.asBool andy345
                    pure (Value.bool andq346))
                else pure (Value.bool false)))
              let condb410 ← Clj.asBool condv409
              if condb410 then
                do
                  let sexpr ← (do
                    let a0 ← (pure (Value.kw "EXPRESSION"))
                    let a1 ← (do
                      let a0 ← (pure form)
                      Clj.secondV a0)
                    Compiler_analyze_2 call [a0, a1])
                  do
                    let condv411 ← (do
                      let x ← (pure sexpr)
                      let b ← Clj.isInstance x "clojure.lang.Compiler.ConstantExpr"
                      pure (Value.bool b))
                    let condb412 ← Clj.asBool condv411
                    if condb412 then
                      do
                        let val ← (do
                          let r ← (pure sexpr)
                          call r "val" [])
                        do
                          let condv413 ← (do
                            let x ← (pure val)
                            let b ← Clj.isInstance x "java.lang.Class"
                            pure (Value.bool b))
                          let condb414 ← Clj.asBool condv413
                          if condb414 then
                            Clj.externalV "unmodeled new: clojure.lang.Compiler.InstanceOfExpr"
                          else
                            do
                              let condv395 ← ((do
                                let andx351 ← ((do
                                let andx347 ← (do
                                let a0 ← (pure (Value.bool false))
                                let b ← Clj.asBool a0
                                pure (Value.bool b))
                                let andp348 ← Clj.asBool andx347
                                if andp348 then
                                  (do
                                    let andy349 ← (do
                                let x ← (pure fexpr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                pure (Value.bool b))
                                    let andq350 ← Clj.asBool andy349
                                    pure (Value.bool andq350))
                                else pure (Value.bool false)))
                                let andp352 ← Clj.asBool andx351
                                if andp352 then
                                  (do
                                    let andy353 ← (do
                                let a0 ← (pure context)
                                let a1 ← (pure (Value.kw "EVAL"))
                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                    let andq354 ← Clj.asBool andy353
                                    pure (Value.bool andq354))
                                else pure (Value.bool false)))
                              let condb396 ← Clj.asBool condv395
                              if condb396 then
                                do
                                  let v ← (do
                                    let o ← (pure fexpr)
                                    Clj.jfield o "var")
                                  do
                                    let condv401 ← ((do
                                      let andx397 ← (do
                                      let x ← (do
                                        let r ← (pure v)
                                        call r "isDynamic" [])
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                      let andp398 ← Clj.asBool andx397
                                      if andp398 then
                                        (do
                                          let andy399 ← (do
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
                                          let andq400 ← Clj.asBool andy399
                                          pure (Value.bool andq400))
                                      else pure (Value.bool false)))
                                    let condb402 ← Clj.asBool condv401
                                    if condb402 then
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
                                                      let condx405 ← (do
                                                      let a0 ← (pure formtag)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let condp406 ← Clj.asBool condx405
                                                      if condp406 then
                                                        pure formtag
                                                      else
                                                        (do
                                                          let condx403 ← (do
                                                          let a0 ← (pure sigtag)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condp404 ← Clj.asBool condx403
                                                          if condp404 then
                                                            pure sigtag
                                                          else
                                                            pure vtag)))
                                                    let a3 ← (pure tailPosition)
                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                                  do
                                                    let condv407 ← (do
                                                      let a0 ← (pure ret)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb408 ← Clj.asBool condv407
                                                    if condb408 then
                                                      pure ret
                                                    else
                                                      do
                                                        let condv385 ← ((do
                                                          let andx355 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                          pure (Value.bool b))
                                                          let andp356 ← Clj.asBool andx355
                                                          if andp356 then
                                                            (do
                                                              let andy357 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (pure (Value.kw "EVAL"))
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let andq358 ← Clj.asBool andy357
                                                              pure (Value.bool andq358))
                                                          else pure (Value.bool false)))
                                                        let condb386 ← Clj.asBool condv385
                                                        if condb386 then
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
                                                                  let mut s_387 := (← (do
                                                                    let a0 ← (pure arglists)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done4 := false
                                                                    while !done4 do
                                                                      do
                                                                        let condv393 ← (do
                                                                          let a0 ← (pure s_387)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb394 ← Clj.asBool condv393
                                                                        if condb394 then
                                                                          do
                                                                            let mut args_388 := (← (do
                                                                              let r ← (pure s_387)
                                                                              Clj.firstV r))
                                                                            do
                                                                              let condv389 ← (do
                                                                                let a0 ← (do
                                                                                  let r ← (pure args_388)
                                                                                  Clj.javaCountV r)
                                                                                let a1 ← (pure arity)
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let condb390 ← Clj.asBool condv389
                                                                              if condb390 then
                                                                                do
                                                                                  let primc ← (pure Value.nil)
                                                                                  do
                                                                                    let condv391 ← (do
                                                                                      let a0 ← (pure primc)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb392 ← Clj.asBool condv391
                                                                                    if condb392 then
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
                                                                                  s_387 := (← (do
                                                                                    let r ← (pure s_387)
                                                                                    Clj.nextV r))
                                                                                  pure ()
                                                                        else
                                                                          done4 := true
                                                                  do
                                                                    let condv383 ← ((do
                                                                      let andx363 ← ((do
                                                                      let andx359 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                      pure (Value.bool b))
                                                                      let andp360 ← Clj.asBool andx359
                                                                      if andp360 then
                                                                        (do
                                                                          let andy361 ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure form)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 2))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andq362 ← Clj.asBool andy361
                                                                          pure (Value.bool andq362))
                                                                      else pure (Value.bool false)))
                                                                      let andp364 ← Clj.asBool andx363
                                                                      if andp364 then
                                                                        (do
                                                                          let andy365 ← (pure (Value.bool false))
                                                                          let andq366 ← Clj.asBool andy365
                                                                          pure (Value.bool andq366))
                                                                      else pure (Value.bool false)))
                                                                    let condb384 ← Clj.asBool condv383
                                                                    if condb384 then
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
                                                                        let mut args_367 := (← (pure (Value.vec [])))
                                                                        do
                                                                          let mut s_368 := (← (do
                                                                            let a0 ← (do
                                                                              let r ← (pure form)
                                                                              Clj.nextV r)
                                                                            Clj.seqV a0))
                                                                          do
                                                                            let mut done3 := false
                                                                            while !done3 do
                                                                              do
                                                                                let condv369 ← (do
                                                                                  let a0 ← (pure s_368)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let condb370 ← Clj.asBool condv369
                                                                                if condb370 then
                                                                                  do
                                                                                    args_367 := (← (do
                                                                                      let r ← (pure args_367)
                                                                                      let a0 ← (do
                                                                                        let a0 ← (pure context)
                                                                                        let a1 ← (do
                                                                                          let r ← (pure s_368)
                                                                                          Clj.firstV r)
                                                                                        Compiler_analyze_2 call [a0, a1])
                                                                                      Clj.conjV r a0))
                                                                                    do
                                                                                      s_368 := (← (do
                                                                                        let r ← (pure s_368)
                                                                                        Clj.nextV r))
                                                                                      pure ()
                                                                                else
                                                                                  done3 := true
                                                                          do
                                                                            let condv379 ← (do
                                                                              let x ← (pure fexpr)
                                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                              pure (Value.bool b))
                                                                            let condb380 ← Clj.asBool condv379
                                                                            if condb380 then
                                                                              do
                                                                                let condv381 ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args_367)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let condb382 ← Clj.asBool condv381
                                                                                if condb382 then
                                                                                  pure fexpr
                                                                                else
                                                                                  Clj.externalV "Java throw at line None"
                                                                            else
                                                                              do
                                                                                let condv371 ← (do
                                                                                  let x ← (pure fexpr)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                                  pure (Value.bool b))
                                                                                let condb372 ← Clj.asBool condv371
                                                                                if condb372 then
                                                                                  do
                                                                                    let qmexpr ← (pure fexpr)
                                                                                    do
                                                                                      let condv377 ← ((do
                                                                                        let andx373 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure qmexpr)
                                                                                          Clj.jfield o "kind")
                                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andp374 ← Clj.asBool andx373
                                                                                        if andp374 then
                                                                                          (do
                                                                                            let andy375 ← (do
                                                                                        let a0 ← (do
                                                                                          let a0 ← (pure args_367)
                                                                                          Clj.javaCountV a0)
                                                                                        let a1 ← (pure (Value.long 0))
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let andq376 ← Clj.asBool andy375
                                                                                            pure (Value.bool andq376))
                                                                                        else pure (Value.bool false)))
                                                                                      let condb378 ← Clj.asBool condv377
                                                                                      if condb378 then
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
                                                                                          let a6 ← (pure args_367)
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
                                                                                    let a5 ← (pure args_367)
                                                                                    let a6 ← (pure tailPosition)
                                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                        else
                                                          do
                                                            let condv383 ← ((do
                                                              let andx363 ← ((do
                                                              let andx359 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                              pure (Value.bool b))
                                                              let andp360 ← Clj.asBool andx359
                                                              if andp360 then
                                                                (do
                                                                  let andy361 ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure form)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 2))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andq362 ← Clj.asBool andy361
                                                                  pure (Value.bool andq362))
                                                              else pure (Value.bool false)))
                                                              let andp364 ← Clj.asBool andx363
                                                              if andp364 then
                                                                (do
                                                                  let andy365 ← (pure (Value.bool false))
                                                                  let andq366 ← Clj.asBool andy365
                                                                  pure (Value.bool andq366))
                                                              else pure (Value.bool false)))
                                                            let condb384 ← Clj.asBool condv383
                                                            if condb384 then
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
                                                                let mut args_367 := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut s_368 := (← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure form)
                                                                      Clj.nextV r)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done3 := false
                                                                    while !done3 do
                                                                      do
                                                                        let condv369 ← (do
                                                                          let a0 ← (pure s_368)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb370 ← Clj.asBool condv369
                                                                        if condb370 then
                                                                          do
                                                                            args_367 := (← (do
                                                                              let r ← (pure args_367)
                                                                              let a0 ← (do
                                                                                let a0 ← (pure context)
                                                                                let a1 ← (do
                                                                                  let r ← (pure s_368)
                                                                                  Clj.firstV r)
                                                                                Compiler_analyze_2 call [a0, a1])
                                                                              Clj.conjV r a0))
                                                                            do
                                                                              s_368 := (← (do
                                                                                let r ← (pure s_368)
                                                                                Clj.nextV r))
                                                                              pure ()
                                                                        else
                                                                          done3 := true
                                                                  do
                                                                    let condv379 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                      pure (Value.bool b))
                                                                    let condb380 ← Clj.asBool condv379
                                                                    if condb380 then
                                                                      do
                                                                        let condv381 ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args_367)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let condb382 ← Clj.asBool condv381
                                                                        if condb382 then
                                                                          pure fexpr
                                                                        else
                                                                          Clj.externalV "Java throw at line None"
                                                                    else
                                                                      do
                                                                        let condv371 ← (do
                                                                          let x ← (pure fexpr)
                                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                          pure (Value.bool b))
                                                                        let condb372 ← Clj.asBool condv371
                                                                        if condb372 then
                                                                          do
                                                                            let qmexpr ← (pure fexpr)
                                                                            do
                                                                              let condv377 ← ((do
                                                                                let andx373 ← (do
                                                                                let a0 ← (do
                                                                                  let o ← (pure qmexpr)
                                                                                  Clj.jfield o "kind")
                                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let andp374 ← Clj.asBool andx373
                                                                                if andp374 then
                                                                                  (do
                                                                                    let andy375 ← (do
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure args_367)
                                                                                  Clj.javaCountV a0)
                                                                                let a1 ← (pure (Value.long 0))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andq376 ← Clj.asBool andy375
                                                                                    pure (Value.bool andq376))
                                                                                else pure (Value.bool false)))
                                                                              let condb378 ← Clj.asBool condv377
                                                                              if condb378 then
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
                                                                                  let a6 ← (pure args_367)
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
                                                                            let a5 ← (pure args_367)
                                                                            let a6 ← (pure tailPosition)
                                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                    else
                                      do
                                        let condv385 ← ((do
                                          let andx355 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                          pure (Value.bool b))
                                          let andp356 ← Clj.asBool andx355
                                          if andp356 then
                                            (do
                                              let andy357 ← (do
                                          let a0 ← (pure context)
                                          let a1 ← (pure (Value.kw "EVAL"))
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let andq358 ← Clj.asBool andy357
                                              pure (Value.bool andq358))
                                          else pure (Value.bool false)))
                                        let condb386 ← Clj.asBool condv385
                                        if condb386 then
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
                                                  let mut s_387 := (← (do
                                                    let a0 ← (pure arglists)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done4 := false
                                                    while !done4 do
                                                      do
                                                        let condv393 ← (do
                                                          let a0 ← (pure s_387)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb394 ← Clj.asBool condv393
                                                        if condb394 then
                                                          do
                                                            let mut args_388 := (← (do
                                                              let r ← (pure s_387)
                                                              Clj.firstV r))
                                                            do
                                                              let condv389 ← (do
                                                                let a0 ← (do
                                                                  let r ← (pure args_388)
                                                                  Clj.javaCountV r)
                                                                let a1 ← (pure arity)
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let condb390 ← Clj.asBool condv389
                                                              if condb390 then
                                                                do
                                                                  let primc ← (pure Value.nil)
                                                                  do
                                                                    let condv391 ← (do
                                                                      let a0 ← (pure primc)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb392 ← Clj.asBool condv391
                                                                    if condb392 then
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
                                                                  s_387 := (← (do
                                                                    let r ← (pure s_387)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                        else
                                                          done4 := true
                                                  do
                                                    let condv383 ← ((do
                                                      let andx363 ← ((do
                                                      let andx359 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                      pure (Value.bool b))
                                                      let andp360 ← Clj.asBool andx359
                                                      if andp360 then
                                                        (do
                                                          let andy361 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure form)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 2))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andq362 ← Clj.asBool andy361
                                                          pure (Value.bool andq362))
                                                      else pure (Value.bool false)))
                                                      let andp364 ← Clj.asBool andx363
                                                      if andp364 then
                                                        (do
                                                          let andy365 ← (pure (Value.bool false))
                                                          let andq366 ← Clj.asBool andy365
                                                          pure (Value.bool andq366))
                                                      else pure (Value.bool false)))
                                                    let condb384 ← Clj.asBool condv383
                                                    if condb384 then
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
                                                        let mut args_367 := (← (pure (Value.vec [])))
                                                        do
                                                          let mut s_368 := (← (do
                                                            let a0 ← (do
                                                              let r ← (pure form)
                                                              Clj.nextV r)
                                                            Clj.seqV a0))
                                                          do
                                                            let mut done3 := false
                                                            while !done3 do
                                                              do
                                                                let condv369 ← (do
                                                                  let a0 ← (pure s_368)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb370 ← Clj.asBool condv369
                                                                if condb370 then
                                                                  do
                                                                    args_367 := (← (do
                                                                      let r ← (pure args_367)
                                                                      let a0 ← (do
                                                                        let a0 ← (pure context)
                                                                        let a1 ← (do
                                                                          let r ← (pure s_368)
                                                                          Clj.firstV r)
                                                                        Compiler_analyze_2 call [a0, a1])
                                                                      Clj.conjV r a0))
                                                                    do
                                                                      s_368 := (← (do
                                                                        let r ← (pure s_368)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                                else
                                                                  done3 := true
                                                          do
                                                            let condv379 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                              pure (Value.bool b))
                                                            let condb380 ← Clj.asBool condv379
                                                            if condb380 then
                                                              do
                                                                let condv381 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_367)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let condb382 ← Clj.asBool condv381
                                                                if condb382 then
                                                                  pure fexpr
                                                                else
                                                                  Clj.externalV "Java throw at line None"
                                                            else
                                                              do
                                                                let condv371 ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                  pure (Value.bool b))
                                                                let condb372 ← Clj.asBool condv371
                                                                if condb372 then
                                                                  do
                                                                    let qmexpr ← (pure fexpr)
                                                                    do
                                                                      let condv377 ← ((do
                                                                        let andx373 ← (do
                                                                        let a0 ← (do
                                                                          let o ← (pure qmexpr)
                                                                          Clj.jfield o "kind")
                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andp374 ← Clj.asBool andx373
                                                                        if andp374 then
                                                                          (do
                                                                            let andy375 ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure args_367)
                                                                          Clj.javaCountV a0)
                                                                        let a1 ← (pure (Value.long 0))
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let andq376 ← Clj.asBool andy375
                                                                            pure (Value.bool andq376))
                                                                        else pure (Value.bool false)))
                                                                      let condb378 ← Clj.asBool condv377
                                                                      if condb378 then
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
                                                                          let a6 ← (pure args_367)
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
                                                                    let a5 ← (pure args_367)
                                                                    let a6 ← (pure tailPosition)
                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                        else
                                          do
                                            let condv383 ← ((do
                                              let andx363 ← ((do
                                              let andx359 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                              pure (Value.bool b))
                                              let andp360 ← Clj.asBool andx359
                                              if andp360 then
                                                (do
                                                  let andy361 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure form)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 2))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let andq362 ← Clj.asBool andy361
                                                  pure (Value.bool andq362))
                                              else pure (Value.bool false)))
                                              let andp364 ← Clj.asBool andx363
                                              if andp364 then
                                                (do
                                                  let andy365 ← (pure (Value.bool false))
                                                  let andq366 ← Clj.asBool andy365
                                                  pure (Value.bool andq366))
                                              else pure (Value.bool false)))
                                            let condb384 ← Clj.asBool condv383
                                            if condb384 then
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
                                                let mut args_367 := (← (pure (Value.vec [])))
                                                do
                                                  let mut s_368 := (← (do
                                                    let a0 ← (do
                                                      let r ← (pure form)
                                                      Clj.nextV r)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done3 := false
                                                    while !done3 do
                                                      do
                                                        let condv369 ← (do
                                                          let a0 ← (pure s_368)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb370 ← Clj.asBool condv369
                                                        if condb370 then
                                                          do
                                                            args_367 := (← (do
                                                              let r ← (pure args_367)
                                                              let a0 ← (do
                                                                let a0 ← (pure context)
                                                                let a1 ← (do
                                                                  let r ← (pure s_368)
                                                                  Clj.firstV r)
                                                                Compiler_analyze_2 call [a0, a1])
                                                              Clj.conjV r a0))
                                                            do
                                                              s_368 := (← (do
                                                                let r ← (pure s_368)
                                                                Clj.nextV r))
                                                              pure ()
                                                        else
                                                          done3 := true
                                                  do
                                                    let condv379 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                      pure (Value.bool b))
                                                    let condb380 ← Clj.asBool condv379
                                                    if condb380 then
                                                      do
                                                        let condv381 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_367)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb382 ← Clj.asBool condv381
                                                        if condb382 then
                                                          pure fexpr
                                                        else
                                                          Clj.externalV "Java throw at line None"
                                                    else
                                                      do
                                                        let condv371 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                          pure (Value.bool b))
                                                        let condb372 ← Clj.asBool condv371
                                                        if condb372 then
                                                          do
                                                            let qmexpr ← (pure fexpr)
                                                            do
                                                              let condv377 ← ((do
                                                                let andx373 ← (do
                                                                let a0 ← (do
                                                                  let o ← (pure qmexpr)
                                                                  Clj.jfield o "kind")
                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andp374 ← Clj.asBool andx373
                                                                if andp374 then
                                                                  (do
                                                                    let andy375 ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args_367)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andq376 ← Clj.asBool andy375
                                                                    pure (Value.bool andq376))
                                                                else pure (Value.bool false)))
                                                              let condb378 ← Clj.asBool condv377
                                                              if condb378 then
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
                                                                  let a6 ← (pure args_367)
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
                                                            let a5 ← (pure args_367)
                                                            let a6 ← (pure tailPosition)
                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let condv385 ← ((do
                                    let andx355 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                    let andp356 ← Clj.asBool andx355
                                    if andp356 then
                                      (do
                                        let andy357 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let andq358 ← Clj.asBool andy357
                                        pure (Value.bool andq358))
                                    else pure (Value.bool false)))
                                  let condb386 ← Clj.asBool condv385
                                  if condb386 then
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
                                            let mut s_387 := (← (do
                                              let a0 ← (pure arglists)
                                              Clj.seqV a0))
                                            do
                                              let mut done4 := false
                                              while !done4 do
                                                do
                                                  let condv393 ← (do
                                                    let a0 ← (pure s_387)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb394 ← Clj.asBool condv393
                                                  if condb394 then
                                                    do
                                                      let mut args_388 := (← (do
                                                        let r ← (pure s_387)
                                                        Clj.firstV r))
                                                      do
                                                        let condv389 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_388)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure arity)
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb390 ← Clj.asBool condv389
                                                        if condb390 then
                                                          do
                                                            let primc ← (pure Value.nil)
                                                            do
                                                              let condv391 ← (do
                                                                let a0 ← (pure primc)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb392 ← Clj.asBool condv391
                                                              if condb392 then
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
                                                            s_387 := (← (do
                                                              let r ← (pure s_387)
                                                              Clj.nextV r))
                                                            pure ()
                                                  else
                                                    done4 := true
                                            do
                                              let condv383 ← ((do
                                                let andx363 ← ((do
                                                let andx359 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let andp360 ← Clj.asBool andx359
                                                if andp360 then
                                                  (do
                                                    let andy361 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andq362 ← Clj.asBool andy361
                                                    pure (Value.bool andq362))
                                                else pure (Value.bool false)))
                                                let andp364 ← Clj.asBool andx363
                                                if andp364 then
                                                  (do
                                                    let andy365 ← (pure (Value.bool false))
                                                    let andq366 ← Clj.asBool andy365
                                                    pure (Value.bool andq366))
                                                else pure (Value.bool false)))
                                              let condb384 ← Clj.asBool condv383
                                              if condb384 then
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
                                                  let mut args_367 := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s_368 := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done3 := false
                                                      while !done3 do
                                                        do
                                                          let condv369 ← (do
                                                            let a0 ← (pure s_368)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condb370 ← Clj.asBool condv369
                                                          if condb370 then
                                                            do
                                                              args_367 := (← (do
                                                                let r ← (pure args_367)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s_368)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s_368 := (← (do
                                                                  let r ← (pure s_368)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done3 := true
                                                    do
                                                      let condv379 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let condb380 ← Clj.asBool condv379
                                                      if condb380 then
                                                        do
                                                          let condv381 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_367)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let condb382 ← Clj.asBool condv381
                                                          if condb382 then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let condv371 ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let condb372 ← Clj.asBool condv371
                                                          if condb372 then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let condv377 ← ((do
                                                                  let andx373 ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andp374 ← Clj.asBool andx373
                                                                  if andp374 then
                                                                    (do
                                                                      let andy375 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_367)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let andq376 ← Clj.asBool andy375
                                                                      pure (Value.bool andq376))
                                                                  else pure (Value.bool false)))
                                                                let condb378 ← Clj.asBool condv377
                                                                if condb378 then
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
                                                                    let a6 ← (pure args_367)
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
                                                              let a5 ← (pure args_367)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let condv383 ← ((do
                                        let andx363 ← ((do
                                        let andx359 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let andp360 ← Clj.asBool andx359
                                        if andp360 then
                                          (do
                                            let andy361 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andq362 ← Clj.asBool andy361
                                            pure (Value.bool andq362))
                                        else pure (Value.bool false)))
                                        let andp364 ← Clj.asBool andx363
                                        if andp364 then
                                          (do
                                            let andy365 ← (pure (Value.bool false))
                                            let andq366 ← Clj.asBool andy365
                                            pure (Value.bool andq366))
                                        else pure (Value.bool false)))
                                      let condb384 ← Clj.asBool condv383
                                      if condb384 then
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
                                          let mut args_367 := (← (pure (Value.vec [])))
                                          do
                                            let mut s_368 := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done3 := false
                                              while !done3 do
                                                do
                                                  let condv369 ← (do
                                                    let a0 ← (pure s_368)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb370 ← Clj.asBool condv369
                                                  if condb370 then
                                                    do
                                                      args_367 := (← (do
                                                        let r ← (pure args_367)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s_368)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s_368 := (← (do
                                                          let r ← (pure s_368)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done3 := true
                                            do
                                              let condv379 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let condb380 ← Clj.asBool condv379
                                              if condb380 then
                                                do
                                                  let condv381 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_367)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb382 ← Clj.asBool condv381
                                                  if condb382 then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let condv371 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let condb372 ← Clj.asBool condv371
                                                  if condb372 then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let condv377 ← ((do
                                                          let andx373 ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andp374 ← Clj.asBool andx373
                                                          if andp374 then
                                                            (do
                                                              let andy375 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_367)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq376 ← Clj.asBool andy375
                                                              pure (Value.bool andq376))
                                                          else pure (Value.bool false)))
                                                        let condb378 ← Clj.asBool condv377
                                                        if condb378 then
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
                                                            let a6 ← (pure args_367)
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
                                                      let a5 ← (pure args_367)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                    else
                      do
                        let condv395 ← ((do
                          let andx351 ← ((do
                          let andx347 ← (do
                          let a0 ← (pure (Value.bool false))
                          let b ← Clj.asBool a0
                          pure (Value.bool b))
                          let andp348 ← Clj.asBool andx347
                          if andp348 then
                            (do
                              let andy349 ← (do
                          let x ← (pure fexpr)
                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                          pure (Value.bool b))
                              let andq350 ← Clj.asBool andy349
                              pure (Value.bool andq350))
                          else pure (Value.bool false)))
                          let andp352 ← Clj.asBool andx351
                          if andp352 then
                            (do
                              let andy353 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andq354 ← Clj.asBool andy353
                              pure (Value.bool andq354))
                          else pure (Value.bool false)))
                        let condb396 ← Clj.asBool condv395
                        if condb396 then
                          do
                            let v ← (do
                              let o ← (pure fexpr)
                              Clj.jfield o "var")
                            do
                              let condv401 ← ((do
                                let andx397 ← (do
                                let x ← (do
                                  let r ← (pure v)
                                  call r "isDynamic" [])
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                                let andp398 ← Clj.asBool andx397
                                if andp398 then
                                  (do
                                    let andy399 ← (do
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
                                    let andq400 ← Clj.asBool andy399
                                    pure (Value.bool andq400))
                                else pure (Value.bool false)))
                              let condb402 ← Clj.asBool condv401
                              if condb402 then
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
                                                let condx405 ← (do
                                                let a0 ← (pure formtag)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let condp406 ← Clj.asBool condx405
                                                if condp406 then
                                                  pure formtag
                                                else
                                                  (do
                                                    let condx403 ← (do
                                                    let a0 ← (pure sigtag)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condp404 ← Clj.asBool condx403
                                                    if condp404 then
                                                      pure sigtag
                                                    else
                                                      pure vtag)))
                                              let a3 ← (pure tailPosition)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                            do
                                              let condv407 ← (do
                                                let a0 ← (pure ret)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb408 ← Clj.asBool condv407
                                              if condb408 then
                                                pure ret
                                              else
                                                do
                                                  let condv385 ← ((do
                                                    let andx355 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                    pure (Value.bool b))
                                                    let andp356 ← Clj.asBool andx355
                                                    if andp356 then
                                                      (do
                                                        let andy357 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure (Value.kw "EVAL"))
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let andq358 ← Clj.asBool andy357
                                                        pure (Value.bool andq358))
                                                    else pure (Value.bool false)))
                                                  let condb386 ← Clj.asBool condv385
                                                  if condb386 then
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
                                                            let mut s_387 := (← (do
                                                              let a0 ← (pure arglists)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done4 := false
                                                              while !done4 do
                                                                do
                                                                  let condv393 ← (do
                                                                    let a0 ← (pure s_387)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb394 ← Clj.asBool condv393
                                                                  if condb394 then
                                                                    do
                                                                      let mut args_388 := (← (do
                                                                        let r ← (pure s_387)
                                                                        Clj.firstV r))
                                                                      do
                                                                        let condv389 ← (do
                                                                          let a0 ← (do
                                                                            let r ← (pure args_388)
                                                                            Clj.javaCountV r)
                                                                          let a1 ← (pure arity)
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let condb390 ← Clj.asBool condv389
                                                                        if condb390 then
                                                                          do
                                                                            let primc ← (pure Value.nil)
                                                                            do
                                                                              let condv391 ← (do
                                                                                let a0 ← (pure primc)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let condb392 ← Clj.asBool condv391
                                                                              if condb392 then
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
                                                                            s_387 := (← (do
                                                                              let r ← (pure s_387)
                                                                              Clj.nextV r))
                                                                            pure ()
                                                                  else
                                                                    done4 := true
                                                            do
                                                              let condv383 ← ((do
                                                                let andx363 ← ((do
                                                                let andx359 ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                pure (Value.bool b))
                                                                let andp360 ← Clj.asBool andx359
                                                                if andp360 then
                                                                  (do
                                                                    let andy361 ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure form)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 2))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andq362 ← Clj.asBool andy361
                                                                    pure (Value.bool andq362))
                                                                else pure (Value.bool false)))
                                                                let andp364 ← Clj.asBool andx363
                                                                if andp364 then
                                                                  (do
                                                                    let andy365 ← (pure (Value.bool false))
                                                                    let andq366 ← Clj.asBool andy365
                                                                    pure (Value.bool andq366))
                                                                else pure (Value.bool false)))
                                                              let condb384 ← Clj.asBool condv383
                                                              if condb384 then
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
                                                                  let mut args_367 := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut s_368 := (← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure form)
                                                                        Clj.nextV r)
                                                                      Clj.seqV a0))
                                                                    do
                                                                      let mut done3 := false
                                                                      while !done3 do
                                                                        do
                                                                          let condv369 ← (do
                                                                            let a0 ← (pure s_368)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let condb370 ← Clj.asBool condv369
                                                                          if condb370 then
                                                                            do
                                                                              args_367 := (← (do
                                                                                let r ← (pure args_367)
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (do
                                                                                    let r ← (pure s_368)
                                                                                    Clj.firstV r)
                                                                                  Compiler_analyze_2 call [a0, a1])
                                                                                Clj.conjV r a0))
                                                                              do
                                                                                s_368 := (← (do
                                                                                  let r ← (pure s_368)
                                                                                  Clj.nextV r))
                                                                                pure ()
                                                                          else
                                                                            done3 := true
                                                                    do
                                                                      let condv379 ← (do
                                                                        let x ← (pure fexpr)
                                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                        pure (Value.bool b))
                                                                      let condb380 ← Clj.asBool condv379
                                                                      if condb380 then
                                                                        do
                                                                          let condv381 ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args_367)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let condb382 ← Clj.asBool condv381
                                                                          if condb382 then
                                                                            pure fexpr
                                                                          else
                                                                            Clj.externalV "Java throw at line None"
                                                                      else
                                                                        do
                                                                          let condv371 ← (do
                                                                            let x ← (pure fexpr)
                                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                            pure (Value.bool b))
                                                                          let condb372 ← Clj.asBool condv371
                                                                          if condb372 then
                                                                            do
                                                                              let qmexpr ← (pure fexpr)
                                                                              do
                                                                                let condv377 ← ((do
                                                                                  let andx373 ← (do
                                                                                  let a0 ← (do
                                                                                    let o ← (pure qmexpr)
                                                                                    Clj.jfield o "kind")
                                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp374 ← Clj.asBool andx373
                                                                                  if andp374 then
                                                                                    (do
                                                                                      let andy375 ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args_367)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq376 ← Clj.asBool andy375
                                                                                      pure (Value.bool andq376))
                                                                                  else pure (Value.bool false)))
                                                                                let condb378 ← Clj.asBool condv377
                                                                                if condb378 then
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
                                                                                    let a6 ← (pure args_367)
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
                                                                              let a5 ← (pure args_367)
                                                                              let a6 ← (pure tailPosition)
                                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                  else
                                                    do
                                                      let condv383 ← ((do
                                                        let andx363 ← ((do
                                                        let andx359 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                        pure (Value.bool b))
                                                        let andp360 ← Clj.asBool andx359
                                                        if andp360 then
                                                          (do
                                                            let andy361 ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure form)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 2))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andq362 ← Clj.asBool andy361
                                                            pure (Value.bool andq362))
                                                        else pure (Value.bool false)))
                                                        let andp364 ← Clj.asBool andx363
                                                        if andp364 then
                                                          (do
                                                            let andy365 ← (pure (Value.bool false))
                                                            let andq366 ← Clj.asBool andy365
                                                            pure (Value.bool andq366))
                                                        else pure (Value.bool false)))
                                                      let condb384 ← Clj.asBool condv383
                                                      if condb384 then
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
                                                          let mut args_367 := (← (pure (Value.vec [])))
                                                          do
                                                            let mut s_368 := (← (do
                                                              let a0 ← (do
                                                                let r ← (pure form)
                                                                Clj.nextV r)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done3 := false
                                                              while !done3 do
                                                                do
                                                                  let condv369 ← (do
                                                                    let a0 ← (pure s_368)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb370 ← Clj.asBool condv369
                                                                  if condb370 then
                                                                    do
                                                                      args_367 := (← (do
                                                                        let r ← (pure args_367)
                                                                        let a0 ← (do
                                                                          let a0 ← (pure context)
                                                                          let a1 ← (do
                                                                            let r ← (pure s_368)
                                                                            Clj.firstV r)
                                                                          Compiler_analyze_2 call [a0, a1])
                                                                        Clj.conjV r a0))
                                                                      do
                                                                        s_368 := (← (do
                                                                          let r ← (pure s_368)
                                                                          Clj.nextV r))
                                                                        pure ()
                                                                  else
                                                                    done3 := true
                                                            do
                                                              let condv379 ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                pure (Value.bool b))
                                                              let condb380 ← Clj.asBool condv379
                                                              if condb380 then
                                                                do
                                                                  let condv381 ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args_367)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let condb382 ← Clj.asBool condv381
                                                                  if condb382 then
                                                                    pure fexpr
                                                                  else
                                                                    Clj.externalV "Java throw at line None"
                                                              else
                                                                do
                                                                  let condv371 ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                    pure (Value.bool b))
                                                                  let condb372 ← Clj.asBool condv371
                                                                  if condb372 then
                                                                    do
                                                                      let qmexpr ← (pure fexpr)
                                                                      do
                                                                        let condv377 ← ((do
                                                                          let andx373 ← (do
                                                                          let a0 ← (do
                                                                            let o ← (pure qmexpr)
                                                                            Clj.jfield o "kind")
                                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andp374 ← Clj.asBool andx373
                                                                          if andp374 then
                                                                            (do
                                                                              let andy375 ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args_367)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let andq376 ← Clj.asBool andy375
                                                                              pure (Value.bool andq376))
                                                                          else pure (Value.bool false)))
                                                                        let condb378 ← Clj.asBool condv377
                                                                        if condb378 then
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
                                                                            let a6 ← (pure args_367)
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
                                                                      let a5 ← (pure args_367)
                                                                      let a6 ← (pure tailPosition)
                                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let condv385 ← ((do
                                    let andx355 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                    let andp356 ← Clj.asBool andx355
                                    if andp356 then
                                      (do
                                        let andy357 ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let andq358 ← Clj.asBool andy357
                                        pure (Value.bool andq358))
                                    else pure (Value.bool false)))
                                  let condb386 ← Clj.asBool condv385
                                  if condb386 then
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
                                            let mut s_387 := (← (do
                                              let a0 ← (pure arglists)
                                              Clj.seqV a0))
                                            do
                                              let mut done4 := false
                                              while !done4 do
                                                do
                                                  let condv393 ← (do
                                                    let a0 ← (pure s_387)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb394 ← Clj.asBool condv393
                                                  if condb394 then
                                                    do
                                                      let mut args_388 := (← (do
                                                        let r ← (pure s_387)
                                                        Clj.firstV r))
                                                      do
                                                        let condv389 ← (do
                                                          let a0 ← (do
                                                            let r ← (pure args_388)
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure arity)
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condb390 ← Clj.asBool condv389
                                                        if condb390 then
                                                          do
                                                            let primc ← (pure Value.nil)
                                                            do
                                                              let condv391 ← (do
                                                                let a0 ← (pure primc)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let condb392 ← Clj.asBool condv391
                                                              if condb392 then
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
                                                            s_387 := (← (do
                                                              let r ← (pure s_387)
                                                              Clj.nextV r))
                                                            pure ()
                                                  else
                                                    done4 := true
                                            do
                                              let condv383 ← ((do
                                                let andx363 ← ((do
                                                let andx359 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let andp360 ← Clj.asBool andx359
                                                if andp360 then
                                                  (do
                                                    let andy361 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andq362 ← Clj.asBool andy361
                                                    pure (Value.bool andq362))
                                                else pure (Value.bool false)))
                                                let andp364 ← Clj.asBool andx363
                                                if andp364 then
                                                  (do
                                                    let andy365 ← (pure (Value.bool false))
                                                    let andq366 ← Clj.asBool andy365
                                                    pure (Value.bool andq366))
                                                else pure (Value.bool false)))
                                              let condb384 ← Clj.asBool condv383
                                              if condb384 then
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
                                                  let mut args_367 := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s_368 := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done3 := false
                                                      while !done3 do
                                                        do
                                                          let condv369 ← (do
                                                            let a0 ← (pure s_368)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let condb370 ← Clj.asBool condv369
                                                          if condb370 then
                                                            do
                                                              args_367 := (← (do
                                                                let r ← (pure args_367)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s_368)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s_368 := (← (do
                                                                  let r ← (pure s_368)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done3 := true
                                                    do
                                                      let condv379 ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let condb380 ← Clj.asBool condv379
                                                      if condb380 then
                                                        do
                                                          let condv381 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_367)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let condb382 ← Clj.asBool condv381
                                                          if condb382 then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let condv371 ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let condb372 ← Clj.asBool condv371
                                                          if condb372 then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let condv377 ← ((do
                                                                  let andx373 ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let andp374 ← Clj.asBool andx373
                                                                  if andp374 then
                                                                    (do
                                                                      let andy375 ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args_367)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let andq376 ← Clj.asBool andy375
                                                                      pure (Value.bool andq376))
                                                                  else pure (Value.bool false)))
                                                                let condb378 ← Clj.asBool condv377
                                                                if condb378 then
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
                                                                    let a6 ← (pure args_367)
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
                                                              let a5 ← (pure args_367)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let condv383 ← ((do
                                        let andx363 ← ((do
                                        let andx359 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let andp360 ← Clj.asBool andx359
                                        if andp360 then
                                          (do
                                            let andy361 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andq362 ← Clj.asBool andy361
                                            pure (Value.bool andq362))
                                        else pure (Value.bool false)))
                                        let andp364 ← Clj.asBool andx363
                                        if andp364 then
                                          (do
                                            let andy365 ← (pure (Value.bool false))
                                            let andq366 ← Clj.asBool andy365
                                            pure (Value.bool andq366))
                                        else pure (Value.bool false)))
                                      let condb384 ← Clj.asBool condv383
                                      if condb384 then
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
                                          let mut args_367 := (← (pure (Value.vec [])))
                                          do
                                            let mut s_368 := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done3 := false
                                              while !done3 do
                                                do
                                                  let condv369 ← (do
                                                    let a0 ← (pure s_368)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb370 ← Clj.asBool condv369
                                                  if condb370 then
                                                    do
                                                      args_367 := (← (do
                                                        let r ← (pure args_367)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s_368)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s_368 := (← (do
                                                          let r ← (pure s_368)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done3 := true
                                            do
                                              let condv379 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let condb380 ← Clj.asBool condv379
                                              if condb380 then
                                                do
                                                  let condv381 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_367)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb382 ← Clj.asBool condv381
                                                  if condb382 then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let condv371 ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let condb372 ← Clj.asBool condv371
                                                  if condb372 then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let condv377 ← ((do
                                                          let andx373 ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andp374 ← Clj.asBool andx373
                                                          if andp374 then
                                                            (do
                                                              let andy375 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args_367)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq376 ← Clj.asBool andy375
                                                              pure (Value.bool andq376))
                                                          else pure (Value.bool false)))
                                                        let condb378 ← Clj.asBool condv377
                                                        if condb378 then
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
                                                            let a6 ← (pure args_367)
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
                                                      let a5 ← (pure args_367)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let condv385 ← ((do
                              let andx355 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                              let andp356 ← Clj.asBool andx355
                              if andp356 then
                                (do
                                  let andy357 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let andq358 ← Clj.asBool andy357
                                  pure (Value.bool andq358))
                              else pure (Value.bool false)))
                            let condb386 ← Clj.asBool condv385
                            if condb386 then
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
                                      let mut s_387 := (← (do
                                        let a0 ← (pure arglists)
                                        Clj.seqV a0))
                                      do
                                        let mut done4 := false
                                        while !done4 do
                                          do
                                            let condv393 ← (do
                                              let a0 ← (pure s_387)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb394 ← Clj.asBool condv393
                                            if condb394 then
                                              do
                                                let mut args_388 := (← (do
                                                  let r ← (pure s_387)
                                                  Clj.firstV r))
                                                do
                                                  let condv389 ← (do
                                                    let a0 ← (do
                                                      let r ← (pure args_388)
                                                      Clj.javaCountV r)
                                                    let a1 ← (pure arity)
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb390 ← Clj.asBool condv389
                                                  if condb390 then
                                                    do
                                                      let primc ← (pure Value.nil)
                                                      do
                                                        let condv391 ← (do
                                                          let a0 ← (pure primc)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb392 ← Clj.asBool condv391
                                                        if condb392 then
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
                                                      s_387 := (← (do
                                                        let r ← (pure s_387)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              done4 := true
                                      do
                                        let condv383 ← ((do
                                          let andx363 ← ((do
                                          let andx359 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let andp360 ← Clj.asBool andx359
                                          if andp360 then
                                            (do
                                              let andy361 ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq362 ← Clj.asBool andy361
                                              pure (Value.bool andq362))
                                          else pure (Value.bool false)))
                                          let andp364 ← Clj.asBool andx363
                                          if andp364 then
                                            (do
                                              let andy365 ← (pure (Value.bool false))
                                              let andq366 ← Clj.asBool andy365
                                              pure (Value.bool andq366))
                                          else pure (Value.bool false)))
                                        let condb384 ← Clj.asBool condv383
                                        if condb384 then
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
                                            let mut args_367 := (← (pure (Value.vec [])))
                                            do
                                              let mut s_368 := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done3 := false
                                                while !done3 do
                                                  do
                                                    let condv369 ← (do
                                                      let a0 ← (pure s_368)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb370 ← Clj.asBool condv369
                                                    if condb370 then
                                                      do
                                                        args_367 := (← (do
                                                          let r ← (pure args_367)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s_368)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s_368 := (← (do
                                                            let r ← (pure s_368)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done3 := true
                                              do
                                                let condv379 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let condb380 ← Clj.asBool condv379
                                                if condb380 then
                                                  do
                                                    let condv381 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_367)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let condb382 ← Clj.asBool condv381
                                                    if condb382 then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let condv371 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let condb372 ← Clj.asBool condv371
                                                    if condb372 then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let condv377 ← ((do
                                                            let andx373 ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andp374 ← Clj.asBool andx373
                                                            if andp374 then
                                                              (do
                                                                let andy375 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_367)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andq376 ← Clj.asBool andy375
                                                                pure (Value.bool andq376))
                                                            else pure (Value.bool false)))
                                                          let condb378 ← Clj.asBool condv377
                                                          if condb378 then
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
                                                              let a6 ← (pure args_367)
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
                                                        let a5 ← (pure args_367)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let condv383 ← ((do
                                  let andx363 ← ((do
                                  let andx359 ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                  pure (Value.bool b))
                                  let andp360 ← Clj.asBool andx359
                                  if andp360 then
                                    (do
                                      let andy361 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure form)
                                    Clj.javaCountV a0)
                                  let a1 ← (pure (Value.long 2))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                      let andq362 ← Clj.asBool andy361
                                      pure (Value.bool andq362))
                                  else pure (Value.bool false)))
                                  let andp364 ← Clj.asBool andx363
                                  if andp364 then
                                    (do
                                      let andy365 ← (pure (Value.bool false))
                                      let andq366 ← Clj.asBool andy365
                                      pure (Value.bool andq366))
                                  else pure (Value.bool false)))
                                let condb384 ← Clj.asBool condv383
                                if condb384 then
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
                                    let mut args_367 := (← (pure (Value.vec [])))
                                    do
                                      let mut s_368 := (← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.seqV a0))
                                      do
                                        let mut done3 := false
                                        while !done3 do
                                          do
                                            let condv369 ← (do
                                              let a0 ← (pure s_368)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb370 ← Clj.asBool condv369
                                            if condb370 then
                                              do
                                                args_367 := (← (do
                                                  let r ← (pure args_367)
                                                  let a0 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let r ← (pure s_368)
                                                      Clj.firstV r)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.conjV r a0))
                                                do
                                                  s_368 := (← (do
                                                    let r ← (pure s_368)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
                                              done3 := true
                                      do
                                        let condv379 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                          pure (Value.bool b))
                                        let condb380 ← Clj.asBool condv379
                                        if condb380 then
                                          do
                                            let condv381 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_367)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb382 ← Clj.asBool condv381
                                            if condb382 then
                                              pure fexpr
                                            else
                                              Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv371 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                              pure (Value.bool b))
                                            let condb372 ← Clj.asBool condv371
                                            if condb372 then
                                              do
                                                let qmexpr ← (pure fexpr)
                                                do
                                                  let condv377 ← ((do
                                                    let andx373 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure qmexpr)
                                                      Clj.jfield o "kind")
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andp374 ← Clj.asBool andx373
                                                    if andp374 then
                                                      (do
                                                        let andy375 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_367)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let andq376 ← Clj.asBool andy375
                                                        pure (Value.bool andq376))
                                                    else pure (Value.bool false)))
                                                  let condb378 ← Clj.asBool condv377
                                                  if condb378 then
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
                                                      let a6 ← (pure args_367)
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
                                                let a5 ← (pure args_367)
                                                let a6 ← (pure tailPosition)
                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
              else
                do
                  let condv395 ← ((do
                    let andx351 ← ((do
                    let andx347 ← (do
                    let a0 ← (pure (Value.bool false))
                    let b ← Clj.asBool a0
                    pure (Value.bool b))
                    let andp348 ← Clj.asBool andx347
                    if andp348 then
                      (do
                        let andy349 ← (do
                    let x ← (pure fexpr)
                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                    pure (Value.bool b))
                        let andq350 ← Clj.asBool andy349
                        pure (Value.bool andq350))
                    else pure (Value.bool false)))
                    let andp352 ← Clj.asBool andx351
                    if andp352 then
                      (do
                        let andy353 ← (do
                    let a0 ← (pure context)
                    let a1 ← (pure (Value.kw "EVAL"))
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let andq354 ← Clj.asBool andy353
                        pure (Value.bool andq354))
                    else pure (Value.bool false)))
                  let condb396 ← Clj.asBool condv395
                  if condb396 then
                    do
                      let v ← (do
                        let o ← (pure fexpr)
                        Clj.jfield o "var")
                      do
                        let condv401 ← ((do
                          let andx397 ← (do
                          let x ← (do
                            let r ← (pure v)
                            call r "isDynamic" [])
                          let b ← Clj.asBool x
                          pure (Value.bool (!b)))
                          let andp398 ← Clj.asBool andx397
                          if andp398 then
                            (do
                              let andy399 ← (do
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
                              let andq400 ← Clj.asBool andy399
                              pure (Value.bool andq400))
                          else pure (Value.bool false)))
                        let condb402 ← Clj.asBool condv401
                        if condb402 then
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
                                          let condx405 ← (do
                                          let a0 ← (pure formtag)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let condp406 ← Clj.asBool condx405
                                          if condp406 then
                                            pure formtag
                                          else
                                            (do
                                              let condx403 ← (do
                                              let a0 ← (pure sigtag)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condp404 ← Clj.asBool condx403
                                              if condp404 then
                                                pure sigtag
                                              else
                                                pure vtag)))
                                        let a3 ← (pure tailPosition)
                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                      do
                                        let condv407 ← (do
                                          let a0 ← (pure ret)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb408 ← Clj.asBool condv407
                                        if condb408 then
                                          pure ret
                                        else
                                          do
                                            let condv385 ← ((do
                                              let andx355 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                              pure (Value.bool b))
                                              let andp356 ← Clj.asBool andx355
                                              if andp356 then
                                                (do
                                                  let andy357 ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (pure (Value.kw "EVAL"))
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let andq358 ← Clj.asBool andy357
                                                  pure (Value.bool andq358))
                                              else pure (Value.bool false)))
                                            let condb386 ← Clj.asBool condv385
                                            if condb386 then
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
                                                      let mut s_387 := (← (do
                                                        let a0 ← (pure arglists)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done4 := false
                                                        while !done4 do
                                                          do
                                                            let condv393 ← (do
                                                              let a0 ← (pure s_387)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb394 ← Clj.asBool condv393
                                                            if condb394 then
                                                              do
                                                                let mut args_388 := (← (do
                                                                  let r ← (pure s_387)
                                                                  Clj.firstV r))
                                                                do
                                                                  let condv389 ← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure args_388)
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure arity)
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let condb390 ← Clj.asBool condv389
                                                                  if condb390 then
                                                                    do
                                                                      let primc ← (pure Value.nil)
                                                                      do
                                                                        let condv391 ← (do
                                                                          let a0 ← (pure primc)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb392 ← Clj.asBool condv391
                                                                        if condb392 then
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
                                                                      s_387 := (← (do
                                                                        let r ← (pure s_387)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                            else
                                                              done4 := true
                                                      do
                                                        let condv383 ← ((do
                                                          let andx363 ← ((do
                                                          let andx359 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                          pure (Value.bool b))
                                                          let andp360 ← Clj.asBool andx359
                                                          if andp360 then
                                                            (do
                                                              let andy361 ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure form)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 2))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let andq362 ← Clj.asBool andy361
                                                              pure (Value.bool andq362))
                                                          else pure (Value.bool false)))
                                                          let andp364 ← Clj.asBool andx363
                                                          if andp364 then
                                                            (do
                                                              let andy365 ← (pure (Value.bool false))
                                                              let andq366 ← Clj.asBool andy365
                                                              pure (Value.bool andq366))
                                                          else pure (Value.bool false)))
                                                        let condb384 ← Clj.asBool condv383
                                                        if condb384 then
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
                                                            let mut args_367 := (← (pure (Value.vec [])))
                                                            do
                                                              let mut s_368 := (← (do
                                                                let a0 ← (do
                                                                  let r ← (pure form)
                                                                  Clj.nextV r)
                                                                Clj.seqV a0))
                                                              do
                                                                let mut done3 := false
                                                                while !done3 do
                                                                  do
                                                                    let condv369 ← (do
                                                                      let a0 ← (pure s_368)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb370 ← Clj.asBool condv369
                                                                    if condb370 then
                                                                      do
                                                                        args_367 := (← (do
                                                                          let r ← (pure args_367)
                                                                          let a0 ← (do
                                                                            let a0 ← (pure context)
                                                                            let a1 ← (do
                                                                              let r ← (pure s_368)
                                                                              Clj.firstV r)
                                                                            Compiler_analyze_2 call [a0, a1])
                                                                          Clj.conjV r a0))
                                                                        do
                                                                          s_368 := (← (do
                                                                            let r ← (pure s_368)
                                                                            Clj.nextV r))
                                                                          pure ()
                                                                    else
                                                                      done3 := true
                                                              do
                                                                let condv379 ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                  pure (Value.bool b))
                                                                let condb380 ← Clj.asBool condv379
                                                                if condb380 then
                                                                  do
                                                                    let condv381 ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args_367)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let condb382 ← Clj.asBool condv381
                                                                    if condb382 then
                                                                      pure fexpr
                                                                    else
                                                                      Clj.externalV "Java throw at line None"
                                                                else
                                                                  do
                                                                    let condv371 ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                      pure (Value.bool b))
                                                                    let condb372 ← Clj.asBool condv371
                                                                    if condb372 then
                                                                      do
                                                                        let qmexpr ← (pure fexpr)
                                                                        do
                                                                          let condv377 ← ((do
                                                                            let andx373 ← (do
                                                                            let a0 ← (do
                                                                              let o ← (pure qmexpr)
                                                                              Clj.jfield o "kind")
                                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let andp374 ← Clj.asBool andx373
                                                                            if andp374 then
                                                                              (do
                                                                                let andy375 ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args_367)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let andq376 ← Clj.asBool andy375
                                                                                pure (Value.bool andq376))
                                                                            else pure (Value.bool false)))
                                                                          let condb378 ← Clj.asBool condv377
                                                                          if condb378 then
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
                                                                              let a6 ← (pure args_367)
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
                                                                        let a5 ← (pure args_367)
                                                                        let a6 ← (pure tailPosition)
                                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                            else
                                              do
                                                let condv383 ← ((do
                                                  let andx363 ← ((do
                                                  let andx359 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                  pure (Value.bool b))
                                                  let andp360 ← Clj.asBool andx359
                                                  if andp360 then
                                                    (do
                                                      let andy361 ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure form)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 2))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let andq362 ← Clj.asBool andy361
                                                      pure (Value.bool andq362))
                                                  else pure (Value.bool false)))
                                                  let andp364 ← Clj.asBool andx363
                                                  if andp364 then
                                                    (do
                                                      let andy365 ← (pure (Value.bool false))
                                                      let andq366 ← Clj.asBool andy365
                                                      pure (Value.bool andq366))
                                                  else pure (Value.bool false)))
                                                let condb384 ← Clj.asBool condv383
                                                if condb384 then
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
                                                    let mut args_367 := (← (pure (Value.vec [])))
                                                    do
                                                      let mut s_368 := (← (do
                                                        let a0 ← (do
                                                          let r ← (pure form)
                                                          Clj.nextV r)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done3 := false
                                                        while !done3 do
                                                          do
                                                            let condv369 ← (do
                                                              let a0 ← (pure s_368)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb370 ← Clj.asBool condv369
                                                            if condb370 then
                                                              do
                                                                args_367 := (← (do
                                                                  let r ← (pure args_367)
                                                                  let a0 ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (do
                                                                      let r ← (pure s_368)
                                                                      Clj.firstV r)
                                                                    Compiler_analyze_2 call [a0, a1])
                                                                  Clj.conjV r a0))
                                                                do
                                                                  s_368 := (← (do
                                                                    let r ← (pure s_368)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                            else
                                                              done3 := true
                                                      do
                                                        let condv379 ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                          pure (Value.bool b))
                                                        let condb380 ← Clj.asBool condv379
                                                        if condb380 then
                                                          do
                                                            let condv381 ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args_367)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let condb382 ← Clj.asBool condv381
                                                            if condb382 then
                                                              pure fexpr
                                                            else
                                                              Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let condv371 ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                              pure (Value.bool b))
                                                            let condb372 ← Clj.asBool condv371
                                                            if condb372 then
                                                              do
                                                                let qmexpr ← (pure fexpr)
                                                                do
                                                                  let condv377 ← ((do
                                                                    let andx373 ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure qmexpr)
                                                                      Clj.jfield o "kind")
                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let andp374 ← Clj.asBool andx373
                                                                    if andp374 then
                                                                      (do
                                                                        let andy375 ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args_367)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andq376 ← Clj.asBool andy375
                                                                        pure (Value.bool andq376))
                                                                    else pure (Value.bool false)))
                                                                  let condb378 ← Clj.asBool condv377
                                                                  if condb378 then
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
                                                                      let a6 ← (pure args_367)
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
                                                                let a5 ← (pure args_367)
                                                                let a6 ← (pure tailPosition)
                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let condv385 ← ((do
                              let andx355 ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                              let andp356 ← Clj.asBool andx355
                              if andp356 then
                                (do
                                  let andy357 ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let andq358 ← Clj.asBool andy357
                                  pure (Value.bool andq358))
                              else pure (Value.bool false)))
                            let condb386 ← Clj.asBool condv385
                            if condb386 then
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
                                      let mut s_387 := (← (do
                                        let a0 ← (pure arglists)
                                        Clj.seqV a0))
                                      do
                                        let mut done4 := false
                                        while !done4 do
                                          do
                                            let condv393 ← (do
                                              let a0 ← (pure s_387)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb394 ← Clj.asBool condv393
                                            if condb394 then
                                              do
                                                let mut args_388 := (← (do
                                                  let r ← (pure s_387)
                                                  Clj.firstV r))
                                                do
                                                  let condv389 ← (do
                                                    let a0 ← (do
                                                      let r ← (pure args_388)
                                                      Clj.javaCountV r)
                                                    let a1 ← (pure arity)
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let condb390 ← Clj.asBool condv389
                                                  if condb390 then
                                                    do
                                                      let primc ← (pure Value.nil)
                                                      do
                                                        let condv391 ← (do
                                                          let a0 ← (pure primc)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let condb392 ← Clj.asBool condv391
                                                        if condb392 then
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
                                                      s_387 := (← (do
                                                        let r ← (pure s_387)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              done4 := true
                                      do
                                        let condv383 ← ((do
                                          let andx363 ← ((do
                                          let andx359 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let andp360 ← Clj.asBool andx359
                                          if andp360 then
                                            (do
                                              let andy361 ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq362 ← Clj.asBool andy361
                                              pure (Value.bool andq362))
                                          else pure (Value.bool false)))
                                          let andp364 ← Clj.asBool andx363
                                          if andp364 then
                                            (do
                                              let andy365 ← (pure (Value.bool false))
                                              let andq366 ← Clj.asBool andy365
                                              pure (Value.bool andq366))
                                          else pure (Value.bool false)))
                                        let condb384 ← Clj.asBool condv383
                                        if condb384 then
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
                                            let mut args_367 := (← (pure (Value.vec [])))
                                            do
                                              let mut s_368 := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done3 := false
                                                while !done3 do
                                                  do
                                                    let condv369 ← (do
                                                      let a0 ← (pure s_368)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let condb370 ← Clj.asBool condv369
                                                    if condb370 then
                                                      do
                                                        args_367 := (← (do
                                                          let r ← (pure args_367)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s_368)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s_368 := (← (do
                                                            let r ← (pure s_368)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done3 := true
                                              do
                                                let condv379 ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let condb380 ← Clj.asBool condv379
                                                if condb380 then
                                                  do
                                                    let condv381 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_367)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let condb382 ← Clj.asBool condv381
                                                    if condb382 then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let condv371 ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let condb372 ← Clj.asBool condv371
                                                    if condb372 then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let condv377 ← ((do
                                                            let andx373 ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let andp374 ← Clj.asBool andx373
                                                            if andp374 then
                                                              (do
                                                                let andy375 ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args_367)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let andq376 ← Clj.asBool andy375
                                                                pure (Value.bool andq376))
                                                            else pure (Value.bool false)))
                                                          let condb378 ← Clj.asBool condv377
                                                          if condb378 then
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
                                                              let a6 ← (pure args_367)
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
                                                        let a5 ← (pure args_367)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let condv383 ← ((do
                                  let andx363 ← ((do
                                  let andx359 ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                  pure (Value.bool b))
                                  let andp360 ← Clj.asBool andx359
                                  if andp360 then
                                    (do
                                      let andy361 ← (do
                                  let a0 ← (do
                                    let a0 ← (pure form)
                                    Clj.javaCountV a0)
                                  let a1 ← (pure (Value.long 2))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                      let andq362 ← Clj.asBool andy361
                                      pure (Value.bool andq362))
                                  else pure (Value.bool false)))
                                  let andp364 ← Clj.asBool andx363
                                  if andp364 then
                                    (do
                                      let andy365 ← (pure (Value.bool false))
                                      let andq366 ← Clj.asBool andy365
                                      pure (Value.bool andq366))
                                  else pure (Value.bool false)))
                                let condb384 ← Clj.asBool condv383
                                if condb384 then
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
                                    let mut args_367 := (← (pure (Value.vec [])))
                                    do
                                      let mut s_368 := (← (do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          Clj.nextV r)
                                        Clj.seqV a0))
                                      do
                                        let mut done3 := false
                                        while !done3 do
                                          do
                                            let condv369 ← (do
                                              let a0 ← (pure s_368)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb370 ← Clj.asBool condv369
                                            if condb370 then
                                              do
                                                args_367 := (← (do
                                                  let r ← (pure args_367)
                                                  let a0 ← (do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let r ← (pure s_368)
                                                      Clj.firstV r)
                                                    Compiler_analyze_2 call [a0, a1])
                                                  Clj.conjV r a0))
                                                do
                                                  s_368 := (← (do
                                                    let r ← (pure s_368)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
                                              done3 := true
                                      do
                                        let condv379 ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                          pure (Value.bool b))
                                        let condb380 ← Clj.asBool condv379
                                        if condb380 then
                                          do
                                            let condv381 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_367)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb382 ← Clj.asBool condv381
                                            if condb382 then
                                              pure fexpr
                                            else
                                              Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv371 ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                              pure (Value.bool b))
                                            let condb372 ← Clj.asBool condv371
                                            if condb372 then
                                              do
                                                let qmexpr ← (pure fexpr)
                                                do
                                                  let condv377 ← ((do
                                                    let andx373 ← (do
                                                    let a0 ← (do
                                                      let o ← (pure qmexpr)
                                                      Clj.jfield o "kind")
                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let andp374 ← Clj.asBool andx373
                                                    if andp374 then
                                                      (do
                                                        let andy375 ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args_367)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let andq376 ← Clj.asBool andy375
                                                        pure (Value.bool andq376))
                                                    else pure (Value.bool false)))
                                                  let condb378 ← Clj.asBool condv377
                                                  if condb378 then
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
                                                      let a6 ← (pure args_367)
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
                                                let a5 ← (pure args_367)
                                                let a6 ← (pure tailPosition)
                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                  else
                    do
                      let condv385 ← ((do
                        let andx355 ← (do
                        let x ← (pure fexpr)
                        let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                        pure (Value.bool b))
                        let andp356 ← Clj.asBool andx355
                        if andp356 then
                          (do
                            let andy357 ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let andq358 ← Clj.asBool andy357
                            pure (Value.bool andq358))
                        else pure (Value.bool false)))
                      let condb386 ← Clj.asBool condv385
                      if condb386 then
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
                                let mut s_387 := (← (do
                                  let a0 ← (pure arglists)
                                  Clj.seqV a0))
                                do
                                  let mut done4 := false
                                  while !done4 do
                                    do
                                      let condv393 ← (do
                                        let a0 ← (pure s_387)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb394 ← Clj.asBool condv393
                                      if condb394 then
                                        do
                                          let mut args_388 := (← (do
                                            let r ← (pure s_387)
                                            Clj.firstV r))
                                          do
                                            let condv389 ← (do
                                              let a0 ← (do
                                                let r ← (pure args_388)
                                                Clj.javaCountV r)
                                              let a1 ← (pure arity)
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                            let condb390 ← Clj.asBool condv389
                                            if condb390 then
                                              do
                                                let primc ← (pure Value.nil)
                                                do
                                                  let condv391 ← (do
                                                    let a0 ← (pure primc)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb392 ← Clj.asBool condv391
                                                  if condb392 then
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
                                                s_387 := (← (do
                                                  let r ← (pure s_387)
                                                  Clj.nextV r))
                                                pure ()
                                      else
                                        done4 := true
                                do
                                  let condv383 ← ((do
                                    let andx363 ← ((do
                                    let andx359 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                    pure (Value.bool b))
                                    let andp360 ← Clj.asBool andx359
                                    if andp360 then
                                      (do
                                        let andy361 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure form)
                                      Clj.javaCountV a0)
                                    let a1 ← (pure (Value.long 2))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let andq362 ← Clj.asBool andy361
                                        pure (Value.bool andq362))
                                    else pure (Value.bool false)))
                                    let andp364 ← Clj.asBool andx363
                                    if andp364 then
                                      (do
                                        let andy365 ← (pure (Value.bool false))
                                        let andq366 ← Clj.asBool andy365
                                        pure (Value.bool andq366))
                                    else pure (Value.bool false)))
                                  let condb384 ← Clj.asBool condv383
                                  if condb384 then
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
                                      let mut args_367 := (← (pure (Value.vec [])))
                                      do
                                        let mut s_368 := (← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.nextV r)
                                          Clj.seqV a0))
                                        do
                                          let mut done3 := false
                                          while !done3 do
                                            do
                                              let condv369 ← (do
                                                let a0 ← (pure s_368)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb370 ← Clj.asBool condv369
                                              if condb370 then
                                                do
                                                  args_367 := (← (do
                                                    let r ← (pure args_367)
                                                    let a0 ← (do
                                                      let a0 ← (pure context)
                                                      let a1 ← (do
                                                        let r ← (pure s_368)
                                                        Clj.firstV r)
                                                      Compiler_analyze_2 call [a0, a1])
                                                    Clj.conjV r a0))
                                                  do
                                                    s_368 := (← (do
                                                      let r ← (pure s_368)
                                                      Clj.nextV r))
                                                    pure ()
                                              else
                                                done3 := true
                                        do
                                          let condv379 ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                            pure (Value.bool b))
                                          let condb380 ← Clj.asBool condv379
                                          if condb380 then
                                            do
                                              let condv381 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure args_367)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 0))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let condb382 ← Clj.asBool condv381
                                              if condb382 then
                                                pure fexpr
                                              else
                                                Clj.externalV "Java throw at line None"
                                          else
                                            do
                                              let condv371 ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                pure (Value.bool b))
                                              let condb372 ← Clj.asBool condv371
                                              if condb372 then
                                                do
                                                  let qmexpr ← (pure fexpr)
                                                  do
                                                    let condv377 ← ((do
                                                      let andx373 ← (do
                                                      let a0 ← (do
                                                        let o ← (pure qmexpr)
                                                        Clj.jfield o "kind")
                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let andp374 ← Clj.asBool andx373
                                                      if andp374 then
                                                        (do
                                                          let andy375 ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args_367)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let andq376 ← Clj.asBool andy375
                                                          pure (Value.bool andq376))
                                                      else pure (Value.bool false)))
                                                    let condb378 ← Clj.asBool condv377
                                                    if condb378 then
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
                                                        let a6 ← (pure args_367)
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
                                                  let a5 ← (pure args_367)
                                                  let a6 ← (pure tailPosition)
                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                      else
                        do
                          let condv383 ← ((do
                            let andx363 ← ((do
                            let andx359 ← (do
                            let x ← (pure fexpr)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                            pure (Value.bool b))
                            let andp360 ← Clj.asBool andx359
                            if andp360 then
                              (do
                                let andy361 ← (do
                            let a0 ← (do
                              let a0 ← (pure form)
                              Clj.javaCountV a0)
                            let a1 ← (pure (Value.long 2))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                                let andq362 ← Clj.asBool andy361
                                pure (Value.bool andq362))
                            else pure (Value.bool false)))
                            let andp364 ← Clj.asBool andx363
                            if andp364 then
                              (do
                                let andy365 ← (pure (Value.bool false))
                                let andq366 ← Clj.asBool andy365
                                pure (Value.bool andq366))
                            else pure (Value.bool false)))
                          let condb384 ← Clj.asBool condv383
                          if condb384 then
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
                              let mut args_367 := (← (pure (Value.vec [])))
                              do
                                let mut s_368 := (← (do
                                  let a0 ← (do
                                    let r ← (pure form)
                                    Clj.nextV r)
                                  Clj.seqV a0))
                                do
                                  let mut done3 := false
                                  while !done3 do
                                    do
                                      let condv369 ← (do
                                        let a0 ← (pure s_368)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb370 ← Clj.asBool condv369
                                      if condb370 then
                                        do
                                          args_367 := (← (do
                                            let r ← (pure args_367)
                                            let a0 ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (do
                                                let r ← (pure s_368)
                                                Clj.firstV r)
                                              Compiler_analyze_2 call [a0, a1])
                                            Clj.conjV r a0))
                                          do
                                            s_368 := (← (do
                                              let r ← (pure s_368)
                                              Clj.nextV r))
                                            pure ()
                                      else
                                        done3 := true
                                do
                                  let condv379 ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                    pure (Value.bool b))
                                  let condb380 ← Clj.asBool condv379
                                  if condb380 then
                                    do
                                      let condv381 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure args_367)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 0))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                      let condb382 ← Clj.asBool condv381
                                      if condb382 then
                                        pure fexpr
                                      else
                                        Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let condv371 ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                        pure (Value.bool b))
                                      let condb372 ← Clj.asBool condv371
                                      if condb372 then
                                        do
                                          let qmexpr ← (pure fexpr)
                                          do
                                            let condv377 ← ((do
                                              let andx373 ← (do
                                              let a0 ← (do
                                                let o ← (pure qmexpr)
                                                Clj.jfield o "kind")
                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andp374 ← Clj.asBool andx373
                                              if andp374 then
                                                (do
                                                  let andy375 ← (do
                                              let a0 ← (do
                                                let a0 ← (pure args_367)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 0))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let andq376 ← Clj.asBool andy375
                                                  pure (Value.bool andq376))
                                              else pure (Value.bool false)))
                                            let condb378 ← Clj.asBool condv377
                                            if condb378 then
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
                                                let a6 ← (pure args_367)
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
                                          let a5 ← (pure args_367)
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
                  let condv415 ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (Clj.jfield this "args")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let condb416 ← Clj.asBool condv415
                  if condb416 then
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
            let condv2613 ← (do
              let a0 ← (pure context)
              let a1 ← (pure (Value.kw "LETFN_EXPRESSION"))
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb2614 ← Clj.asBool condv2613
            if condb2614 then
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
                        let condv3716 ← (do
                          let a0 ← (do
                            let r ← (do
                              let r ← (pure form)
                              Clj.firstV r)
                            pure Value.nil)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let condb3717 ← Clj.asBool condv3716
                        if condb3717 then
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
                              let condx3718 ← (do
                              let a0 ← (pure enclosingMethod)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let condp3719 ← Clj.asBool condx3718
                              if condp3719 then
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
                            let mut nm_3720 := (← (pure Value.nil))
                            do
                              let condv4267 ← (do
                                let x ← (do
                                  let a0 ← (pure form)
                                  Clj.secondV a0)
                                let b ← Clj.isInstance x "clojure.lang.Symbol"
                                pure (Value.bool b))
                              let condb4268 ← Clj.asBool condv4267
                              if condb4268 then
                                do
                                  nm_3720 := (← (do
                                    let a0 ← (pure form)
                                    Clj.secondV a0))
                                  do
                                    name := (← (do
                                      let a0 ← (do
                                        let a0 ← (do
                                          let r ← (pure nm_3720)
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
                                  let condv4269 ← (do
                                    let a0 ← (pure name)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                  let condb4270 ← Clj.asBool condv4269
                                  if condb4270 then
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
                                      let condv4271 ← (do
                                        let a0 ← (pure enclosingMethod)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let condb4272 ← Clj.asBool condv4271
                                      if condb4272 then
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
                                            let condv4545 ← (do
                                              let a0 ← (pure nm_3720)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb4546 ← Clj.asBool condv4545
                                            if condb4546 then
                                              do
                                                do
                                                  let v ← (do
                                                    let r ← (pure nm_3720)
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
                                              let condv4682 ← (do
                                                let x ← (do
                                                  let a0 ← (pure form)
                                                  Clj.secondV a0)
                                                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                pure (Value.bool b))
                                              let condb4683 ← Clj.asBool condv4682
                                              if condb4683 then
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
                                                    let mut methodArray_4684 := (← (do
                                                      let n ← (do
                                                        let a0 ← (pure (Value.long 20))
                                                        let a1 ← (pure (Value.long 1))
                                                        Clj.intAdd a0 a1)
                                                      let i ← Clj.asLong n
                                                      pure (Clj.jarrayNew i.toNat)))
                                                    do
                                                      let mut variadicMethod_4685 := (← (pure Value.nil))
                                                      do
                                                        let mut usesThis_4686 := (← (pure (Value.bool false)))
                                                        do
                                                          let mut s_4687 := (← (do
                                                            let a0 ← (pure form)
                                                            Clj.nextV a0))
                                                          do
                                                            let mut done218 := false
                                                            while !done218 do
                                                              do
                                                                let condv4706 ← (do
                                                                  let a0 ← (pure s_4687)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let condb4707 ← Clj.asBool condv4706
                                                                if condb4707 then
                                                                  do
                                                                    let f ← (do
                                                                      let a0 ← (pure fn)
                                                                      let a1 ← (do
                                                                        let a0 ← (pure s_4687)
                                                                        Clj.firstV a0)
                                                                      let a2 ← (pure rettag)
                                                                      FnMethod_parse call [a0, a1, a2])
                                                                    do
                                                                      let condv4696 ← (do
                                                                        let o ← (pure f)
                                                                        Clj.jfield o "usesThis")
                                                                      let condb4697 ← Clj.asBool condv4696
                                                                      if condb4697 then
                                                                        do
                                                                          usesThis_4686 := (← (pure (Value.bool true)))
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let condv4700 ← (do
                                                                          let r ← (pure f)
                                                                          let p ← Clj.jfield r "restParm"
                                                                          pure (Value.bool (!Clj.identicalV p Value.nil)))
                                                                        let condb4701 ← Clj.asBool condv4700
                                                                        if condb4701 then
                                                                          do
                                                                            let condv4702 ← (do
                                                                              let a0 ← (pure variadicMethod_4685)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb4703 ← Clj.asBool condv4702
                                                                            if condb4703 then
                                                                              do
                                                                                variadicMethod_4685 := (← (pure f))
                                                                                do
                                                                                  let condv4698 ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "prim")
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let condb4699 ← Clj.asBool condv4698
                                                                                  if condb4699 then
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
                                                                                    s_4687 := (← (do
                                                                                      let a0 ← (pure s_4687)
                                                                                      Clj.nextV a0))
                                                                                    pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                        else
                                                                          do
                                                                            let condv4704 ← (do
                                                                              let a0 ← (do
                                                                                let a ← (pure methodArray_4684)
                                                                                let i ← (do
                                                                                  let r ← (do
                                                                                    let o ← (pure f)
                                                                                    Clj.jfield o "reqParms")
                                                                                  Clj.javaCountV r)
                                                                                Clj.jarrayGet a i)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb4705 ← Clj.asBool condv4704
                                                                            if condb4705 then
                                                                              do
                                                                                methodArray_4684 := (← (do
                                                                                  let a ← (pure methodArray_4684)
                                                                                  let i ← (do
                                                                                    let r ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "reqParms")
                                                                                    Clj.javaCountV r)
                                                                                  let v ← (pure f)
                                                                                  Clj.jarraySet a i v))
                                                                                do
                                                                                  let condv4698 ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure f)
                                                                                      Clj.jfield o "prim")
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let condb4699 ← Clj.asBool condv4698
                                                                                  if condb4699 then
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
                                                                                    s_4687 := (← (do
                                                                                      let a0 ← (pure s_4687)
                                                                                      Clj.nextV a0))
                                                                                    pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  done218 := true
                                                          do
                                                            let condv4812 ← (do
                                                              let a0 ← (pure variadicMethod_4685)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let condb4813 ← Clj.asBool condv4812
                                                            if condb4813 then
                                                              do
                                                                let mut i_4814 := (← (do
                                                                  let a0 ← (do
                                                                    let r ← (do
                                                                      let o ← (pure variadicMethod_4685)
                                                                      Clj.jfield o "reqParms")
                                                                    Clj.javaCountV r)
                                                                  let a1 ← (pure (Value.long 1))
                                                                  Clj.intAdd a0 a1))
                                                                do
                                                                  let mut done224 := false
                                                                  while !done224 do
                                                                    do
                                                                      let condv4817 ← (do
                                                                        let a0 ← (pure i_4814)
                                                                        let a1 ← (pure (Value.long 20))
                                                                        Clj.lte a0 a1)
                                                                      let condb4818 ← Clj.asBool condv4817
                                                                      if condb4818 then
                                                                        do
                                                                          let condv4815 ← (do
                                                                            let a0 ← (do
                                                                              let a ← (pure methodArray_4684)
                                                                              let i ← (pure i_4814)
                                                                              Clj.jarrayGet a i)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let condb4816 ← Clj.asBool condv4815
                                                                          if condb4816 then
                                                                            do
                                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                                          else
                                                                            do
                                                                              i_4814 := (← (Clj.intAdd i_4814 (Value.long 1)))
                                                                              pure ()
                                                                      else
                                                                        done224 := true
                                                                do
                                                                  do
                                                                    let v ← ((do
                                                                      let andx4712 ← ((do
                                                                      let andx4708 ← (do
                                                                      let x ← (do
                                                                        let o ← (pure fn)
                                                                        Clj.jfield o "hasEnclosingMethod")
                                                                      let b ← Clj.asBool x
                                                                      pure (Value.bool (!b)))
                                                                      let andp4709 ← Clj.asBool andx4708
                                                                      if andp4709 then
                                                                        (do
                                                                          let andy4710 ← (do
                                                                      let a0 ← (do
                                                                        let r ← (do
                                                                          let o ← (pure fn)
                                                                          Clj.jfield o "closes")
                                                                        Clj.javaCountV r)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let andq4711 ← Clj.asBool andy4710
                                                                          pure (Value.bool andq4711))
                                                                      else pure (Value.bool false)))
                                                                      let andp4713 ← Clj.asBool andx4712
                                                                      if andp4713 then
                                                                        (do
                                                                          let andy4714 ← (do
                                                                      let x ← (pure usesThis_4686)
                                                                      let b ← Clj.asBool x
                                                                      pure (Value.bool (!b)))
                                                                          let andq4715 ← Clj.asBool andy4714
                                                                          pure (Value.bool andq4715))
                                                                      else pure (Value.bool false)))
                                                                    fn := (← (Clj.jset fn "canBeDirect" v))
                                                                  do
                                                                    let mut methods_4716 := (← (pure Value.nil))
                                                                    do
                                                                      let mut i_4717 := (← (pure (Value.long 0)))
                                                                      do
                                                                        let mut done219 := false
                                                                        while !done219 do
                                                                          do
                                                                            let condv4720 ← (do
                                                                              let a0 ← (pure i_4717)
                                                                              let a1 ← (do
                                                                                let o ← (pure methodArray_4684)
                                                                                Clj.jarrayLength o)
                                                                              Clj.lt a0 a1)
                                                                            let condb4721 ← Clj.asBool condv4720
                                                                            if condb4721 then
                                                                              do
                                                                                let condv4718 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (pure methodArray_4684)
                                                                                    let i ← (pure i_4717)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let condb4719 ← Clj.asBool condv4718
                                                                                if condb4719 then
                                                                                  do
                                                                                    methods_4716 := (← (do
                                                                                      let a0 ← (pure methods_4716)
                                                                                      let a1 ← (do
                                                                                        let a ← (pure methodArray_4684)
                                                                                        let i ← (pure i_4717)
                                                                                        Clj.jarrayGet a i)
                                                                                      Clj.conjV a0 a1))
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                                                                do
                                                                                  i_4717 := (← (Clj.intAdd i_4717 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              done219 := true
                                                                      do
                                                                        let condv4766 ← (do
                                                                          let a0 ← (pure variadicMethod_4685)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let condb4767 ← Clj.asBool condv4766
                                                                        if condb4767 then
                                                                          do
                                                                            methods_4716 := (← (do
                                                                              let a0 ← (pure methods_4716)
                                                                              let a1 ← (pure variadicMethod_4685)
                                                                              Clj.conjV a0 a1))
                                                                            pure ()
                                                                        else
                                                                          pure ()
                                                                        do
                                                                          let condv4787 ← (do
                                                                            let o ← (pure fn)
                                                                            Clj.jfield o "canBeDirect")
                                                                          let condb4788 ← Clj.asBool condv4787
                                                                          if condb4788 then
                                                                            do
                                                                              do
                                                                                let srcv ← (pure methods_4716)
                                                                                let xs223 ← Clj.seqList srcv
                                                                                let mut idx223 := 0
                                                                                while idx223 < xs223.length do
                                                                                  do
                                                                                    let fm := xs223.getD idx223 Value.nil
                                                                                    do
                                                                                      let condv4789 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure fm)
                                                                                          Clj.jfield o "locals")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                      let condb4790 ← Clj.asBool condv4789
                                                                                      if condb4790 then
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
                                                                                                  let condv4791 ← (do
                                                                                                    let o ← (pure lb)
                                                                                                    Clj.jfield o "isArg")
                                                                                                  let condb4792 ← Clj.asBool condv4791
                                                                                                  if condb4792 then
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
                                                                              let v ← (pure methods_4716)
                                                                              fn := (← (Clj.jset fn "methods" v))
                                                                            do
                                                                              do
                                                                                let v ← (pure variadicMethod_4685)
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
                                                                                              let mut fmeta_4793 := (← (pure Value.nil))
                                                                                              do
                                                                                                let condv4802 ← (do
                                                                                                  let a0 ← (pure fmeta_4793)
                                                                                                  let a1 ← (pure Value.nil)
                                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                                let condb4803 ← Clj.asBool condv4802
                                                                                                if condb4803 then
                                                                                                  do
                                                                                                    fmeta_4793 := (← (do
                                                                                                      let r ← (do
                                                                                                        let r ← (do
                                                                                                          let r ← (do
                                                                                                            let r ← (pure fmeta_4793)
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
                                                                                                        let a0 ← (pure fmeta_4793)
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
                                                                                                        let condv4808 ← (do
                                                                                                          let o ← (pure fn)
                                                                                                          Clj.jfield o "hasMeta")
                                                                                                        let condb4809 ← Clj.asBool condv4808
                                                                                                        if condb4809 then
                                                                                                          do
                                                                                                            let a0 ← (pure fn)
                                                                                                            let a1 ← (do
                                                                                                              let a0 ← ((do
                                                                                                                let condx4810 ← (do
                                                                                                                let a0 ← (pure context)
                                                                                                                let a1 ← (pure (Value.kw "EVAL"))
                                                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                                let condp4811 ← Clj.asBool condx4810
                                                                                                                if condp4811 then
                                                                                                                  pure context
                                                                                                                else
                                                                                                                  pure (Value.kw "EXPRESSION")))
                                                                                                              let a1 ← (pure fmeta_4793)
                                                                                                              MapExpr_parse call [a0, a1])
                                                                                                            MetaExpr_new call [a0, a1]
                                                                                                        else
                                                                                                          pure fn
                                                            else
                                                              do
                                                                do
                                                                  let v ← ((do
                                                                    let andx4712 ← ((do
                                                                    let andx4708 ← (do
                                                                    let x ← (do
                                                                      let o ← (pure fn)
                                                                      Clj.jfield o "hasEnclosingMethod")
                                                                    let b ← Clj.asBool x
                                                                    pure (Value.bool (!b)))
                                                                    let andp4709 ← Clj.asBool andx4708
                                                                    if andp4709 then
                                                                      (do
                                                                        let andy4710 ← (do
                                                                    let a0 ← (do
                                                                      let r ← (do
                                                                        let o ← (pure fn)
                                                                        Clj.jfield o "closes")
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let andq4711 ← Clj.asBool andy4710
                                                                        pure (Value.bool andq4711))
                                                                    else pure (Value.bool false)))
                                                                    let andp4713 ← Clj.asBool andx4712
                                                                    if andp4713 then
                                                                      (do
                                                                        let andy4714 ← (do
                                                                    let x ← (pure usesThis_4686)
                                                                    let b ← Clj.asBool x
                                                                    pure (Value.bool (!b)))
                                                                        let andq4715 ← Clj.asBool andy4714
                                                                        pure (Value.bool andq4715))
                                                                    else pure (Value.bool false)))
                                                                  fn := (← (Clj.jset fn "canBeDirect" v))
                                                                do
                                                                  let mut methods_4716 := (← (pure Value.nil))
                                                                  do
                                                                    let mut i_4717 := (← (pure (Value.long 0)))
                                                                    do
                                                                      let mut done219 := false
                                                                      while !done219 do
                                                                        do
                                                                          let condv4720 ← (do
                                                                            let a0 ← (pure i_4717)
                                                                            let a1 ← (do
                                                                              let o ← (pure methodArray_4684)
                                                                              Clj.jarrayLength o)
                                                                            Clj.lt a0 a1)
                                                                          let condb4721 ← Clj.asBool condv4720
                                                                          if condb4721 then
                                                                            do
                                                                              let condv4718 ← (do
                                                                                let a0 ← (do
                                                                                  let a ← (pure methodArray_4684)
                                                                                  let i ← (pure i_4717)
                                                                                  Clj.jarrayGet a i)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let condb4719 ← Clj.asBool condv4718
                                                                              if condb4719 then
                                                                                do
                                                                                  methods_4716 := (← (do
                                                                                    let a0 ← (pure methods_4716)
                                                                                    let a1 ← (do
                                                                                      let a ← (pure methodArray_4684)
                                                                                      let i ← (pure i_4717)
                                                                                      Clj.jarrayGet a i)
                                                                                    Clj.conjV a0 a1))
                                                                                  pure ()
                                                                              else
                                                                                pure ()
                                                                              do
                                                                                i_4717 := (← (Clj.intAdd i_4717 (Value.long 1)))
                                                                                pure ()
                                                                          else
                                                                            done219 := true
                                                                    do
                                                                      let condv4766 ← (do
                                                                        let a0 ← (pure variadicMethod_4685)
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let condb4767 ← Clj.asBool condv4766
                                                                      if condb4767 then
                                                                        do
                                                                          methods_4716 := (← (do
                                                                            let a0 ← (pure methods_4716)
                                                                            let a1 ← (pure variadicMethod_4685)
                                                                            Clj.conjV a0 a1))
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let condv4787 ← (do
                                                                          let o ← (pure fn)
                                                                          Clj.jfield o "canBeDirect")
                                                                        let condb4788 ← Clj.asBool condv4787
                                                                        if condb4788 then
                                                                          do
                                                                            do
                                                                              let srcv ← (pure methods_4716)
                                                                              let xs223 ← Clj.seqList srcv
                                                                              let mut idx223 := 0
                                                                              while idx223 < xs223.length do
                                                                                do
                                                                                  let fm := xs223.getD idx223 Value.nil
                                                                                  do
                                                                                    let condv4789 ← (do
                                                                                      let a0 ← (do
                                                                                        let o ← (pure fm)
                                                                                        Clj.jfield o "locals")
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb4790 ← Clj.asBool condv4789
                                                                                    if condb4790 then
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
                                                                                                let condv4791 ← (do
                                                                                                  let o ← (pure lb)
                                                                                                  Clj.jfield o "isArg")
                                                                                                let condb4792 ← Clj.asBool condv4791
                                                                                                if condb4792 then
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
                                                                            let v ← (pure methods_4716)
                                                                            fn := (← (Clj.jset fn "methods" v))
                                                                          do
                                                                            do
                                                                              let v ← (pure variadicMethod_4685)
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
                                                                                            let mut fmeta_4793 := (← (pure Value.nil))
                                                                                            do
                                                                                              let condv4802 ← (do
                                                                                                let a0 ← (pure fmeta_4793)
                                                                                                let a1 ← (pure Value.nil)
                                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                              let condb4803 ← Clj.asBool condv4802
                                                                                              if condb4803 then
                                                                                                do
                                                                                                  fmeta_4793 := (← (do
                                                                                                    let r ← (do
                                                                                                      let r ← (do
                                                                                                        let r ← (do
                                                                                                          let r ← (pure fmeta_4793)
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
                                                                                                      let a0 ← (pure fmeta_4793)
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
                                                                                                      let condv4808 ← (do
                                                                                                        let o ← (pure fn)
                                                                                                        Clj.jfield o "hasMeta")
                                                                                                      let condb4809 ← Clj.asBool condv4808
                                                                                                      if condb4809 then
                                                                                                        do
                                                                                                          let a0 ← (pure fn)
                                                                                                          let a1 ← (do
                                                                                                            let a0 ← ((do
                                                                                                              let condx4810 ← (do
                                                                                                              let a0 ← (pure context)
                                                                                                              let a1 ← (pure (Value.kw "EVAL"))
                                                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                              let condp4811 ← Clj.asBool condx4810
                                                                                                              if condp4811 then
                                                                                                                pure context
                                                                                                              else
                                                                                                                pure (Value.kw "EXPRESSION")))
                                                                                                            let a1 ← (pure fmeta_4793)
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
                          let condv5973 ← (do
                            let a0 ← (do
                              let o ← (pure method)
                              Clj.jfield o "prim")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb5974 ← Clj.asBool condv5973
                          if condb5974 then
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
                            let condv6553 ← (do
                              let x ← (pure rettag)
                              let b ← Clj.isInstance x "java.lang.String"
                              pure (Value.bool b))
                            let condb6554 ← Clj.asBool condv6553
                            if condb6554 then
                              do
                                rettag := (← (do
                                  let a0 ← (pure Value.nil)
                                  let a1 ← (pure rettag)
                                  Clj.externalV "unmodeled static: clojure.lang.Symbol/intern"))
                                pure ()
                            else
                              pure ()
                            do
                              let condv6843 ← (do
                                let x ← (do
                                  let x ← (pure rettag)
                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                  pure (Value.bool b))
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let condb6844 ← Clj.asBool condv6843
                              if condb6844 then
                                do
                                  rettag := (← (pure Value.nil))
                                  pure ()
                              else
                                pure ()
                              do
                                let condv6985 ← (do
                                  let a0 ← (pure rettag)
                                  let a1 ← (pure Value.nil)
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let condb6986 ← Clj.asBool condv6985
                                if condb6986 then
                                  do
                                    let retstr ← (do
                                      let r ← (pure rettag)
                                      pure (Clj.symbolField r "name"))
                                    do
                                      let condv6991 ← (do
                                        let x ← ((do
                                          let andx6987 ← (do
                                          let r ← (pure retstr)
                                          let a0 ← (pure (Value.str "long"))
                                          Clj.equivV r a0)
                                          let andp6988 ← Clj.asBool andx6987
                                          if andp6988 then
                                            pure (Value.bool true)
                                          else
                                            (do
                                              let andy6989 ← (do
                                          let r ← (pure retstr)
                                          let a0 ← (pure (Value.str "double"))
                                          Clj.equivV r a0)
                                              let andq6990 ← Clj.asBool andy6989
                                              pure (Value.bool andq6990))))
                                        let b ← Clj.asBool x
                                        pure (Value.bool (!b)))
                                      let condb6992 ← Clj.asBool condv6991
                                      if condb6992 then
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
                                    let condv7125 ← (pure (Value.bool false))
                                    let condb7126 ← Clj.asBool condv7125
                                    if condb7126 then
                                      do
                                        let condv7131 ← (do
                                          let x ← ((do
                                            let andx7127 ← (do
                                            let a0 ← (do
                                              let o ← (pure method)
                                              Clj.jfield o "retClass")
                                            let a1 ← (pure (Value.str "double"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                            let andp7128 ← Clj.asBool andx7127
                                            if andp7128 then
                                              pure (Value.bool true)
                                            else
                                              (do
                                                let andy7129 ← (do
                                            let a0 ← (do
                                              let o ← (pure method)
                                              Clj.jfield o "retClass")
                                            let a1 ← (pure (Value.str "long"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let andq7130 ← Clj.asBool andy7129
                                                pure (Value.bool andq7130))))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                        let condb7132 ← Clj.asBool condv7131
                                        if condb7132 then
                                          Clj.externalV "Java throw at line None"
                                        else
                                          do
                                            let condv7058 ← (do
                                              let a0 ← (do
                                                let o ← (pure objx)
                                                Clj.jfield o "thisName")
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb7059 ← Clj.asBool condv7058
                                            if condb7059 then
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
                                              let mut state_7060 := (← (pure (Value.kw "REQ")))
                                              do
                                                let mut argLocals_7061 := (← (pure (Value.vec [])))
                                                do
                                                  let argtypes ← (pure (Value.vec []))
                                                  do
                                                    let argclasses ← (pure (Value.vec []))
                                                    do
                                                      let mut i_7062 := (← (pure (Value.long 0)))
                                                      do
                                                        let mut done63 := false
                                                        while !done63 do
                                                          do
                                                            let condv7110 ← (do
                                                              let a0 ← (pure i_7062)
                                                              let a1 ← (do
                                                                let r ← (pure parms)
                                                                Clj.javaCountV r)
                                                              Clj.lt a0 a1)
                                                            let condb7111 ← Clj.asBool condv7110
                                                            if condb7111 then
                                                              do
                                                                let condv7108 ← (do
                                                                  let x ← (do
                                                                    let x ← (do
                                                                      let r ← (pure parms)
                                                                      let a0 ← (pure i_7062)
                                                                      Clj.vectorNthV r a0)
                                                                    let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool x
                                                                  pure (Value.bool (!b)))
                                                                let condb7109 ← Clj.asBool condv7108
                                                                if condb7109 then
                                                                  do
                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                else
                                                                  do
                                                                    let p ← (do
                                                                      let r ← (pure parms)
                                                                      let a0 ← (pure i_7062)
                                                                      Clj.vectorNthV r a0)
                                                                    do
                                                                      let condv7106 ← (do
                                                                        let a0 ← (do
                                                                          let r ← (pure p)
                                                                          pure (Clj.symbolField r "ns"))
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let condb7107 ← Clj.asBool condv7106
                                                                      if condb7107 then
                                                                        do
                                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                                      else
                                                                        do
                                                                          let condv7063 ← (do
                                                                            let r ← (pure p)
                                                                            let a0 ← (pure (Value.sym "&"))
                                                                            Clj.equivV r a0)
                                                                          let condb7064 ← Clj.asBool condv7063
                                                                          if condb7064 then
                                                                            do
                                                                              let condv7065 ← (do
                                                                                let a0 ← (pure state_7060)
                                                                                let a1 ← (pure (Value.kw "REQ"))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let condb7066 ← Clj.asBool condv7065
                                                                              if condb7066 then
                                                                                do
                                                                                  state_7060 := (← (pure (Value.kw "REST")))
                                                                                  do
                                                                                    i_7062 := (← (Clj.intAdd i_7062 (Value.long 1)))
                                                                                    pure ()
                                                                              else
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                          else
                                                                            do
                                                                              let mut pc_7067 := (← (pure Value.nil))
                                                                              do
                                                                                let condv7104 ← ((do
                                                                                  let andx7072 ← (pure (Value.bool false))
                                                                                  let andp7073 ← Clj.asBool andx7072
                                                                                  if andp7073 then
                                                                                    (do
                                                                                      let andy7074 ← (do
                                                                                  let x ← ((do
                                                                                    let andx7068 ← (do
                                                                                    let a0 ← (pure pc_7067)
                                                                                    let a1 ← (pure (Value.str "double"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7069 ← Clj.asBool andx7068
                                                                                    if andp7069 then
                                                                                      pure (Value.bool true)
                                                                                    else
                                                                                      (do
                                                                                        let andy7070 ← (do
                                                                                    let a0 ← (pure pc_7067)
                                                                                    let a1 ← (pure (Value.str "long"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andq7071 ← Clj.asBool andy7070
                                                                                        pure (Value.bool andq7071))))
                                                                                  let b ← Clj.asBool x
                                                                                  pure (Value.bool (!b)))
                                                                                      let andq7075 ← Clj.asBool andy7074
                                                                                      pure (Value.bool andq7075))
                                                                                  else pure (Value.bool false)))
                                                                                let condb7105 ← Clj.asBool condv7104
                                                                                if condb7105 then
                                                                                  do
                                                                                    let _ ← (Clj.externalV "Java throw at line None")
                                                                                else
                                                                                  do
                                                                                    let condv7102 ← ((do
                                                                                      let andx7076 ← (do
                                                                                      let a0 ← (pure state_7060)
                                                                                      let a1 ← (pure (Value.kw "REST"))
                                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andp7077 ← Clj.asBool andx7076
                                                                                      if andp7077 then
                                                                                        (do
                                                                                          let andy7078 ← (do
                                                                                      let a0 ← (pure Value.nil)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                          let andq7079 ← Clj.asBool andy7078
                                                                                          pure (Value.bool andq7079))
                                                                                      else pure (Value.bool false)))
                                                                                    let condb7103 ← Clj.asBool condv7102
                                                                                    if condb7103 then
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                                    else
                                                                                      do
                                                                                        let condv7100 ← ((do
                                                                                          let andx7080 ← (do
                                                                                          let a0 ← (pure state_7060)
                                                                                          let a1 ← (pure (Value.kw "REST"))
                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let andp7081 ← Clj.asBool andx7080
                                                                                          if andp7081 then
                                                                                            (do
                                                                                              let andy7082 ← (do
                                                                                          let a0 ← (do
                                                                                            let o ← (pure method)
                                                                                            Clj.jfield o "prim")
                                                                                          let a1 ← (pure Value.nil)
                                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                              let andq7083 ← Clj.asBool andy7082
                                                                                              pure (Value.bool andq7083))
                                                                                          else pure (Value.bool false)))
                                                                                        let condb7101 ← Clj.asBool condv7100
                                                                                        if condb7101 then
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                        else
                                                                                          do
                                                                                            let condv7091 ← (do
                                                                                              let a0 ← (pure state_7060)
                                                                                              let a1 ← (pure (Value.kw "REST"))
                                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let condb7092 ← Clj.asBool condv7091
                                                                                            if condb7092 then
                                                                                              do
                                                                                                pc_7067 := (← (pure (Value.str "clojure.lang.ISeq")))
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
                                                                                                  let a0 ← (pure pc_7067)
                                                                                                  Clj.conjV r a0)
                                                                                                do
                                                                                                  let lb ← ((do
                                                                                                    let condx7095 ← (pure (Value.bool false))
                                                                                                    let condp7096 ← Clj.asBool condx7095
                                                                                                    if condp7096 then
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
                                                                                                          let condx7093 ← (do
                                                                                                          let a0 ← (pure state_7060)
                                                                                                          let a1 ← (pure (Value.kw "REST"))
                                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                          let condp7094 ← Clj.asBool condx7093
                                                                                                          if condp7094 then
                                                                                                            Clj.externalV "unmodeled static field: clojure.lang.Compiler/ISEQ"
                                                                                                          else
                                                                                                            pure Value.nil))
                                                                                                        let a2 ← (pure Value.nil)
                                                                                                        let a3 ← (pure (Value.bool true))
                                                                                                        Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                                                                  do
                                                                                                    argLocals_7061 := (← (do
                                                                                                      let r ← (pure argLocals_7061)
                                                                                                      let a0 ← (pure lb)
                                                                                                      Clj.conjV r a0))
                                                                                                    do
                                                                                                      let switchv7097 ← (pure state_7060)
                                                                                                      let labelv7098 ← (pure (Value.kw "REST"))
                                                                                                      let labelv7099 ← (pure (Value.kw "REQ"))
                                                                                                      if Clj.identicalV switchv7097 labelv7099 then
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
                                                                                                        if Clj.identicalV switchv7097 labelv7098 then
                                                                                                          do
                                                                                                            do
                                                                                                              let v ← (pure lb)
                                                                                                              method := (← (Clj.jset method "restParm" v))
                                                                                                            do
                                                                                                              state_7060 := (← (pure (Value.kw "DONE")))
                                                                                                              pure ()
                                                                                                        else
                                                                                                          if false then
                                                                                                            do
                                                                                                              let _ ← (Clj.externalV "Java throw at line None")
                                                                                                          else
                                                                                                            do
                                                                                                              i_7062 := (← (Clj.intAdd i_7062 (Value.long 1)))
                                                                                                              pure ()
                                                                                                      do
                                                                                                        i_7062 := (← (Clj.intAdd i_7062 (Value.long 1)))
                                                                                                        pure ()
                                                            else
                                                              done63 := true
                                                      do
                                                        let condv7123 ← (do
                                                          let a0 ← (do
                                                            let r ← (do
                                                              let o ← (pure method)
                                                              Clj.jfield o "reqParms")
                                                            Clj.javaCountV r)
                                                          let a1 ← (pure (Value.long 20))
                                                          Clj.gt a0 a1)
                                                        let condb7124 ← Clj.asBool condv7123
                                                        if condb7124 then
                                                          Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let _ ← (do
                                                              let a0 ← (pure argLocals_7061)
                                                              pure Value.nil)
                                                            do
                                                              do
                                                                let v ← (pure argLocals_7061)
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
                                                                    let condv7112 ← (do
                                                                      let a0 ← (do
                                                                        let o ← (pure method)
                                                                        Clj.jfield o "prim")
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb7113 ← Clj.asBool condv7112
                                                                    if condb7113 then
                                                                      do
                                                                        let mut i_7114 := (← (pure (Value.long 0)))
                                                                        do
                                                                          let mut done64 := false
                                                                          while !done64 do
                                                                            do
                                                                              let condv7121 ← (do
                                                                                let a0 ← (pure i_7114)
                                                                                let a1 ← (do
                                                                                  let o ← (do
                                                                                    let o ← (pure method)
                                                                                    Clj.jfield o "argclasses")
                                                                                  Clj.jarrayLength o)
                                                                                Clj.lt a0 a1)
                                                                              let condb7122 ← Clj.asBool condv7121
                                                                              if condb7122 then
                                                                                do
                                                                                  let condv7119 ← ((do
                                                                                    let andx7115 ← (do
                                                                                    let a0 ← (do
                                                                                      let a ← (do
                                                                                        let o ← (pure method)
                                                                                        Clj.jfield o "argclasses")
                                                                                      let i ← (pure i_7114)
                                                                                      Clj.jarrayGet a i)
                                                                                    let a1 ← (pure (Value.str "long"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7116 ← Clj.asBool andx7115
                                                                                    if andp7116 then
                                                                                      pure (Value.bool true)
                                                                                    else
                                                                                      (do
                                                                                        let andy7117 ← (do
                                                                                    let a0 ← (do
                                                                                      let a ← (do
                                                                                        let o ← (pure method)
                                                                                        Clj.jfield o "argclasses")
                                                                                      let i ← (pure i_7114)
                                                                                      Clj.jarrayGet a i)
                                                                                    let a1 ← (pure (Value.str "double"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andq7118 ← Clj.asBool andy7117
                                                                                        pure (Value.bool andq7118))))
                                                                                  let condb7120 ← Clj.asBool condv7119
                                                                                  if condb7120 then
                                                                                    do
                                                                                      let _ ← (Clj.ARun.getAndIncLocalNum)
                                                                                      pure ()
                                                                                  else
                                                                                    pure ()
                                                                                  do
                                                                                    i_7114 := (← (Clj.intAdd i_7114 (Value.long 1)))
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
                                          let condv7058 ← (do
                                            let a0 ← (do
                                              let o ← (pure objx)
                                              Clj.jfield o "thisName")
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let condb7059 ← Clj.asBool condv7058
                                          if condb7059 then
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
                                            let mut state_7060 := (← (pure (Value.kw "REQ")))
                                            do
                                              let mut argLocals_7061 := (← (pure (Value.vec [])))
                                              do
                                                let argtypes ← (pure (Value.vec []))
                                                do
                                                  let argclasses ← (pure (Value.vec []))
                                                  do
                                                    let mut i_7062 := (← (pure (Value.long 0)))
                                                    do
                                                      let mut done63 := false
                                                      while !done63 do
                                                        do
                                                          let condv7110 ← (do
                                                            let a0 ← (pure i_7062)
                                                            let a1 ← (do
                                                              let r ← (pure parms)
                                                              Clj.javaCountV r)
                                                            Clj.lt a0 a1)
                                                          let condb7111 ← Clj.asBool condv7110
                                                          if condb7111 then
                                                            do
                                                              let condv7108 ← (do
                                                                let x ← (do
                                                                  let x ← (do
                                                                    let r ← (pure parms)
                                                                    let a0 ← (pure i_7062)
                                                                    Clj.vectorNthV r a0)
                                                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                  pure (Value.bool b))
                                                                let b ← Clj.asBool x
                                                                pure (Value.bool (!b)))
                                                              let condb7109 ← Clj.asBool condv7108
                                                              if condb7109 then
                                                                do
                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                              else
                                                                do
                                                                  let p ← (do
                                                                    let r ← (pure parms)
                                                                    let a0 ← (pure i_7062)
                                                                    Clj.vectorNthV r a0)
                                                                  do
                                                                    let condv7106 ← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure p)
                                                                        pure (Clj.symbolField r "ns"))
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let condb7107 ← Clj.asBool condv7106
                                                                    if condb7107 then
                                                                      do
                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                    else
                                                                      do
                                                                        let condv7063 ← (do
                                                                          let r ← (pure p)
                                                                          let a0 ← (pure (Value.sym "&"))
                                                                          Clj.equivV r a0)
                                                                        let condb7064 ← Clj.asBool condv7063
                                                                        if condb7064 then
                                                                          do
                                                                            let condv7065 ← (do
                                                                              let a0 ← (pure state_7060)
                                                                              let a1 ← (pure (Value.kw "REQ"))
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let condb7066 ← Clj.asBool condv7065
                                                                            if condb7066 then
                                                                              do
                                                                                state_7060 := (← (pure (Value.kw "REST")))
                                                                                do
                                                                                  i_7062 := (← (Clj.intAdd i_7062 (Value.long 1)))
                                                                                  pure ()
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java throw at line None")
                                                                        else
                                                                          do
                                                                            let mut pc_7067 := (← (pure Value.nil))
                                                                            do
                                                                              let condv7104 ← ((do
                                                                                let andx7072 ← (pure (Value.bool false))
                                                                                let andp7073 ← Clj.asBool andx7072
                                                                                if andp7073 then
                                                                                  (do
                                                                                    let andy7074 ← (do
                                                                                let x ← ((do
                                                                                  let andx7068 ← (do
                                                                                  let a0 ← (pure pc_7067)
                                                                                  let a1 ← (pure (Value.str "double"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp7069 ← Clj.asBool andx7068
                                                                                  if andp7069 then
                                                                                    pure (Value.bool true)
                                                                                  else
                                                                                    (do
                                                                                      let andy7070 ← (do
                                                                                  let a0 ← (pure pc_7067)
                                                                                  let a1 ← (pure (Value.str "long"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq7071 ← Clj.asBool andy7070
                                                                                      pure (Value.bool andq7071))))
                                                                                let b ← Clj.asBool x
                                                                                pure (Value.bool (!b)))
                                                                                    let andq7075 ← Clj.asBool andy7074
                                                                                    pure (Value.bool andq7075))
                                                                                else pure (Value.bool false)))
                                                                              let condb7105 ← Clj.asBool condv7104
                                                                              if condb7105 then
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                              else
                                                                                do
                                                                                  let condv7102 ← ((do
                                                                                    let andx7076 ← (do
                                                                                    let a0 ← (pure state_7060)
                                                                                    let a1 ← (pure (Value.kw "REST"))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let andp7077 ← Clj.asBool andx7076
                                                                                    if andp7077 then
                                                                                      (do
                                                                                        let andy7078 ← (do
                                                                                    let a0 ← (pure Value.nil)
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                        let andq7079 ← Clj.asBool andy7078
                                                                                        pure (Value.bool andq7079))
                                                                                    else pure (Value.bool false)))
                                                                                  let condb7103 ← Clj.asBool condv7102
                                                                                  if condb7103 then
                                                                                    do
                                                                                      let _ ← (Clj.externalV "Java throw at line None")
                                                                                  else
                                                                                    do
                                                                                      let condv7100 ← ((do
                                                                                        let andx7080 ← (do
                                                                                        let a0 ← (pure state_7060)
                                                                                        let a1 ← (pure (Value.kw "REST"))
                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let andp7081 ← Clj.asBool andx7080
                                                                                        if andp7081 then
                                                                                          (do
                                                                                            let andy7082 ← (do
                                                                                        let a0 ← (do
                                                                                          let o ← (pure method)
                                                                                          Clj.jfield o "prim")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                            let andq7083 ← Clj.asBool andy7082
                                                                                            pure (Value.bool andq7083))
                                                                                        else pure (Value.bool false)))
                                                                                      let condb7101 ← Clj.asBool condv7100
                                                                                      if condb7101 then
                                                                                        do
                                                                                          let _ ← (Clj.externalV "Java throw at line None")
                                                                                      else
                                                                                        do
                                                                                          let condv7091 ← (do
                                                                                            let a0 ← (pure state_7060)
                                                                                            let a1 ← (pure (Value.kw "REST"))
                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let condb7092 ← Clj.asBool condv7091
                                                                                          if condb7092 then
                                                                                            do
                                                                                              pc_7067 := (← (pure (Value.str "clojure.lang.ISeq")))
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
                                                                                                let a0 ← (pure pc_7067)
                                                                                                Clj.conjV r a0)
                                                                                              do
                                                                                                let lb ← ((do
                                                                                                  let condx7095 ← (pure (Value.bool false))
                                                                                                  let condp7096 ← Clj.asBool condx7095
                                                                                                  if condp7096 then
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
                                                                                                        let condx7093 ← (do
                                                                                                        let a0 ← (pure state_7060)
                                                                                                        let a1 ← (pure (Value.kw "REST"))
                                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                        let condp7094 ← Clj.asBool condx7093
                                                                                                        if condp7094 then
                                                                                                          Clj.externalV "unmodeled static field: clojure.lang.Compiler/ISEQ"
                                                                                                        else
                                                                                                          pure Value.nil))
                                                                                                      let a2 ← (pure Value.nil)
                                                                                                      let a3 ← (pure (Value.bool true))
                                                                                                      Clj.ARun.registerLocalV a0 a1 a2 a3))
                                                                                                do
                                                                                                  argLocals_7061 := (← (do
                                                                                                    let r ← (pure argLocals_7061)
                                                                                                    let a0 ← (pure lb)
                                                                                                    Clj.conjV r a0))
                                                                                                  do
                                                                                                    let switchv7097 ← (pure state_7060)
                                                                                                    let labelv7098 ← (pure (Value.kw "REST"))
                                                                                                    let labelv7099 ← (pure (Value.kw "REQ"))
                                                                                                    if Clj.identicalV switchv7097 labelv7099 then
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
                                                                                                      if Clj.identicalV switchv7097 labelv7098 then
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (pure lb)
                                                                                                            method := (← (Clj.jset method "restParm" v))
                                                                                                          do
                                                                                                            state_7060 := (← (pure (Value.kw "DONE")))
                                                                                                            pure ()
                                                                                                      else
                                                                                                        if false then
                                                                                                          do
                                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                                        else
                                                                                                          do
                                                                                                            i_7062 := (← (Clj.intAdd i_7062 (Value.long 1)))
                                                                                                            pure ()
                                                                                                    do
                                                                                                      i_7062 := (← (Clj.intAdd i_7062 (Value.long 1)))
                                                                                                      pure ()
                                                          else
                                                            done63 := true
                                                    do
                                                      let condv7123 ← (do
                                                        let a0 ← (do
                                                          let r ← (do
                                                            let o ← (pure method)
                                                            Clj.jfield o "reqParms")
                                                          Clj.javaCountV r)
                                                        let a1 ← (pure (Value.long 20))
                                                        Clj.gt a0 a1)
                                                      let condb7124 ← Clj.asBool condv7123
                                                      if condb7124 then
                                                        Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let _ ← (do
                                                            let a0 ← (pure argLocals_7061)
                                                            pure Value.nil)
                                                          do
                                                            do
                                                              let v ← (pure argLocals_7061)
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
                                                                  let condv7112 ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure method)
                                                                      Clj.jfield o "prim")
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let condb7113 ← Clj.asBool condv7112
                                                                  if condb7113 then
                                                                    do
                                                                      let mut i_7114 := (← (pure (Value.long 0)))
                                                                      do
                                                                        let mut done64 := false
                                                                        while !done64 do
                                                                          do
                                                                            let condv7121 ← (do
                                                                              let a0 ← (pure i_7114)
                                                                              let a1 ← (do
                                                                                let o ← (do
                                                                                  let o ← (pure method)
                                                                                  Clj.jfield o "argclasses")
                                                                                Clj.jarrayLength o)
                                                                              Clj.lt a0 a1)
                                                                            let condb7122 ← Clj.asBool condv7121
                                                                            if condb7122 then
                                                                              do
                                                                                let condv7119 ← ((do
                                                                                  let andx7115 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (do
                                                                                      let o ← (pure method)
                                                                                      Clj.jfield o "argclasses")
                                                                                    let i ← (pure i_7114)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure (Value.str "long"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let andp7116 ← Clj.asBool andx7115
                                                                                  if andp7116 then
                                                                                    pure (Value.bool true)
                                                                                  else
                                                                                    (do
                                                                                      let andy7117 ← (do
                                                                                  let a0 ← (do
                                                                                    let a ← (do
                                                                                      let o ← (pure method)
                                                                                      Clj.jfield o "argclasses")
                                                                                    let i ← (pure i_7114)
                                                                                    Clj.jarrayGet a i)
                                                                                  let a1 ← (pure (Value.str "double"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let andq7118 ← Clj.asBool andy7117
                                                                                      pure (Value.bool andq7118))))
                                                                                let condb7120 ← Clj.asBool condv7119
                                                                                if condb7120 then
                                                                                  do
                                                                                    let _ ← (Clj.ARun.getAndIncLocalNum)
                                                                                    pure ()
                                                                                else
                                                                                  pure ()
                                                                                do
                                                                                  i_7114 := (← (Clj.intAdd i_7114 (Value.long 1)))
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
          let condv7147 ← (do
            let a0 ← (do
              let a0 ← (pure forms)
              Clj.firstV a0)
            let a1 ← (pure (Value.sym "do"))
            Clj.equivV a0 a1)
          let condb7148 ← Clj.asBool condv7147
          if condb7148 then
            do
              forms := (← (do
                let a0 ← (pure forms)
                Clj.nextV a0))
              pure ()
          else
            pure ()
          do
            let mut exprs_7149 := (← (pure (Value.vec [])))
            do
              do
                let mut done2 := false
                while !done2 do
                  do
                    let condv7160 ← (do
                      let a0 ← (pure forms)
                      let a1 ← (pure Value.nil)
                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let condb7161 ← Clj.asBool condv7160
                    if condb7161 then
                      do
                        let e ← ((do
                          let condx7158 ← ((do
                          let andx7154 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let andp7155 ← Clj.asBool andx7154
                          if andp7155 then
                            (do
                              let andy7156 ← ((do
                          let andx7150 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "STATEMENT"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7151 ← Clj.asBool andx7150
                          if andp7151 then
                            pure (Value.bool true)
                          else
                            (do
                              let andy7152 ← (do
                          let a0 ← (do
                            let r ← (pure forms)
                            Clj.nextV r)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let andq7153 ← Clj.asBool andy7152
                              pure (Value.bool andq7153))))
                              let andq7157 ← Clj.asBool andy7156
                              pure (Value.bool andq7157))
                          else pure (Value.bool false)))
                          let condp7159 ← Clj.asBool condx7158
                          if condp7159 then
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
                          exprs_7149 := (← (do
                            let r ← (pure exprs_7149)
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
                let condv7162 ← (do
                  let a0 ← (do
                    let r ← (pure exprs_7149)
                    Clj.javaCountV r)
                  let a1 ← (pure (Value.long 0))
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb7163 ← Clj.asBool condv7162
                if condb7163 then
                  do
                    exprs_7149 := (← (do
                      let r ← (pure exprs_7149)
                      let a0 ← (pure (Value.jobj "clojure.lang.Compiler.NilExpr" []))
                      Clj.conjV r a0))
                    pure ()
                else
                  pure ()
                do
                  let a0 ← (pure exprs_7149)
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
            let condv7313 ← (do
              let x ← (do
                let x ← (do
                  let a0 ← (pure form)
                  Clj.secondV a0)
                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                pure (Value.bool b))
              let b ← Clj.asBool x
              pure (Value.bool (!b)))
            let condb7314 ← Clj.asBool condv7313
            if condb7314 then
              Clj.externalV "Java throw at line None"
            else
              do
                let bindings ← (do
                  let a0 ← (pure form)
                  Clj.secondV a0)
                do
                  let condv7311 ← (do
                    let a0 ← (do
                      let a0 ← (do
                        let r ← (pure bindings)
                        Clj.javaCountV r)
                      let a1 ← (pure (Value.long 2))
                      Clj.intRem a0 a1)
                    let a1 ← (pure (Value.long 0))
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let condb7312 ← Clj.asBool condv7311
                  if condb7312 then
                    Clj.externalV "Java throw at line None"
                  else
                    do
                      let body ← (do
                        let a0 ← (do
                          let a0 ← (pure form)
                          Clj.nextV a0)
                        Clj.nextV a0)
                      do
                        let condv7309 ← ((do
                          let andx7168 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7169 ← Clj.asBool andx7168
                          if andp7169 then
                            pure (Value.bool true)
                          else
                            (do
                              let andy7170 ← ((do
                          let andx7164 ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EXPRESSION"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let andp7165 ← Clj.asBool andx7164
                          if andp7165 then
                            (do
                              let andy7166 ← (pure isLoop)
                              let andq7167 ← Clj.asBool andy7166
                              pure (Value.bool andq7167))
                          else pure (Value.bool false)))
                              let andq7171 ← Clj.asBool andy7170
                              pure (Value.bool andq7171))))
                        let condb7310 ← Clj.asBool condv7309
                        if condb7310 then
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
                                          let condv7172 ← (do
                                            let a0 ← (pure i)
                                            let a1 ← (do
                                              let a0 ← (do
                                                let r ← (pure bindings)
                                                Clj.javaCountV r)
                                              let a1 ← (pure (Value.long 2))
                                              Clj.intDiv a0 a1)
                                            Clj.lt a0 a1)
                                          let condb7173 ← Clj.asBool condv7172
                                          if condb7173 then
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
                                            let condv7307 ← (pure (Value.bool true))
                                            let condb7308 ← Clj.asBool condv7307
                                            if !done2 && condb7308 then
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
                                                            let condv7237 ← (pure isLoop)
                                                            let condb7238 ← Clj.asBool condv7237
                                                            if condb7238 then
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
                                                                let mut bindingInits_7239 := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut loopLocals_7240 := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut i_7241 := (← (pure (Value.long 0)))
                                                                    do
                                                                      let mut done4 := false
                                                                      while !done4 do
                                                                        do
                                                                          let condv7275 ← (do
                                                                            let a0 ← (pure i_7241)
                                                                            let a1 ← (do
                                                                              let r ← (pure bindings)
                                                                              Clj.javaCountV r)
                                                                            Clj.lt a0 a1)
                                                                          let condb7276 ← Clj.asBool condv7275
                                                                          if condb7276 then
                                                                            do
                                                                              let condv7273 ← (do
                                                                                let x ← (do
                                                                                  let x ← (do
                                                                                    let r ← (pure bindings)
                                                                                    let a0 ← (pure i_7241)
                                                                                    Clj.vectorNthV r a0)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Symbol"
                                                                                  pure (Value.bool b))
                                                                                let b ← Clj.asBool x
                                                                                pure (Value.bool (!b)))
                                                                              let condb7274 ← Clj.asBool condv7273
                                                                              if condb7274 then
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java throw at line None")
                                                                              else
                                                                                do
                                                                                  let sym ← (do
                                                                                    let r ← (pure bindings)
                                                                                    let a0 ← (pure i_7241)
                                                                                    Clj.vectorNthV r a0)
                                                                                  do
                                                                                    let condv7271 ← (do
                                                                                      let a0 ← (do
                                                                                        let r ← (pure sym)
                                                                                        pure (Clj.symbolField r "ns"))
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let condb7272 ← Clj.asBool condv7271
                                                                                    if condb7272 then
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java throw at line None")
                                                                                    else
                                                                                      do
                                                                                        let condv7269 ← (do
                                                                                          let r ← (pure sym)
                                                                                          let a0 ← (pure (Value.sym "&"))
                                                                                          Clj.equivV r a0)
                                                                                        let condb7270 ← Clj.asBool condv7269
                                                                                        if condb7270 then
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java throw at line None")
                                                                                        else
                                                                                          do
                                                                                            let mut init_7242 := (← (do
                                                                                              let a0 ← (pure (Value.kw "EXPRESSION"))
                                                                                              let a1 ← (do
                                                                                                let r ← (pure bindings)
                                                                                                let a0 ← (do
                                                                                                  let a0 ← (pure i_7241)
                                                                                                  let a1 ← (pure (Value.long 1))
                                                                                                  Clj.intAdd a0 a1)
                                                                                                Clj.vectorNthV r a0)
                                                                                              let a2 ← (do
                                                                                                let r ← (pure sym)
                                                                                                pure (Clj.symbolField r "name"))
                                                                                              Compiler_analyze_3 call [a0, a1, a2]))
                                                                                            do
                                                                                              let condv7249 ← (pure isLoop)
                                                                                              let condb7250 ← Clj.asBool condv7249
                                                                                              if condb7250 then
                                                                                                do
                                                                                                  let condv7255 ← ((do
                                                                                                    let andx7251 ← (do
                                                                                                    let a0 ← (pure recurMismatches)
                                                                                                    let a1 ← (pure Value.nil)
                                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                                    let andp7252 ← Clj.asBool andx7251
                                                                                                    if andp7252 then
                                                                                                      (do
                                                                                                        let andy7253 ← (do
                                                                                                    let a0 ← (do
                                                                                                      let r ← (pure recurMismatches)
                                                                                                      let a0 ← (do
                                                                                                        let a0 ← (pure i_7241)
                                                                                                        let a1 ← (pure (Value.long 2))
                                                                                                        Clj.intDiv a0 a1)
                                                                                                      Clj.vectorNthV r a0)
                                                                                                    let b ← Clj.asBool a0
                                                                                                    pure (Value.bool b))
                                                                                                        let andq7254 ← Clj.asBool andy7253
                                                                                                        pure (Value.bool andq7254))
                                                                                                    else pure (Value.bool false)))
                                                                                                  let condb7256 ← Clj.asBool condv7255
                                                                                                  if condb7256 then
                                                                                                    do
                                                                                                      init_7242 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                      do
                                                                                                        let condv7257 ← (do
                                                                                                          let a0 ← (do
                                                                                                            let r ← (Clj.externalV "unmodeled static field: clojure.lang.RT/WARN_ON_REFLECTION")
                                                                                                            pure Value.nil)
                                                                                                          let b ← Clj.asBool a0
                                                                                                          pure (Value.bool b))
                                                                                                        let condb7258 ← Clj.asBool condv7257
                                                                                                        if condb7258 then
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
                                                                                                      let condv7259 ← (do
                                                                                                        let a0 ← (pure Value.nil)
                                                                                                        let a1 ← (pure (Value.str "int"))
                                                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                      let condb7260 ← Clj.asBool condv7259
                                                                                                      if condb7260 then
                                                                                                        do
                                                                                                          init_7242 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                          pure ()
                                                                                                      else
                                                                                                        do
                                                                                                          let condv7261 ← (do
                                                                                                            let a0 ← (pure Value.nil)
                                                                                                            let a1 ← (pure (Value.str "float"))
                                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                          let condb7262 ← Clj.asBool condv7261
                                                                                                          if condb7262 then
                                                                                                            do
                                                                                                              init_7242 := (← (Clj.externalV "unmodeled new: clojure.lang.Compiler.StaticMethodExpr"))
                                                                                                              pure ()
                                                                                                          else
                                                                                                            pure ()
                                                                                                          pure ()
                                                                                                      pure ()
                                                                                                  pure ()
                                                                                              else
                                                                                                pure ()
                                                                                              do
                                                                                                let condv7265 ← (pure isLoop)
                                                                                                let condb7266 ← Clj.asBool condv7265
                                                                                                if condb7266 then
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
                                                                                                    let a2 ← (pure init_7242)
                                                                                                    let a3 ← (pure (Value.bool false))
                                                                                                    Clj.ARun.registerLocalV a0 a1 a2 a3)
                                                                                                  do
                                                                                                    let bi ← (do
                                                                                                      let a0 ← (pure lb)
                                                                                                      let a1 ← (pure init_7242)
                                                                                                      BindingInit_new call [a0, a1])
                                                                                                    do
                                                                                                      bindingInits_7239 := (← (do
                                                                                                        let r ← (pure bindingInits_7239)
                                                                                                        let a0 ← (pure bi)
                                                                                                        Clj.conjV r a0))
                                                                                                      do
                                                                                                        let condv7267 ← (pure isLoop)
                                                                                                        let condb7268 ← Clj.asBool condv7267
                                                                                                        if condb7268 then
                                                                                                          do
                                                                                                            loopLocals_7240 := (← (do
                                                                                                              let r ← (pure loopLocals_7240)
                                                                                                              let a0 ← (pure lb)
                                                                                                              Clj.conjV r a0))
                                                                                                            pure ()
                                                                                                        else
                                                                                                          pure ()
                                                                                                        do
                                                                                                          do
                                                                                                            let v ← (pure (Value.long 2))
                                                                                                            i_7241 := (← (Clj.intAdd i_7241 v))
                                                                                                          pure ()
                                                                          else
                                                                            done4 := true
                                                                    do
                                                                      let condv7291 ← (pure isLoop)
                                                                      let condb7292 ← Clj.asBool condv7291
                                                                      if condb7292 then
                                                                        do
                                                                          let _ ← (do
                                                                            let a0 ← (pure loopLocals_7240)
                                                                            pure Value.nil)
                                                                          pure ()
                                                                      else
                                                                        pure ()
                                                                      do
                                                                        let mut bodyExpr_7293 := Value.nil
                                                                        do
                                                                          let mut moreMismatches_7294 := (← (pure (Value.bool false)))
                                                                          do
                                                                            let condv7299 ← (pure isLoop)
                                                                            let condb7300 ← Clj.asBool condv7299
                                                                            if condb7300 then
                                                                              do
                                                                                let methodReturnContext ← ((do
                                                                                  let condx7301 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (pure (Value.kw "RETURN"))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let condp7302 ← Clj.asBool condx7301
                                                                                  if condp7302 then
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
                                                                              bodyExpr_7293 := (← (do
                                                                                let r ← (do
                                                                                  BodyExprParser_new call [])
                                                                                let a0 ← ((do
                                                                                  let condx7303 ← (pure isLoop)
                                                                                  let condp7304 ← Clj.asBool condx7303
                                                                                  if condp7304 then
                                                                                    pure (Value.kw "RETURN")
                                                                                  else
                                                                                    pure context))
                                                                                let a1 ← (pure body)
                                                                                call r "parse" [a0, a1]))
                                                                              do
                                                                                let condv7305 ← (do
                                                                                  let x ← (pure moreMismatches_7294)
                                                                                  let b ← Clj.asBool x
                                                                                  pure (Value.bool (!b)))
                                                                                let condb7306 ← Clj.asBool condv7305
                                                                                if condb7306 then
                                                                                  do
                                                                                    result2 := (← (do
                                                                                      let a0 ← (pure bindingInits_7239)
                                                                                      let a1 ← (pure bodyExpr_7293)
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
        let condv7359 ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "clojure.lang.LazySeq"
          pure (Value.bool b))
        let condb7360 ← Clj.asBool condv7359
        if condb7360 then
          do
            let mform ← (pure form)
            do
              form := (← (do
                let a0 ← (pure form)
                Clj.seqV a0))
              do
                let condv7361 ← (do
                  let a0 ← (pure form)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let condb7362 ← Clj.asBool condv7361
                if condb7362 then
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
          let condv7402 ← (do
            let a0 ← (pure form)
            let a1 ← (pure Value.nil)
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb7403 ← Clj.asBool condv7402
          if condb7403 then
            pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
          else
            do
              let condv7404 ← (do
                let a0 ← (pure form)
                let a1 ← (pure (Value.bool true))
                pure (Value.bool (Clj.identicalV a0 a1)))
              let condb7405 ← Clj.asBool condv7404
              if condb7405 then
                pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
              else
                do
                  let condv7406 ← (do
                    let a0 ← (pure form)
                    let a1 ← (pure (Value.bool false))
                    pure (Value.bool (Clj.identicalV a0 a1)))
                  let condb7407 ← Clj.asBool condv7406
                  if condb7407 then
                    pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                  else
                    do
                      let fclass ← (do
                        let r ← (pure form)
                        pure (Clj.classOfV r))
                      do
                        let condv7363 ← (do
                          let a0 ← (pure fclass)
                          let a1 ← (pure (Value.str "clojure.lang.Symbol"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let condb7364 ← Clj.asBool condv7363
                        if condb7364 then
                          do
                            let a0 ← (pure form)
                            Compiler_analyzeSymbol call [a0]
                        else
                          do
                            let condv7365 ← (do
                              let a0 ← (pure fclass)
                              let a1 ← (pure (Value.str "clojure.lang.Keyword"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let condb7366 ← Clj.asBool condv7365
                            if condb7366 then
                              do
                                let a0 ← (pure form)
                                KeywordExpr_new call [a0]
                            else
                              do
                                let condv7367 ← (do
                                  let x ← (pure form)
                                  let b ← Clj.isInstance x "java.lang.Number"
                                  pure (Value.bool b))
                                let condb7368 ← Clj.asBool condv7367
                                if condb7368 then
                                  do
                                    let a0 ← (pure form)
                                    NumberExpr_parse call [a0]
                                else
                                  do
                                    let condv7369 ← (do
                                      let a0 ← (pure fclass)
                                      let a1 ← (pure (Value.str "java.lang.String"))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                    let condb7370 ← Clj.asBool condv7369
                                    if condb7370 then
                                      do
                                        let a0 ← (do
                                          let r ← (pure form)
                                          pure r)
                                        StringExpr_new call [a0]
                                    else
                                      do
                                        let condv7383 ← ((do
                                          let andx7379 ← ((do
                                          let andx7375 ← ((do
                                          let andx7371 ← (do
                                          let x ← (pure form)
                                          let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                          pure (Value.bool b))
                                          let andp7372 ← Clj.asBool andx7371
                                          if andp7372 then
                                            (do
                                              let andy7373 ← (do
                                          let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IRecord"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                              let andq7374 ← Clj.asBool andy7373
                                              pure (Value.bool andq7374))
                                          else pure (Value.bool false)))
                                          let andp7376 ← Clj.asBool andx7375
                                          if andp7376 then
                                            (do
                                              let andy7377 ← (do
                                          let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IType"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                              let andq7378 ← Clj.asBool andy7377
                                              pure (Value.bool andq7378))
                                          else pure (Value.bool false)))
                                          let andp7380 ← Clj.asBool andx7379
                                          if andp7380 then
                                            (do
                                              let andy7381 ← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.javaCountV r)
                                          let a1 ← (pure (Value.long 0))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let andq7382 ← Clj.asBool andy7381
                                              pure (Value.bool andq7382))
                                          else pure (Value.bool false)))
                                        let condb7384 ← Clj.asBool condv7383
                                        if condb7384 then
                                          do
                                            let mut ret_7385 := (← (do
                                              let a0 ← (pure form)
                                              EmptyExpr_new call [a0]))
                                            do
                                              let condv7386 ← (do
                                                let a0 ← (pure Value.nil)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb7387 ← Clj.asBool condv7386
                                              if condb7387 then
                                                do
                                                  ret_7385 := (← (do
                                                    let a0 ← (pure ret_7385)
                                                    let a1 ← (do
                                                      let a0 ← ((do
                                                        let condx7388 ← (do
                                                        let a0 ← (pure context)
                                                        let a1 ← (pure (Value.kw "EVAL"))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let condp7389 ← Clj.asBool condx7388
                                                        if condp7389 then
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
                                              pure ret_7385
                                        else
                                          do
                                            let condv7390 ← (do
                                              let x ← (pure form)
                                              let b ← Clj.isInstance x "clojure.lang.ISeq"
                                              pure (Value.bool b))
                                            let condb7391 ← Clj.asBool condv7390
                                            if condb7391 then
                                              do
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                let a2 ← (pure name)
                                                Compiler_analyzeSeq call [a0, a1, a2]
                                            else
                                              do
                                                let condv7392 ← (do
                                                  let x ← (pure form)
                                                  let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                  pure (Value.bool b))
                                                let condb7393 ← Clj.asBool condv7392
                                                if condb7393 then
                                                  do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure form)
                                                    VectorExpr_parse call [a0, a1]
                                                else
                                                  do
                                                    let condv7394 ← (do
                                                      let x ← (pure form)
                                                      let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                      pure (Value.bool b))
                                                    let condb7395 ← Clj.asBool condv7394
                                                    if condb7395 then
                                                      do
                                                        let a0 ← (pure form)
                                                        ConstantExpr_new call [a0]
                                                    else
                                                      do
                                                        let condv7396 ← (do
                                                          let x ← (pure form)
                                                          let b ← Clj.isInstance x "clojure.lang.IType"
                                                          pure (Value.bool b))
                                                        let condb7397 ← Clj.asBool condv7396
                                                        if condb7397 then
                                                          do
                                                            let a0 ← (pure form)
                                                            ConstantExpr_new call [a0]
                                                        else
                                                          do
                                                            let condv7398 ← (do
                                                              let x ← (pure form)
                                                              let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                                                              pure (Value.bool b))
                                                            let condb7399 ← Clj.asBool condv7398
                                                            if condb7399 then
                                                              do
                                                                let a0 ← (pure context)
                                                                let a1 ← (pure form)
                                                                MapExpr_parse call [a0, a1]
                                                            else
                                                              do
                                                                let condv7400 ← (do
                                                                  let x ← (pure form)
                                                                  let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                                                                  pure (Value.bool b))
                                                                let condb7401 ← Clj.asBool condv7400
                                                                if condb7401 then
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
            let condv7444 ← ((do
              let andx7408 ← (do
              let a0 ← (pure Value.nil)
              let a1 ← (pure Value.nil)
              pure (Value.bool ((!Clj.identicalV a0 a1))))
              let andp7409 ← Clj.asBool andx7408
              if andp7409 then
                (do
                  let andy7410 ← (do
              let r ← (pure Value.nil)
              let a0 ← (pure (Value.kw "line"))
              Clj.containsV r a0)
                  let andq7411 ← Clj.asBool andy7410
                  pure (Value.bool andq7411))
              else pure (Value.bool false)))
            let condb7445 ← Clj.asBool condv7444
            if condb7445 then
              do
                line := (← (do
                  let r ← (pure Value.nil)
                  let a0 ← (pure (Value.kw "line"))
                  call r "valAt" [a0]))
                pure ()
            else
              pure ()
            do
              let condv7464 ← ((do
                let andx7446 ← (do
                let a0 ← (pure Value.nil)
                let a1 ← (pure Value.nil)
                pure (Value.bool ((!Clj.identicalV a0 a1))))
                let andp7447 ← Clj.asBool andx7446
                if andp7447 then
                  (do
                    let andy7448 ← (do
                let r ← (pure Value.nil)
                let a0 ← (pure (Value.kw "column"))
                Clj.containsV r a0)
                    let andq7449 ← Clj.asBool andy7448
                    pure (Value.bool andq7449))
                else pure (Value.bool false)))
              let condb7465 ← Clj.asBool condv7464
              if condb7465 then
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
                  let mut op_7466 := (← (pure Value.nil))
                  do
                    let me ← (do
                      let a0 ← (pure form)
                      pure a0)
                    do
                      let condv7478 ← (do
                        let a0 ← (pure me)
                        let a1 ← (pure form)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7479 ← Clj.asBool condv7478
                      if condb7479 then
                        do
                          let a0 ← (pure context)
                          let a1 ← (pure me)
                          let a2 ← (pure name)
                          Compiler_analyze_3 call [a0, a1, a2]
                      else
                        do
                          op_7466 := (← (do
                            let a0 ← (pure form)
                            Clj.firstV a0))
                          do
                            let condv7476 ← (do
                              let a0 ← (pure op_7466)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let condb7477 ← Clj.asBool condv7476
                            if condb7477 then
                              Clj.externalV "Java throw at line None"
                            else
                              do
                                let inline ← (pure Value.nil)
                                do
                                  let condv7472 ← (do
                                    let a0 ← (pure inline)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb7473 ← Clj.asBool condv7472
                                  if condb7473 then
                                    do
                                      let iform ← (do
                                        let r ← (pure inline)
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.nextV a0)
                                        Clj.xInvokeAnalyzed r a0)
                                      do
                                        let condv7474 ← (do
                                          let a0 ← (pure iform)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let condb7475 ← Clj.asBool condv7474
                                        if condb7475 then
                                          do
                                            let a0 ← (pure context)
                                            let a1 ← (do
                                              let a0 ← (pure form)
                                              let a1 ← (pure iform)
                                              Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag")
                                            Compiler_analyze_2 call [a0, a1]
                                        else
                                          do
                                            let mut p_7467 := Value.nil
                                            do
                                              let condv7468 ← (do
                                                let r ← (pure op_7466)
                                                let a0 ← (pure (Value.sym "fn*"))
                                                Clj.equivV r a0)
                                              let condb7469 ← Clj.asBool condv7468
                                              if condb7469 then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure form)
                                                  let a2 ← (pure name)
                                                  FnExpr_parse call [a0, a1, a2]
                                              else
                                                do
                                                  p_7467 := (← (do
                                                    let a0 ← (pure op_7466)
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
                                                  let condv7470 ← (do
                                                    let a0 ← (pure p_7467)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let condb7471 ← Clj.asBool condv7470
                                                  if condb7471 then
                                                    do
                                                      let r ← (pure p_7467)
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
                                      let mut p_7467 := Value.nil
                                      do
                                        let condv7468 ← (do
                                          let r ← (pure op_7466)
                                          let a0 ← (pure (Value.sym "fn*"))
                                          Clj.equivV r a0)
                                        let condb7469 ← Clj.asBool condv7468
                                        if condb7469 then
                                          do
                                            let a0 ← (pure context)
                                            let a1 ← (pure form)
                                            let a2 ← (pure name)
                                            FnExpr_parse call [a0, a1, a2]
                                        else
                                          do
                                            p_7467 := (← (do
                                              let a0 ← (pure op_7466)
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
                                            let condv7470 ← (do
                                              let a0 ← (pure p_7467)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let condb7471 ← Clj.asBool condv7470
                                            if condb7471 then
                                              do
                                                let r ← (pure p_7467)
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
        let condv7480 ← (do
          let x ← (pure x)
          let b ← Clj.isInstance x "clojure.lang.ISeq"
          pure (Value.bool b))
        let condb7481 ← Clj.asBool condv7480
        if condb7481 then
          do
            let form ← (pure x)
            do
              let op ← (do
                let a0 ← (pure form)
                Clj.firstV a0)
              do
                let condv7504 ← (do
                  let a0 ← (pure op)
                  Compiler_isSpecial call [a0])
                let condb7505 ← Clj.asBool condv7504
                if condb7505 then
                  pure x
                else
                  do
                    let v ← (do
                      let a0 ← (pure op)
                      Clj.externalV "unmodeled static: clojure.lang.Compiler/isMacro")
                    do
                      let condv7482 ← (do
                        let a0 ← (pure v)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7483 ← Clj.asBool condv7482
                      if condb7483 then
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
                                  let condv7488 ← ((do
                                    let andx7484 ← (do
                                    let a0 ← (pure tag)
                                    let b ← Clj.asBool a0
                                    pure (Value.bool b))
                                    let andp7485 ← Clj.asBool andx7484
                                    if andp7485 then
                                      (do
                                        let andy7486 ← (do
                                    let x ← (do
                                      let r ← (pure tag)
                                      let a0 ← (pure Value.nil)
                                      Clj.equivV r a0)
                                    let b ← Clj.asBool x
                                    pure (Value.bool (!b)))
                                        let andq7487 ← Clj.asBool andy7486
                                        pure (Value.bool andq7487))
                                    else pure (Value.bool false)))
                                  let condb7489 ← Clj.asBool condv7488
                                  if condb7489 then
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
                          let condv7490 ← (do
                            let x ← (pure op)
                            let b ← Clj.isInstance x "clojure.lang.Symbol"
                            pure (Value.bool b))
                          let condb7491 ← Clj.asBool condv7490
                          if condb7491 then
                            do
                              let sym ← (pure op)
                              do
                                let sname ← (do
                                  let r ← (pure sym)
                                  pure (Clj.symbolField r "name"))
                                do
                                  let condv7496 ← ((do
                                    let andx7492 ← (do
                                    let a0 ← (do
                                      let r ← (do
                                        let r ← (pure sym)
                                        pure (Clj.symbolField r "name"))
                                      let a0 ← (pure (Value.long 0))
                                      call r "charAt" [a0])
                                    let a1 ← (pure (Value.long 46))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let andp7493 ← Clj.asBool andx7492
                                    if andp7493 then
                                      (do
                                        let andy7494 ← (do
                                    let a0 ← (do
                                      let r ← (pure sym)
                                      pure (Clj.symbolField r "ns"))
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let andq7495 ← Clj.asBool andy7494
                                        pure (Value.bool andq7495))
                                    else pure (Value.bool false)))
                                  let condb7497 ← Clj.asBool condv7496
                                  if condb7497 then
                                    do
                                      let condv7500 ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.externalV "unmodeled static: clojure.lang.RT/length")
                                        let a1 ← (pure (Value.long 2))
                                        Clj.lt a0 a1)
                                      let condb7501 ← Clj.asBool condv7500
                                      if condb7501 then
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
                                              let condv7498 ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure target)
                                                  let a1 ← (pure (Value.bool false))
                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.HostExpr/maybeClass")
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let condb7499 ← Clj.asBool condv7498
                                              if condb7499 then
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
                                        let condv7502 ← (do
                                          let a0 ← (pure idx)
                                          let a1 ← (do
                                            let a0 ← (do
                                              let r ← (pure sname)
                                              Clj.javaCountV r)
                                            let a1 ← (pure (Value.long 1))
                                            Clj.intSub a0 a1)
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                        let condb7503 ← Clj.asBool condv7502
                                        if condb7503 then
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
          let condv7506 ← (do
            let a0 ← (pure exf)
            let a1 ← (pure form)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let condb7507 ← Clj.asBool condv7506
          if condb7507 then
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
          let condv7518 ← (do
            let a0 ← (do
              let r ← (pure sym)
              pure (Clj.symbolField r "ns"))
            let a1 ← (pure Value.nil)
            pure (Value.bool (Clj.identicalV a0 a1)))
          let condb7519 ← Clj.asBool condv7518
          if condb7519 then
            do
              let b ← (do
                let a0 ← (pure sym)
                Clj.ARun.referenceLocalV a0)
              do
                let condv7520 ← (do
                  let a0 ← (pure b)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                let condb7521 ← Clj.asBool condv7520
                if condb7521 then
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
                      let condv7508 ← (do
                        let x ← (pure o)
                        let b ← Clj.isInstance x "clojure.lang.Var"
                        pure (Value.bool b))
                      let condb7509 ← Clj.asBool condv7508
                      if condb7509 then
                        do
                          let v ← (pure o)
                          do
                            let condv7512 ← (do
                              let a0 ← (do
                                let a0 ← (pure v)
                                Clj.externalV "unmodeled static: clojure.lang.Compiler/isMacro")
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let condb7513 ← Clj.asBool condv7512
                            if condb7513 then
                              Clj.externalV "Java throw at line None"
                            else
                              do
                                let condv7510 ← (do
                                  let a0 ← (do
                                    let a0 ← (do
                                      let r ← (pure v)
                                      pure Value.nil)
                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                    Clj.getV a0 a1)
                                  let b ← Clj.asBool a0
                                  pure (Value.bool b))
                                let condb7511 ← Clj.asBool condv7510
                                if condb7511 then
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
                          let condv7514 ← (do
                            let x ← (pure o)
                            let b ← Clj.isInstance x "java.lang.Class"
                            pure (Value.bool b))
                          let condb7515 ← Clj.asBool condv7514
                          if condb7515 then
                            do
                              let a0 ← (pure o)
                              ConstantExpr_new call [a0]
                          else
                            do
                              let condv7516 ← (do
                                let x ← (pure o)
                                let b ← Clj.isInstance x "clojure.lang.Symbol"
                                pure (Value.bool b))
                              let condb7517 ← Clj.asBool condv7516
                              if condb7517 then
                                Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                              else
                                Clj.externalV "Java throw at line None"
          else
            do
              let condv7526 ← ((do
                let andx7522 ← (do
                let a0 ← (do
                  let a0 ← (pure sym)
                  Clj.externalV "unmodeled static: clojure.lang.Compiler/namespaceFor")
                let a1 ← (pure Value.nil)
                pure (Value.bool (Clj.identicalV a0 a1)))
                let andp7523 ← Clj.asBool andx7522
                if andp7523 then
                  (do
                    let andy7524 ← (do
                let x ← (do
                  let a0 ← (do
                    let r ← (pure sym)
                    pure (Clj.symbolField r "name"))
                  Clj.externalV "unmodeled static: clojure.lang.Util/isPosDigit")
                let b ← Clj.asBool x
                pure (Value.bool (!b)))
                    let andq7525 ← Clj.asBool andy7524
                    pure (Value.bool andq7525))
                else pure (Value.bool false)))
              let condb7527 ← Clj.asBool condv7526
              if condb7527 then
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
                      let condv7528 ← (do
                        let a0 ← (pure c)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let condb7529 ← Clj.asBool condv7528
                      if condb7529 then
                        do
                          let condv7530 ← (do
                            let a0 ← (do
                              let a0 ← (pure c)
                              let a1 ← (do
                                let r ← (pure sym)
                                pure (Clj.symbolField r "name"))
                              let a2 ← (pure (Value.bool true))
                              Clj.externalV "unmodeled static: clojure.lang.Reflector/getField")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb7531 ← Clj.asBool condv7530
                          if condb7531 then
                            do
                              let maybeOverloads ← (do
                                let a0 ← (pure c)
                                let a1 ← (do
                                  let r ← (pure sym)
                                  pure (Clj.symbolField r "name"))
                                let a2 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/STATIC")
                                Clj.externalV "unmodeled static: clojure.lang.Compiler.QualifiedMethodExpr/methodOverloads")
                              do
                                let condv7532 ← (do
                                  let r ← (pure maybeOverloads)
                                  Clj.listEmptyV r)
                                let condb7533 ← Clj.asBool condv7532
                                if condb7533 then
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
                            let condv7508 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "clojure.lang.Var"
                              pure (Value.bool b))
                            let condb7509 ← Clj.asBool condv7508
                            if condb7509 then
                              do
                                let v ← (pure o)
                                do
                                  let condv7512 ← (do
                                    let a0 ← (do
                                      let a0 ← (pure v)
                                      Clj.externalV "unmodeled static: clojure.lang.Compiler/isMacro")
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let condb7513 ← Clj.asBool condv7512
                                  if condb7513 then
                                    Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let condv7510 ← (do
                                        let a0 ← (do
                                          let a0 ← (do
                                            let r ← (pure v)
                                            pure Value.nil)
                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                          Clj.getV a0 a1)
                                        let b ← Clj.asBool a0
                                        pure (Value.bool b))
                                      let condb7511 ← Clj.asBool condv7510
                                      if condb7511 then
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
                                let condv7514 ← (do
                                  let x ← (pure o)
                                  let b ← Clj.isInstance x "java.lang.Class"
                                  pure (Value.bool b))
                                let condb7515 ← Clj.asBool condv7514
                                if condb7515 then
                                  do
                                    let a0 ← (pure o)
                                    ConstantExpr_new call [a0]
                                else
                                  do
                                    let condv7516 ← (do
                                      let x ← (pure o)
                                      let b ← Clj.isInstance x "clojure.lang.Symbol"
                                      pure (Value.bool b))
                                    let condb7517 ← Clj.asBool condv7516
                                    if condb7517 then
                                      Clj.externalV "unmodeled new: clojure.lang.Compiler.UnresolvedVarExpr"
                                    else
                                      Clj.externalV "Java throw at line None"
              else
                do
                  let o ← (do
                    let a0 ← (pure sym)
                    Clj.externalV "unmodeled static: clojure.lang.Compiler/resolve")
                  do
                    let condv7508 ← (do
                      let x ← (pure o)
                      let b ← Clj.isInstance x "clojure.lang.Var"
                      pure (Value.bool b))
                    let condb7509 ← Clj.asBool condv7508
                    if condb7509 then
                      do
                        let v ← (pure o)
                        do
                          let condv7512 ← (do
                            let a0 ← (do
                              let a0 ← (pure v)
                              Clj.externalV "unmodeled static: clojure.lang.Compiler/isMacro")
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let condb7513 ← Clj.asBool condv7512
                          if condb7513 then
                            Clj.externalV "Java throw at line None"
                          else
                            do
                              let condv7510 ← (do
                                let a0 ← (do
                                  let a0 ← (do
                                    let r ← (pure v)
                                    pure Value.nil)
                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.RT/CONST_KEY")
                                  Clj.getV a0 a1)
                                let b ← Clj.asBool a0
                                pure (Value.bool b))
                              let condb7511 ← Clj.asBool condv7510
                              if condb7511 then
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
                        let condv7514 ← (do
                          let x ← (pure o)
                          let b ← Clj.isInstance x "java.lang.Class"
                          pure (Value.bool b))
                        let condb7515 ← Clj.asBool condv7514
                        if condb7515 then
                          do
                            let a0 ← (pure o)
                            ConstantExpr_new call [a0]
                        else
                          do
                            let condv7516 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "clojure.lang.Symbol"
                              pure (Value.bool b))
                            let condb7517 ← Clj.asBool condv7516
                            if condb7517 then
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
