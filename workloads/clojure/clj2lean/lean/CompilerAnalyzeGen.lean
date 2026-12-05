import Clj

set_option linter.unusedVariables false

namespace CompilerAnalyzeGen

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

def ConstantExprParser__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.ConstantExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def ConstantExprParser_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.ConstantExpr.Parser" []
  match args.length with
  | 0 => ConstantExprParser__init_ call this args
  | _ => pure this

def ConstantExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Compiler.ConstantExpr/<init>" args.length)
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

def ConstantExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.ConstantExpr" [("v", Value.nil), ("id", Value.long 0)]
  match args.length with
  | 1 => ConstantExpr__init_ call this args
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

def MetaExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Compiler.MetaExpr/<init>" args.length)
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

def MetaExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.MetaExpr" [("expr", Value.nil), ("meta", Value.nil)]
  match args.length with
  | 2 => MetaExpr__init_ call this args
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
    let args_ := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure args_)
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
    let args_ := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure args_)
          Clj.jset this "args" v)
        pure this

def VectorExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.VectorExpr" [("args", Value.nil)]
  match args.length with
  | 1 => VectorExpr__init_ call this args
  | _ => pure this

def InvokeExpr__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 7 then
    .error (.arity "clojure.lang.Compiler.InvokeExpr/<init>" args.length)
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
                    let c ← (do
                      let x ← (pure fexpr)
                      let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                      pure (Value.bool b))
                    let b ← Clj.asBool c
                    if b then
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
                            let c ← ((do
                              let x ← (do
                              let a0 ← (pure pvar)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let p ← Clj.asBool x
                              if p then
                                (do
                                  let y ← (pure (Value.bool false))
                                  let q ← Clj.asBool y
                                  pure (Value.bool q))
                              else pure (Value.bool false)))
                            let b ← Clj.asBool c
                            if b then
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
                                        let c ← (do
                                          let a0 ← (do
                                            let o ← (pure this)
                                            Clj.jfield o "protocolOn")
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let b ← Clj.asBool c
                                        if b then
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
                                                let a0 ← (do
                                                  let a0 ← (do
                                                    let o ← (pure fvar)
                                                    Clj.jfield o "sym")
                                                  Clj.externalV "unmodeled static: clojure.lang.Keyword/intern")
                                                call r "valAt" [a0])
                                              do
                                                let c ← (do
                                                  let a0 ← (pure mmapVal)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                let b ← Clj.asBool c
                                                if b then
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
                                                        let c ← (do
                                                          let a0 ← (do
                                                            let r ← (pure methods)
                                                            call r "size" [])
                                                          let a1 ← (pure (Value.long 1))
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let b ← Clj.asBool c
                                                        if b then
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
                                                              let c ← (do
                                                                let a0 ← (pure tag)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  let this ← (do
                                                                    let v ← (pure tag)
                                                                    Clj.jset this "tag" v)
                                                                  pure this
                                                              else
                                                                do
                                                                  let c ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool c
                                                                  if b then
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
                                                                                let x ← (do
                                                                                let a0 ← (pure sigTag)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let p ← Clj.asBool x
                                                                                if p then
                                                                                  do
                                                                                    let o ← (pure fexpr)
                                                                                    Clj.jfield o "tag"
                                                                                else
                                                                                  pure sigTag))
                                                                              Clj.jset this "tag" v)
                                                                            pure this
                                                                  else
                                                                    do
                                                                      let this ← (do
                                                                        let v ← (pure Value.nil)
                                                                        Clj.jset this "tag" v)
                                                                      pure this
                                        else
                                          do
                                            let c ← (do
                                              let a0 ← (pure tag)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                let this ← (do
                                                  let v ← (pure tag)
                                                  Clj.jset this "tag" v)
                                                pure this
                                            else
                                              do
                                                let c ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                  pure (Value.bool b))
                                                let b ← Clj.asBool c
                                                if b then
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
                                                              let x ← (do
                                                              let a0 ← (pure sigTag)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                do
                                                                  let o ← (pure fexpr)
                                                                  Clj.jfield o "tag"
                                                              else
                                                                pure sigTag))
                                                            Clj.jset this "tag" v)
                                                          pure this
                                                else
                                                  do
                                                    let this ← (do
                                                      let v ← (pure Value.nil)
                                                      Clj.jset this "tag" v)
                                                    pure this
                            else
                              do
                                let c ← (do
                                  let a0 ← (pure tag)
                                  let a1 ← (pure Value.nil)
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let b ← Clj.asBool c
                                if b then
                                  do
                                    let this ← (do
                                      let v ← (pure tag)
                                      Clj.jset this "tag" v)
                                    pure this
                                else
                                  do
                                    let c ← (do
                                      let x ← (pure fexpr)
                                      let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                      pure (Value.bool b))
                                    let b ← Clj.asBool c
                                    if b then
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
                                                  let x ← (do
                                                  let a0 ← (pure sigTag)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    do
                                                      let o ← (pure fexpr)
                                                      Clj.jfield o "tag"
                                                  else
                                                    pure sigTag))
                                                Clj.jset this "tag" v)
                                              pure this
                                    else
                                      do
                                        let this ← (do
                                          let v ← (pure Value.nil)
                                          Clj.jset this "tag" v)
                                        pure this
                    else
                      do
                        let c ← (do
                          let a0 ← (pure tag)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let b ← Clj.asBool c
                        if b then
                          do
                            let this ← (do
                              let v ← (pure tag)
                              Clj.jset this "tag" v)
                            pure this
                        else
                          do
                            let c ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                            let b ← Clj.asBool c
                            if b then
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
                                          let x ← (do
                                          let a0 ← (pure sigTag)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                          let p ← Clj.asBool x
                                          if p then
                                            do
                                              let o ← (pure fexpr)
                                              Clj.jfield o "tag"
                                          else
                                            pure sigTag))
                                        Clj.jset this "tag" v)
                                      pure this
                            else
                              do
                                let this ← (do
                                  let v ← (pure Value.nil)
                                  Clj.jset this "tag" v)
                                pure this

def InvokeExpr_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.InvokeExpr" [("fexpr", Value.nil), ("tag", Value.nil), ("args", Value.nil), ("line", Value.long 0), ("column", Value.long 0), ("tailPosition", Value.bool false), ("source", Value.nil), ("isProtocol", Value.bool false), ("isDirect", Value.bool false), ("siteIndex", Value.long 0), ("protocolOn", Value.nil), ("onMethod", Value.nil), ("jc", Value.nil)]
  match args.length with
  | 7 => InvokeExpr__init_ call this args
  | _ => pure this

def LocalBinding__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 6 then
    .error (.arity "clojure.lang.Compiler.LocalBinding/<init>" args.length)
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
        let c ← ((do
          let x ← (do
          let a0 ← (pure Value.nil)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
          let p ← Clj.asBool x
          if p then
            (do
              let y ← (do
          let a0 ← (pure tag)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
              let q ← Clj.asBool y
              pure (Value.bool q))
          else pure (Value.bool false)))
        let b ← Clj.asBool c
        if b then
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
                              let o ← (pure sym)
                              Clj.jfield o "name")
                            pure a0)
                          Clj.jset this "name" v)
                        pure this

def LocalBinding_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.LocalBinding" [("sym", Value.nil), ("tag", Value.nil), ("init", Value.nil), ("idx", Value.long 0), ("name", Value.nil), ("isArg", Value.bool false), ("clearPathRoot", Value.nil), ("canBeCleared", Value.bool false), ("recurMistmatch", Value.bool false), ("used", Value.bool false), ("hjc", Value.nil), ("jc", Value.nil)]
  match args.length with
  | 6 => LocalBinding__init_ call this args
  | _ => pure this

def BodyExprParser__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Compiler.BodyExpr.Parser/<init>" args.length)
  else
    do
      let this ← (pure this)
      pure this

def BodyExprParser_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.BodyExpr.Parser" []
  match args.length with
  | 0 => BodyExprParser__init_ call this args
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

def BindingInit__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Compiler.BindingInit/<init>" args.length)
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

def BindingInit_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler.BindingInit" [("binding", Value.nil), ("init", Value.nil)]
  match args.length with
  | 2 => BindingInit__init_ call this args
  | _ => pure this

def Compiler_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Compiler" []
  match args.length with
  | _ => pure this

mutual
  partial def LiteralExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.LiteralExpr/eval" args.length)
    else
      do
        let r ← (pure this)
        call r "val" []
  partial def KeywordExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.KeywordExpr/val" args.length)
    else
      Clj.jfield this "k"
  partial def NumberExpr_parse (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 1 then
      .error (.arity "clojure.lang.Compiler.NumberExpr/parse" args.length)
    else
      let form := args.getD 0 Value.nil
      do
        let c ← ((do
          let x ← ((do
          let x ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Integer"
          pure (Value.bool b))
          let p ← Clj.asBool x
          if p then
            pure (Value.bool true)
          else
            (do
              let y ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Double"
          pure (Value.bool b))
              let q ← Clj.asBool y
              pure (Value.bool q))))
          let p ← Clj.asBool x
          if p then
            pure (Value.bool true)
          else
            (do
              let y ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "java.lang.Long"
          pure (Value.bool b))
              let q ← Clj.asBool y
              pure (Value.bool q))))
        let b ← Clj.asBool c
        if b then
          do
            let a0 ← (pure form)
            NumberExpr_new call [a0]
        else
          do
            let a0 ← (pure form)
            ConstantExpr_new call [a0]
  partial def NumberExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.NumberExpr/val" args.length)
    else
      Clj.jfield this "n"
  partial def ConstantExprParser_parse (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 2 then
      .error (.arity "clojure.lang.Compiler.ConstantExpr.Parser/parse" args.length)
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
          let c ← (do
            let a0 ← (pure argCount)
            let a1 ← (pure (Value.long 1))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let b ← Clj.asBool c
          if b then
            do
              let exData ← (Clj.externalV "unmodeled new: clojure.lang.PersistentArrayMap")
              Clj.externalV "Java throw at line None"
          else
            do
              let v ← (do
                let a0 ← (pure form)
                Clj.secondV a0)
              do
                let c ← (do
                  let a0 ← (pure v)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let b ← Clj.asBool c
                if b then
                  pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
                else
                  do
                    let c ← (do
                      let a0 ← (pure v)
                      let a1 ← (pure (Value.bool true))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let b ← Clj.asBool c
                    if b then
                      pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
                    else
                      do
                        let c ← (do
                          let a0 ← (pure v)
                          let a1 ← (pure (Value.bool false))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let b ← Clj.asBool c
                        if b then
                          pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                        else
                          do
                            let c ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "java.lang.Number"
                              pure (Value.bool b))
                            let b ← Clj.asBool c
                            if b then
                              do
                                let a0 ← (pure v)
                                NumberExpr_parse call [a0]
                            else
                              do
                                let c ← (do
                                  let x ← (pure v)
                                  let b ← Clj.isInstance x "java.lang.String"
                                  pure (Value.bool b))
                                let b ← Clj.asBool c
                                if b then
                                  do
                                    let a0 ← (pure v)
                                    StringExpr_new call [a0]
                                else
                                  do
                                    let c ← ((do
                                      let x ← ((do
                                      let x ← (do
                                      let x ← (pure v)
                                      let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                      pure (Value.bool b))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (do
                                      let a0 ← (do
                                        let r ← (pure v)
                                        Clj.javaCountV r)
                                      let a1 ← (pure (Value.long 0))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← ((do
                                      let x ← (do
                                      let x ← (do
                                        let x ← (pure v)
                                        let b ← Clj.isInstance x "clojure.lang.IObj"
                                        pure (Value.bool b))
                                      let b ← Clj.asBool x
                                      pure (Value.bool (!b)))
                                      let p ← Clj.asBool x
                                      if p then
                                        pure (Value.bool true)
                                      else
                                        (do
                                          let y ← (do
                                      let a0 ← (do
                                        let r ← (pure v)
                                        pure Value.nil)
                                      let a1 ← (pure Value.nil)
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                    let b ← Clj.asBool c
                                    if b then
                                      do
                                        let a0 ← (pure v)
                                        EmptyExpr_new call [a0]
                                    else
                                      do
                                        let a0 ← (pure v)
                                        ConstantExpr_new call [a0]
  partial def ConstantExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.ConstantExpr/val" args.length)
    else
      Clj.jfield this "v"
  partial def NilExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.NilExpr/val" args.length)
    else
      pure Value.nil
  partial def BooleanExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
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
  partial def StringExpr_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.StringExpr/val" args.length)
    else
      Clj.jfield this "str"
  partial def MetaExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.MetaExpr/eval" args.length)
    else
      do
        let r ← (do
          let r ← (Clj.jfield this "expr")
          call r "eval" [])
        pure r
  partial def IfExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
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
  partial def EmptyExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.EmptyExpr/eval" args.length)
    else
      Clj.jfield this "coll"
  partial def ListExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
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
  partial def MapExpr_parse (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 2 then
      .error (.arity "clojure.lang.Compiler.MapExpr/parse" args.length)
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
                        let c ← (do
                          let a0 ← (pure s)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let b ← Clj.asBool c
                        if b then
                          do
                            let e ← (do
                              let r ← (pure s)
                              Clj.firstV r)
                            do
                              let k ← (do
                                let a0 ← ((do
                                  let x ← (do
                                  let a0 ← (pure context)
                                  let a1 ← (pure (Value.kw "EVAL"))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                  let p ← Clj.asBool x
                                  if p then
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
                                    let x ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                    let p ← Clj.asBool x
                                    if p then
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
                                      let c ← (do
                                        let x ← (pure k)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                        pure (Value.bool b))
                                      let b ← Clj.asBool c
                                      if b then
                                        do
                                          let kval ← (do
                                            let r ← (pure k)
                                            call r "eval" [])
                                          do
                                            let c ← (do
                                              let r ← (pure constantKeys)
                                              let a0 ← (pure kval)
                                              Clj.containsV r a0)
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                allConstantKeysUnique := (← (pure (Value.bool false)))
                                                do
                                                  let c ← (do
                                                    let x ← (do
                                                      let x ← (pure v)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                                      pure (Value.bool b))
                                                    let b ← Clj.asBool x
                                                    pure (Value.bool (!b)))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      valsConstant := (← (pure (Value.bool false)))
                                                      do
                                                        s := (← (do
                                                          let r ← (pure s)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    do
                                                      s := (← (do
                                                        let r ← (pure s)
                                                        Clj.nextV r))
                                                      pure ()
                                            else
                                              do
                                                constantKeys := (← (do
                                                  let r ← (pure constantKeys)
                                                  let a0 ← (pure kval)
                                                  Clj.conjV r a0))
                                                do
                                                  let c ← (do
                                                    let x ← (do
                                                      let x ← (pure v)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                                      pure (Value.bool b))
                                                    let b ← Clj.asBool x
                                                    pure (Value.bool (!b)))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      valsConstant := (← (pure (Value.bool false)))
                                                      do
                                                        s := (← (do
                                                          let r ← (pure s)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    do
                                                      s := (← (do
                                                        let r ← (pure s)
                                                        Clj.nextV r))
                                                      pure ()
                                      else
                                        do
                                          keysConstant := (← (pure (Value.bool false)))
                                          do
                                            let c ← (do
                                              let x ← (do
                                                let x ← (pure v)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                                pure (Value.bool b))
                                              let b ← Clj.asBool x
                                              pure (Value.bool (!b)))
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                valsConstant := (← (pure (Value.bool false)))
                                                do
                                                  s := (← (do
                                                    let r ← (pure s)
                                                    Clj.nextV r))
                                                  pure ()
                                            else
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
                      let c ← ((do
                        let x ← (do
                        let x ← (pure form)
                        let b ← Clj.isInstance x "clojure.lang.IObj"
                        pure (Value.bool b))
                        let p ← Clj.asBool x
                        if p then
                          (do
                            let y ← (do
                        let a0 ← (do
                          let r ← (pure form)
                          pure Value.nil)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let q ← Clj.asBool y
                            pure (Value.bool q))
                        else pure (Value.bool false)))
                      let b ← Clj.asBool c
                      if b then
                        do
                          let a0 ← (pure ret)
                          let a1 ← (do
                            let a0 ← ((do
                              let x ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                              let p ← Clj.asBool x
                              if p then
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
                          let c ← (pure keysConstant)
                          let b ← Clj.asBool c
                          if b then
                            do
                              let c ← (do
                                let x ← (pure allConstantKeysUnique)
                                let b ← Clj.asBool x
                                pure (Value.bool (!b)))
                              let b ← Clj.asBool c
                              if b then
                                Clj.externalV "Java throw at line None"
                              else
                                do
                                  let c ← (pure valsConstant)
                                  let b ← Clj.asBool c
                                  if b then
                                    do
                                      let mut m := (← (pure (Value.mapv [])))
                                      do
                                        let mut i := (← (pure (Value.long 0)))
                                        do
                                          let mut done2 := false
                                          while !done2 do
                                            do
                                              let c ← (do
                                                let a0 ← (pure i)
                                                let a1 ← (do
                                                  let r ← (pure keyvals)
                                                  Clj.javaCountV r)
                                                Clj.lt a0 a1)
                                              let b ← Clj.asBool c
                                              if b then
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
  partial def MapExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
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
  partial def SetExpr_parse (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 2 then
      .error (.arity "clojure.lang.Compiler.SetExpr/parse" args.length)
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
                  let c ← (do
                    let a0 ← (pure s)
                    let a1 ← (pure Value.nil)
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let b ← Clj.asBool c
                  if b then
                    do
                      let e ← (do
                        let r ← (pure s)
                        Clj.firstV r)
                      do
                        let expr ← (do
                          let a0 ← ((do
                            let x ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "EVAL"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                            let p ← Clj.asBool x
                            if p then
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
                            let c ← (do
                              let x ← (do
                                let x ← (pure expr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                                pure (Value.bool b))
                              let b ← Clj.asBool x
                              pure (Value.bool (!b)))
                            let b ← Clj.asBool c
                            if b then
                              do
                                constant := (← (pure (Value.bool false)))
                                do
                                  s := (← (do
                                    let r ← (pure s)
                                    Clj.nextV r))
                                  pure ()
                            else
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
                let c ← ((do
                  let x ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let p ← Clj.asBool x
                  if p then
                    (do
                      let y ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let q ← Clj.asBool y
                      pure (Value.bool q))
                  else pure (Value.bool false)))
                let b ← Clj.asBool c
                if b then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let x ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let p ← Clj.asBool x
                        if p then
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
                    let c ← (pure constant)
                    let b ← Clj.asBool c
                    if b then
                      do
                        let mut set := (← (pure (Value.setv [])))
                        do
                          let mut i := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let c ← (do
                                  let a0 ← (pure i)
                                  let a1 ← (do
                                    let r ← (pure keys)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let b ← Clj.asBool c
                                if b then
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
  partial def SetExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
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
  partial def VectorExpr_parse (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 2 then
      .error (.arity "clojure.lang.Compiler.VectorExpr/parse" args.length)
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
                  let c ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (pure form)
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let b ← Clj.asBool c
                  if b then
                    do
                      let v ← (do
                        let a0 ← ((do
                          let x ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool (Clj.identicalV a0 a1)))
                          let p ← Clj.asBool x
                          if p then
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
                          let c ← (do
                            let x ← (do
                              let x ← (pure v)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.LiteralExpr"
                              pure (Value.bool b))
                            let b ← Clj.asBool x
                            pure (Value.bool (!b)))
                          let b ← Clj.asBool c
                          if b then
                            do
                              constant := (← (pure (Value.bool false)))
                              do
                                i := (← (Clj.intAdd i (Value.long 1)))
                                pure ()
                          else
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
                let c ← ((do
                  let x ← (do
                  let x ← (pure form)
                  let b ← Clj.isInstance x "clojure.lang.IObj"
                  pure (Value.bool b))
                  let p ← Clj.asBool x
                  if p then
                    (do
                      let y ← (do
                  let a0 ← (do
                    let r ← (pure form)
                    pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let q ← Clj.asBool y
                      pure (Value.bool q))
                  else pure (Value.bool false)))
                let b ← Clj.asBool c
                if b then
                  do
                    let a0 ← (pure ret)
                    let a1 ← (do
                      let a0 ← ((do
                        let x ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool (Clj.identicalV a0 a1)))
                        let p ← Clj.asBool x
                        if p then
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
                    let c ← (pure constant)
                    let b ← Clj.asBool c
                    if b then
                      do
                        let mut rv := (← (pure (Value.vec [])))
                        do
                          let mut i_1 := (← (pure (Value.long 0)))
                          do
                            let mut done2 := false
                            while !done2 do
                              do
                                let c ← (do
                                  let a0 ← (pure i_1)
                                  let a1 ← (do
                                    let r ← (pure args)
                                    Clj.javaCountV r)
                                  Clj.lt a0 a1)
                                let b ← Clj.asBool c
                                if b then
                                  do
                                    let ve ← (do
                                      let r ← (pure args)
                                      let a0 ← (pure i_1)
                                      Clj.vectorNthV r a0)
                                    do
                                      rv := (← (do
                                        let r ← (pure rv)
                                        let a0 ← (do
                                          let r ← (pure ve)
                                          call r "val" [])
                                        Clj.conjV r a0))
                                      do
                                        i_1 := (← (Clj.intAdd i_1 (Value.long 1)))
                                        pure ()
                                else
                                  done2 := true
                          do
                            let a0 ← (pure rv)
                            ConstantExpr_new call [a0]
                    else
                      pure ret
  partial def VectorExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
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
  partial def InvokeExpr_parse (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 2 then
      .error (.arity "clojure.lang.Compiler.InvokeExpr/parse" args.length)
    else
      let mut context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let tailPosition ← (pure (Value.bool false))
        do
          let c ← (do
            let a0 ← (pure context)
            let a1 ← (pure (Value.kw "EVAL"))
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let b ← Clj.asBool c
          if b then
            do
              context := (← (pure (Value.kw "EXPRESSION")))
              do
                let fexpr ← (do
                  let a0 ← (pure context)
                  let a1 ← (do
                    let r ← (pure form)
                    Clj.firstV r)
                  Compiler_analyze_2 call [a0, a1])
                do
                  let c ← ((do
                    let x ← ((do
                    let x ← (do
                    let x ← (pure fexpr)
                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                    pure (Value.bool b))
                    let p ← Clj.asBool x
                    if p then
                      (do
                        let y ← (do
                    let r ← (do
                      let o ← (pure fexpr)
                      Clj.jfield o "var")
                    let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/INSTANCE")
                    Clj.equivV r a0)
                        let q ← Clj.asBool y
                        pure (Value.bool q))
                    else pure (Value.bool false)))
                    let p ← Clj.asBool x
                    if p then
                      (do
                        let y ← (do
                    let a0 ← (do
                      let a0 ← (pure form)
                      Clj.javaCountV a0)
                    let a1 ← (pure (Value.long 3))
                    pure (Value.bool (Clj.identicalV a0 a1)))
                        let q ← Clj.asBool y
                        pure (Value.bool q))
                    else pure (Value.bool false)))
                  let b ← Clj.asBool c
                  if b then
                    do
                      let sexpr ← (do
                        let a0 ← (pure (Value.kw "EXPRESSION"))
                        let a1 ← (do
                          let a0 ← (pure form)
                          Clj.secondV a0)
                        Compiler_analyze_2 call [a0, a1])
                      do
                        let c ← (do
                          let x ← (pure sexpr)
                          let b ← Clj.isInstance x "clojure.lang.Compiler.ConstantExpr"
                          pure (Value.bool b))
                        let b ← Clj.asBool c
                        if b then
                          do
                            let val ← (do
                              let r ← (pure sexpr)
                              call r "val" [])
                            do
                              let c ← (do
                                let x ← (pure val)
                                let b ← Clj.isInstance x "java.lang.Class"
                                pure (Value.bool b))
                              let b ← Clj.asBool c
                              if b then
                                Clj.externalV "unmodeled new: clojure.lang.Compiler.InstanceOfExpr"
                              else
                                do
                                  let c ← ((do
                                    let x ← ((do
                                    let x ← (do
                                    let a0 ← (pure (Value.bool false))
                                    let b ← Clj.asBool a0
                                    pure (Value.bool b))
                                    let p ← Clj.asBool x
                                    if p then
                                      (do
                                        let y ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                    pure (Value.bool b))
                                        let q ← Clj.asBool y
                                        pure (Value.bool q))
                                    else pure (Value.bool false)))
                                    let p ← Clj.asBool x
                                    if p then
                                      (do
                                        let y ← (do
                                    let a0 ← (pure context)
                                    let a1 ← (pure (Value.kw "EVAL"))
                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let q ← Clj.asBool y
                                        pure (Value.bool q))
                                    else pure (Value.bool false)))
                                  let b ← Clj.asBool c
                                  if b then
                                    do
                                      let v ← (do
                                        let o ← (pure fexpr)
                                        Clj.jfield o "var")
                                      do
                                        let c ← ((do
                                          let x ← (do
                                          let x ← (do
                                            let r ← (pure v)
                                            call r "isDynamic" [])
                                          let b ← Clj.asBool x
                                          pure (Value.bool (!b)))
                                          let p ← Clj.asBool x
                                          if p then
                                            (do
                                              let y ← (do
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
                                              let q ← Clj.asBool y
                                              pure (Value.bool q))
                                          else pure (Value.bool false)))
                                        let b ← Clj.asBool c
                                        if b then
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
                                                          let x ← (do
                                                          let a0 ← (pure formtag)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let p ← Clj.asBool x
                                                          if p then
                                                            pure formtag
                                                          else
                                                            (do
                                                              let x ← (do
                                                              let a0 ← (pure sigtag)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                pure sigtag
                                                              else
                                                                pure vtag)))
                                                        let a3 ← (pure tailPosition)
                                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                                      do
                                                        let c ← (do
                                                          let a0 ← (pure ret)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          pure ret
                                                        else
                                                          do
                                                            let c ← ((do
                                                              let x ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                              pure (Value.bool b))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                (do
                                                                  let y ← (do
                                                              let a0 ← (pure context)
                                                              let a1 ← (pure (Value.kw "EVAL"))
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let q ← Clj.asBool y
                                                                  pure (Value.bool q))
                                                              else pure (Value.bool false)))
                                                            let b ← Clj.asBool c
                                                            if b then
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
                                                                      let mut s_2 := (← (do
                                                                        let a0 ← (pure arglists)
                                                                        Clj.seqV a0))
                                                                      do
                                                                        let mut done2 := false
                                                                        while !done2 do
                                                                          do
                                                                            let c ← (do
                                                                              let a0 ← (pure s_2)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              do
                                                                                let mut args_3 := (← (do
                                                                                  let r ← (pure s_2)
                                                                                  Clj.firstV r))
                                                                                do
                                                                                  let c ← (do
                                                                                    let a0 ← (do
                                                                                      let r ← (pure args_3)
                                                                                      Clj.javaCountV r)
                                                                                    let a1 ← (pure arity)
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let b ← Clj.asBool c
                                                                                  if b then
                                                                                    do
                                                                                      let primc ← (do
                                                                                        let a0 ← (pure args_3)
                                                                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                                      do
                                                                                        let c ← (do
                                                                                          let a0 ← (pure primc)
                                                                                          let a1 ← (pure Value.nil)
                                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                        let b ← Clj.asBool c
                                                                                        if b then
                                                                                          do
                                                                                            let meta_ ← (do
                                                                                              let a0 ← (do
                                                                                                let a0 ← (pure Value.nil)
                                                                                                let a1 ← (pure Value.nil)
                                                                                                Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                              let a1 ← (pure Value.nil)
                                                                                              Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                            do
                                                                                              let _ ← (Clj.externalV "Java return inside loop")
                                                                                        else
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java break")
                                                                                  else
                                                                                    do
                                                                                      s_2 := (← (do
                                                                                        let r ← (pure s_2)
                                                                                        Clj.nextV r))
                                                                                      pure ()
                                                                            else
                                                                              done2 := true
                                                                      do
                                                                        let c ← ((do
                                                                          let x ← ((do
                                                                          let x ← (do
                                                                          let x ← (pure fexpr)
                                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                          pure (Value.bool b))
                                                                          let p ← Clj.asBool x
                                                                          if p then
                                                                            (do
                                                                              let y ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure form)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 2))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let q ← Clj.asBool y
                                                                              pure (Value.bool q))
                                                                          else pure (Value.bool false)))
                                                                          let p ← Clj.asBool x
                                                                          if p then
                                                                            (do
                                                                              let y ← (pure (Value.bool false))
                                                                              let q ← Clj.asBool y
                                                                              pure (Value.bool q))
                                                                          else pure (Value.bool false)))
                                                                        let b ← Clj.asBool c
                                                                        if b then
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
                                                                            let mut args := (← (pure (Value.vec [])))
                                                                            do
                                                                              let mut s := (← (do
                                                                                let a0 ← (do
                                                                                  let r ← (pure form)
                                                                                  Clj.nextV r)
                                                                                Clj.seqV a0))
                                                                              do
                                                                                let mut done1 := false
                                                                                while !done1 do
                                                                                  do
                                                                                    let c ← (do
                                                                                      let a0 ← (pure s)
                                                                                      let a1 ← (pure Value.nil)
                                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                    let b ← Clj.asBool c
                                                                                    if b then
                                                                                      do
                                                                                        args := (← (do
                                                                                          let r ← (pure args)
                                                                                          let a0 ← (do
                                                                                            let a0 ← (pure context)
                                                                                            let a1 ← (do
                                                                                              let r ← (pure s)
                                                                                              Clj.firstV r)
                                                                                            Compiler_analyze_2 call [a0, a1])
                                                                                          Clj.conjV r a0))
                                                                                        do
                                                                                          s := (← (do
                                                                                            let r ← (pure s)
                                                                                            Clj.nextV r))
                                                                                          pure ()
                                                                                    else
                                                                                      done1 := true
                                                                              do
                                                                                let c ← (do
                                                                                  let x ← (pure fexpr)
                                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                                  pure (Value.bool b))
                                                                                let b ← Clj.asBool c
                                                                                if b then
                                                                                  do
                                                                                    let c ← (do
                                                                                      let a0 ← (do
                                                                                        let a0 ← (pure args)
                                                                                        Clj.javaCountV a0)
                                                                                      let a1 ← (pure (Value.long 0))
                                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let b ← Clj.asBool c
                                                                                    if b then
                                                                                      pure fexpr
                                                                                    else
                                                                                      Clj.externalV "Java throw at line None"
                                                                                else
                                                                                  do
                                                                                    let c ← (do
                                                                                      let x ← (pure fexpr)
                                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                                      pure (Value.bool b))
                                                                                    let b ← Clj.asBool c
                                                                                    if b then
                                                                                      do
                                                                                        let qmexpr ← (pure fexpr)
                                                                                        do
                                                                                          let c ← ((do
                                                                                            let x ← (do
                                                                                            let a0 ← (do
                                                                                              let o ← (pure qmexpr)
                                                                                              Clj.jfield o "kind")
                                                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                            let p ← Clj.asBool x
                                                                                            if p then
                                                                                              (do
                                                                                                let y ← (do
                                                                                            let a0 ← (do
                                                                                              let a0 ← (pure args)
                                                                                              Clj.javaCountV a0)
                                                                                            let a1 ← (pure (Value.long 0))
                                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                                let q ← Clj.asBool y
                                                                                                pure (Value.bool q))
                                                                                            else pure (Value.bool false)))
                                                                                          let b ← Clj.asBool c
                                                                                          if b then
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
                                                                                              let a6 ← (pure args)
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
                                                                                        let a5 ← (pure args)
                                                                                        let a6 ← (pure tailPosition)
                                                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                            else
                                                              do
                                                                let c ← ((do
                                                                  let x ← ((do
                                                                  let x ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                  pure (Value.bool b))
                                                                  let p ← Clj.asBool x
                                                                  if p then
                                                                    (do
                                                                      let y ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure form)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 2))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let q ← Clj.asBool y
                                                                      pure (Value.bool q))
                                                                  else pure (Value.bool false)))
                                                                  let p ← Clj.asBool x
                                                                  if p then
                                                                    (do
                                                                      let y ← (pure (Value.bool false))
                                                                      let q ← Clj.asBool y
                                                                      pure (Value.bool q))
                                                                  else pure (Value.bool false)))
                                                                let b ← Clj.asBool c
                                                                if b then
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
                                                                    let mut args := (← (pure (Value.vec [])))
                                                                    do
                                                                      let mut s := (← (do
                                                                        let a0 ← (do
                                                                          let r ← (pure form)
                                                                          Clj.nextV r)
                                                                        Clj.seqV a0))
                                                                      do
                                                                        let mut done1 := false
                                                                        while !done1 do
                                                                          do
                                                                            let c ← (do
                                                                              let a0 ← (pure s)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              do
                                                                                args := (← (do
                                                                                  let r ← (pure args)
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure context)
                                                                                    let a1 ← (do
                                                                                      let r ← (pure s)
                                                                                      Clj.firstV r)
                                                                                    Compiler_analyze_2 call [a0, a1])
                                                                                  Clj.conjV r a0))
                                                                                do
                                                                                  s := (← (do
                                                                                    let r ← (pure s)
                                                                                    Clj.nextV r))
                                                                                  pure ()
                                                                            else
                                                                              done1 := true
                                                                      do
                                                                        let c ← (do
                                                                          let x ← (pure fexpr)
                                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                          pure (Value.bool b))
                                                                        let b ← Clj.asBool c
                                                                        if b then
                                                                          do
                                                                            let c ← (do
                                                                              let a0 ← (do
                                                                                let a0 ← (pure args)
                                                                                Clj.javaCountV a0)
                                                                              let a1 ← (pure (Value.long 0))
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              pure fexpr
                                                                            else
                                                                              Clj.externalV "Java throw at line None"
                                                                        else
                                                                          do
                                                                            let c ← (do
                                                                              let x ← (pure fexpr)
                                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                              pure (Value.bool b))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              do
                                                                                let qmexpr ← (pure fexpr)
                                                                                do
                                                                                  let c ← ((do
                                                                                    let x ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure qmexpr)
                                                                                      Clj.jfield o "kind")
                                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let p ← Clj.asBool x
                                                                                    if p then
                                                                                      (do
                                                                                        let y ← (do
                                                                                    let a0 ← (do
                                                                                      let a0 ← (pure args)
                                                                                      Clj.javaCountV a0)
                                                                                    let a1 ← (pure (Value.long 0))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let q ← Clj.asBool y
                                                                                        pure (Value.bool q))
                                                                                    else pure (Value.bool false)))
                                                                                  let b ← Clj.asBool c
                                                                                  if b then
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
                                                                                      let a6 ← (pure args)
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
                                                                                let a5 ← (pure args)
                                                                                let a6 ← (pure tailPosition)
                                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                        else
                                          do
                                            let c ← ((do
                                              let x ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                              pure (Value.bool b))
                                              let p ← Clj.asBool x
                                              if p then
                                                (do
                                                  let y ← (do
                                              let a0 ← (pure context)
                                              let a1 ← (pure (Value.kw "EVAL"))
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let q ← Clj.asBool y
                                                  pure (Value.bool q))
                                              else pure (Value.bool false)))
                                            let b ← Clj.asBool c
                                            if b then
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
                                                      let mut s_2 := (← (do
                                                        let a0 ← (pure arglists)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done2 := false
                                                        while !done2 do
                                                          do
                                                            let c ← (do
                                                              let a0 ← (pure s_2)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let mut args_3 := (← (do
                                                                  let r ← (pure s_2)
                                                                  Clj.firstV r))
                                                                do
                                                                  let c ← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure args_3)
                                                                      Clj.javaCountV r)
                                                                    let a1 ← (pure arity)
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      let primc ← (do
                                                                        let a0 ← (pure args_3)
                                                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                      do
                                                                        let c ← (do
                                                                          let a0 ← (pure primc)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let b ← Clj.asBool c
                                                                        if b then
                                                                          do
                                                                            let meta_ ← (do
                                                                              let a0 ← (do
                                                                                let a0 ← (pure Value.nil)
                                                                                let a1 ← (pure Value.nil)
                                                                                Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                              let a1 ← (pure Value.nil)
                                                                              Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                            do
                                                                              let _ ← (Clj.externalV "Java return inside loop")
                                                                        else
                                                                          do
                                                                            let _ ← (Clj.externalV "Java break")
                                                                  else
                                                                    do
                                                                      s_2 := (← (do
                                                                        let r ← (pure s_2)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                            else
                                                              done2 := true
                                                      do
                                                        let c ← ((do
                                                          let x ← ((do
                                                          let x ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                          pure (Value.bool b))
                                                          let p ← Clj.asBool x
                                                          if p then
                                                            (do
                                                              let y ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure form)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 2))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let q ← Clj.asBool y
                                                              pure (Value.bool q))
                                                          else pure (Value.bool false)))
                                                          let p ← Clj.asBool x
                                                          if p then
                                                            (do
                                                              let y ← (pure (Value.bool false))
                                                              let q ← Clj.asBool y
                                                              pure (Value.bool q))
                                                          else pure (Value.bool false)))
                                                        let b ← Clj.asBool c
                                                        if b then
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
                                                            let mut args := (← (pure (Value.vec [])))
                                                            do
                                                              let mut s := (← (do
                                                                let a0 ← (do
                                                                  let r ← (pure form)
                                                                  Clj.nextV r)
                                                                Clj.seqV a0))
                                                              do
                                                                let mut done1 := false
                                                                while !done1 do
                                                                  do
                                                                    let c ← (do
                                                                      let a0 ← (pure s)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      do
                                                                        args := (← (do
                                                                          let r ← (pure args)
                                                                          let a0 ← (do
                                                                            let a0 ← (pure context)
                                                                            let a1 ← (do
                                                                              let r ← (pure s)
                                                                              Clj.firstV r)
                                                                            Compiler_analyze_2 call [a0, a1])
                                                                          Clj.conjV r a0))
                                                                        do
                                                                          s := (← (do
                                                                            let r ← (pure s)
                                                                            Clj.nextV r))
                                                                          pure ()
                                                                    else
                                                                      done1 := true
                                                              do
                                                                let c ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                  pure (Value.bool b))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    let c ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      pure fexpr
                                                                    else
                                                                      Clj.externalV "Java throw at line None"
                                                                else
                                                                  do
                                                                    let c ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                      pure (Value.bool b))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      do
                                                                        let qmexpr ← (pure fexpr)
                                                                        do
                                                                          let c ← ((do
                                                                            let x ← (do
                                                                            let a0 ← (do
                                                                              let o ← (pure qmexpr)
                                                                              Clj.jfield o "kind")
                                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let p ← Clj.asBool x
                                                                            if p then
                                                                              (do
                                                                                let y ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let q ← Clj.asBool y
                                                                                pure (Value.bool q))
                                                                            else pure (Value.bool false)))
                                                                          let b ← Clj.asBool c
                                                                          if b then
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
                                                                              let a6 ← (pure args)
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
                                                                        let a5 ← (pure args)
                                                                        let a6 ← (pure tailPosition)
                                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                            else
                                              do
                                                let c ← ((do
                                                  let x ← ((do
                                                  let x ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                  pure (Value.bool b))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    (do
                                                      let y ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure form)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 2))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let q ← Clj.asBool y
                                                      pure (Value.bool q))
                                                  else pure (Value.bool false)))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    (do
                                                      let y ← (pure (Value.bool false))
                                                      let q ← Clj.asBool y
                                                      pure (Value.bool q))
                                                  else pure (Value.bool false)))
                                                let b ← Clj.asBool c
                                                if b then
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
                                                    let mut args := (← (pure (Value.vec [])))
                                                    do
                                                      let mut s := (← (do
                                                        let a0 ← (do
                                                          let r ← (pure form)
                                                          Clj.nextV r)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done1 := false
                                                        while !done1 do
                                                          do
                                                            let c ← (do
                                                              let a0 ← (pure s)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                args := (← (do
                                                                  let r ← (pure args)
                                                                  let a0 ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (do
                                                                      let r ← (pure s)
                                                                      Clj.firstV r)
                                                                    Compiler_analyze_2 call [a0, a1])
                                                                  Clj.conjV r a0))
                                                                do
                                                                  s := (← (do
                                                                    let r ← (pure s)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                            else
                                                              done1 := true
                                                      do
                                                        let c ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                          pure (Value.bool b))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            let c ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              pure fexpr
                                                            else
                                                              Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let c ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                              pure (Value.bool b))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let qmexpr ← (pure fexpr)
                                                                do
                                                                  let c ← ((do
                                                                    let x ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure qmexpr)
                                                                      Clj.jfield o "kind")
                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let p ← Clj.asBool x
                                                                    if p then
                                                                      (do
                                                                        let y ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let q ← Clj.asBool y
                                                                        pure (Value.bool q))
                                                                    else pure (Value.bool false)))
                                                                  let b ← Clj.asBool c
                                                                  if b then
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
                                                                      let a6 ← (pure args)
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
                                                                let a5 ← (pure args)
                                                                let a6 ← (pure tailPosition)
                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let c ← ((do
                                        let x ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                        pure (Value.bool b))
                                        let p ← Clj.asBool x
                                        if p then
                                          (do
                                            let y ← (do
                                        let a0 ← (pure context)
                                        let a1 ← (pure (Value.kw "EVAL"))
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let q ← Clj.asBool y
                                            pure (Value.bool q))
                                        else pure (Value.bool false)))
                                      let b ← Clj.asBool c
                                      if b then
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
                                                let mut s_2 := (← (do
                                                  let a0 ← (pure arglists)
                                                  Clj.seqV a0))
                                                do
                                                  let mut done2 := false
                                                  while !done2 do
                                                    do
                                                      let c ← (do
                                                        let a0 ← (pure s_2)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let mut args_3 := (← (do
                                                            let r ← (pure s_2)
                                                            Clj.firstV r))
                                                          do
                                                            let c ← (do
                                                              let a0 ← (do
                                                                let r ← (pure args_3)
                                                                Clj.javaCountV r)
                                                              let a1 ← (pure arity)
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let primc ← (do
                                                                  let a0 ← (pure args_3)
                                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                do
                                                                  let c ← (do
                                                                    let a0 ← (pure primc)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      let meta_ ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure Value.nil)
                                                                          let a1 ← (pure Value.nil)
                                                                          Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                        let a1 ← (pure Value.nil)
                                                                        Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                      do
                                                                        let _ ← (Clj.externalV "Java return inside loop")
                                                                  else
                                                                    do
                                                                      let _ ← (Clj.externalV "Java break")
                                                            else
                                                              do
                                                                s_2 := (← (do
                                                                  let r ← (pure s_2)
                                                                  Clj.nextV r))
                                                                pure ()
                                                      else
                                                        done2 := true
                                                do
                                                  let c ← ((do
                                                    let x ← ((do
                                                    let x ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                    pure (Value.bool b))
                                                    let p ← Clj.asBool x
                                                    if p then
                                                      (do
                                                        let y ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure form)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 2))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let q ← Clj.asBool y
                                                        pure (Value.bool q))
                                                    else pure (Value.bool false)))
                                                    let p ← Clj.asBool x
                                                    if p then
                                                      (do
                                                        let y ← (pure (Value.bool false))
                                                        let q ← Clj.asBool y
                                                        pure (Value.bool q))
                                                    else pure (Value.bool false)))
                                                  let b ← Clj.asBool c
                                                  if b then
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
                                                      let mut args := (← (pure (Value.vec [])))
                                                      do
                                                        let mut s := (← (do
                                                          let a0 ← (do
                                                            let r ← (pure form)
                                                            Clj.nextV r)
                                                          Clj.seqV a0))
                                                        do
                                                          let mut done1 := false
                                                          while !done1 do
                                                            do
                                                              let c ← (do
                                                                let a0 ← (pure s)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  args := (← (do
                                                                    let r ← (pure args)
                                                                    let a0 ← (do
                                                                      let a0 ← (pure context)
                                                                      let a1 ← (do
                                                                        let r ← (pure s)
                                                                        Clj.firstV r)
                                                                      Compiler_analyze_2 call [a0, a1])
                                                                    Clj.conjV r a0))
                                                                  do
                                                                    s := (← (do
                                                                      let r ← (pure s)
                                                                      Clj.nextV r))
                                                                    pure ()
                                                              else
                                                                done1 := true
                                                        do
                                                          let c ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                            pure (Value.bool b))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let c ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                pure fexpr
                                                              else
                                                                Clj.externalV "Java throw at line None"
                                                          else
                                                            do
                                                              let c ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                pure (Value.bool b))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  let qmexpr ← (pure fexpr)
                                                                  do
                                                                    let c ← ((do
                                                                      let x ← (do
                                                                      let a0 ← (do
                                                                        let o ← (pure qmexpr)
                                                                        Clj.jfield o "kind")
                                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let p ← Clj.asBool x
                                                                      if p then
                                                                        (do
                                                                          let y ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let q ← Clj.asBool y
                                                                          pure (Value.bool q))
                                                                      else pure (Value.bool false)))
                                                                    let b ← Clj.asBool c
                                                                    if b then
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
                                                                        let a6 ← (pure args)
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
                                                                  let a5 ← (pure args)
                                                                  let a6 ← (pure tailPosition)
                                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                      else
                                        do
                                          let c ← ((do
                                            let x ← ((do
                                            let x ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                            pure (Value.bool b))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (do
                                            let a0 ← (do
                                              let a0 ← (pure form)
                                              Clj.javaCountV a0)
                                            let a1 ← (pure (Value.long 2))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (pure (Value.bool false))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                          let b ← Clj.asBool c
                                          if b then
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
                                              let mut args := (← (pure (Value.vec [])))
                                              do
                                                let mut s := (← (do
                                                  let a0 ← (do
                                                    let r ← (pure form)
                                                    Clj.nextV r)
                                                  Clj.seqV a0))
                                                do
                                                  let mut done1 := false
                                                  while !done1 do
                                                    do
                                                      let c ← (do
                                                        let a0 ← (pure s)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          args := (← (do
                                                            let r ← (pure args)
                                                            let a0 ← (do
                                                              let a0 ← (pure context)
                                                              let a1 ← (do
                                                                let r ← (pure s)
                                                                Clj.firstV r)
                                                              Compiler_analyze_2 call [a0, a1])
                                                            Clj.conjV r a0))
                                                          do
                                                            s := (← (do
                                                              let r ← (pure s)
                                                              Clj.nextV r))
                                                            pure ()
                                                      else
                                                        done1 := true
                                                do
                                                  let c ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                    pure (Value.bool b))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let c ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure args)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 0))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        pure fexpr
                                                      else
                                                        Clj.externalV "Java throw at line None"
                                                  else
                                                    do
                                                      let c ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                        pure (Value.bool b))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let qmexpr ← (pure fexpr)
                                                          do
                                                            let c ← ((do
                                                              let x ← (do
                                                              let a0 ← (do
                                                                let o ← (pure qmexpr)
                                                                Clj.jfield o "kind")
                                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                (do
                                                                  let y ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let q ← Clj.asBool y
                                                                  pure (Value.bool q))
                                                              else pure (Value.bool false)))
                                                            let b ← Clj.asBool c
                                                            if b then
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
                                                                let a6 ← (pure args)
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
                                                          let a5 ← (pure args)
                                                          let a6 ← (pure tailPosition)
                                                          InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let c ← ((do
                              let x ← ((do
                              let x ← (do
                              let a0 ← (pure (Value.bool false))
                              let b ← Clj.asBool a0
                              pure (Value.bool b))
                              let p ← Clj.asBool x
                              if p then
                                (do
                                  let y ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                              pure (Value.bool b))
                                  let q ← Clj.asBool y
                                  pure (Value.bool q))
                              else pure (Value.bool false)))
                              let p ← Clj.asBool x
                              if p then
                                (do
                                  let y ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let q ← Clj.asBool y
                                  pure (Value.bool q))
                              else pure (Value.bool false)))
                            let b ← Clj.asBool c
                            if b then
                              do
                                let v ← (do
                                  let o ← (pure fexpr)
                                  Clj.jfield o "var")
                                do
                                  let c ← ((do
                                    let x ← (do
                                    let x ← (do
                                      let r ← (pure v)
                                      call r "isDynamic" [])
                                    let b ← Clj.asBool x
                                    pure (Value.bool (!b)))
                                    let p ← Clj.asBool x
                                    if p then
                                      (do
                                        let y ← (do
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
                                        let q ← Clj.asBool y
                                        pure (Value.bool q))
                                    else pure (Value.bool false)))
                                  let b ← Clj.asBool c
                                  if b then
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
                                                    let x ← (do
                                                    let a0 ← (pure formtag)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let p ← Clj.asBool x
                                                    if p then
                                                      pure formtag
                                                    else
                                                      (do
                                                        let x ← (do
                                                        let a0 ← (pure sigtag)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          pure sigtag
                                                        else
                                                          pure vtag)))
                                                  let a3 ← (pure tailPosition)
                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                                do
                                                  let c ← (do
                                                    let a0 ← (pure ret)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    pure ret
                                                  else
                                                    do
                                                      let c ← ((do
                                                        let x ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                        pure (Value.bool b))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (do
                                                        let a0 ← (pure context)
                                                        let a1 ← (pure (Value.kw "EVAL"))
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                      let b ← Clj.asBool c
                                                      if b then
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
                                                                let mut s_2 := (← (do
                                                                  let a0 ← (pure arglists)
                                                                  Clj.seqV a0))
                                                                do
                                                                  let mut done2 := false
                                                                  while !done2 do
                                                                    do
                                                                      let c ← (do
                                                                        let a0 ← (pure s_2)
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          let mut args_3 := (← (do
                                                                            let r ← (pure s_2)
                                                                            Clj.firstV r))
                                                                          do
                                                                            let c ← (do
                                                                              let a0 ← (do
                                                                                let r ← (pure args_3)
                                                                                Clj.javaCountV r)
                                                                              let a1 ← (pure arity)
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              do
                                                                                let primc ← (do
                                                                                  let a0 ← (pure args_3)
                                                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                                do
                                                                                  let c ← (do
                                                                                    let a0 ← (pure primc)
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let b ← Clj.asBool c
                                                                                  if b then
                                                                                    do
                                                                                      let meta_ ← (do
                                                                                        let a0 ← (do
                                                                                          let a0 ← (pure Value.nil)
                                                                                          let a1 ← (pure Value.nil)
                                                                                          Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                        let a1 ← (pure Value.nil)
                                                                                        Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                      do
                                                                                        let _ ← (Clj.externalV "Java return inside loop")
                                                                                  else
                                                                                    do
                                                                                      let _ ← (Clj.externalV "Java break")
                                                                            else
                                                                              do
                                                                                s_2 := (← (do
                                                                                  let r ← (pure s_2)
                                                                                  Clj.nextV r))
                                                                                pure ()
                                                                      else
                                                                        done2 := true
                                                                do
                                                                  let c ← ((do
                                                                    let x ← ((do
                                                                    let x ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                    pure (Value.bool b))
                                                                    let p ← Clj.asBool x
                                                                    if p then
                                                                      (do
                                                                        let y ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure form)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 2))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let q ← Clj.asBool y
                                                                        pure (Value.bool q))
                                                                    else pure (Value.bool false)))
                                                                    let p ← Clj.asBool x
                                                                    if p then
                                                                      (do
                                                                        let y ← (pure (Value.bool false))
                                                                        let q ← Clj.asBool y
                                                                        pure (Value.bool q))
                                                                    else pure (Value.bool false)))
                                                                  let b ← Clj.asBool c
                                                                  if b then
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
                                                                      let mut args := (← (pure (Value.vec [])))
                                                                      do
                                                                        let mut s := (← (do
                                                                          let a0 ← (do
                                                                            let r ← (pure form)
                                                                            Clj.nextV r)
                                                                          Clj.seqV a0))
                                                                        do
                                                                          let mut done1 := false
                                                                          while !done1 do
                                                                            do
                                                                              let c ← (do
                                                                                let a0 ← (pure s)
                                                                                let a1 ← (pure Value.nil)
                                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                              let b ← Clj.asBool c
                                                                              if b then
                                                                                do
                                                                                  args := (← (do
                                                                                    let r ← (pure args)
                                                                                    let a0 ← (do
                                                                                      let a0 ← (pure context)
                                                                                      let a1 ← (do
                                                                                        let r ← (pure s)
                                                                                        Clj.firstV r)
                                                                                      Compiler_analyze_2 call [a0, a1])
                                                                                    Clj.conjV r a0))
                                                                                  do
                                                                                    s := (← (do
                                                                                      let r ← (pure s)
                                                                                      Clj.nextV r))
                                                                                    pure ()
                                                                              else
                                                                                done1 := true
                                                                        do
                                                                          let c ← (do
                                                                            let x ← (pure fexpr)
                                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                            pure (Value.bool b))
                                                                          let b ← Clj.asBool c
                                                                          if b then
                                                                            do
                                                                              let c ← (do
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure args)
                                                                                  Clj.javaCountV a0)
                                                                                let a1 ← (pure (Value.long 0))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let b ← Clj.asBool c
                                                                              if b then
                                                                                pure fexpr
                                                                              else
                                                                                Clj.externalV "Java throw at line None"
                                                                          else
                                                                            do
                                                                              let c ← (do
                                                                                let x ← (pure fexpr)
                                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                                pure (Value.bool b))
                                                                              let b ← Clj.asBool c
                                                                              if b then
                                                                                do
                                                                                  let qmexpr ← (pure fexpr)
                                                                                  do
                                                                                    let c ← ((do
                                                                                      let x ← (do
                                                                                      let a0 ← (do
                                                                                        let o ← (pure qmexpr)
                                                                                        Clj.jfield o "kind")
                                                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let p ← Clj.asBool x
                                                                                      if p then
                                                                                        (do
                                                                                          let y ← (do
                                                                                      let a0 ← (do
                                                                                        let a0 ← (pure args)
                                                                                        Clj.javaCountV a0)
                                                                                      let a1 ← (pure (Value.long 0))
                                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let q ← Clj.asBool y
                                                                                          pure (Value.bool q))
                                                                                      else pure (Value.bool false)))
                                                                                    let b ← Clj.asBool c
                                                                                    if b then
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
                                                                                        let a6 ← (pure args)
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
                                                                                  let a5 ← (pure args)
                                                                                  let a6 ← (pure tailPosition)
                                                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                      else
                                                        do
                                                          let c ← ((do
                                                            let x ← ((do
                                                            let x ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                            pure (Value.bool b))
                                                            let p ← Clj.asBool x
                                                            if p then
                                                              (do
                                                                let y ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure form)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 2))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let q ← Clj.asBool y
                                                                pure (Value.bool q))
                                                            else pure (Value.bool false)))
                                                            let p ← Clj.asBool x
                                                            if p then
                                                              (do
                                                                let y ← (pure (Value.bool false))
                                                                let q ← Clj.asBool y
                                                                pure (Value.bool q))
                                                            else pure (Value.bool false)))
                                                          let b ← Clj.asBool c
                                                          if b then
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
                                                              let mut args := (← (pure (Value.vec [])))
                                                              do
                                                                let mut s := (← (do
                                                                  let a0 ← (do
                                                                    let r ← (pure form)
                                                                    Clj.nextV r)
                                                                  Clj.seqV a0))
                                                                do
                                                                  let mut done1 := false
                                                                  while !done1 do
                                                                    do
                                                                      let c ← (do
                                                                        let a0 ← (pure s)
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          args := (← (do
                                                                            let r ← (pure args)
                                                                            let a0 ← (do
                                                                              let a0 ← (pure context)
                                                                              let a1 ← (do
                                                                                let r ← (pure s)
                                                                                Clj.firstV r)
                                                                              Compiler_analyze_2 call [a0, a1])
                                                                            Clj.conjV r a0))
                                                                          do
                                                                            s := (← (do
                                                                              let r ← (pure s)
                                                                              Clj.nextV r))
                                                                            pure ()
                                                                      else
                                                                        done1 := true
                                                                do
                                                                  let c ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      let c ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure args)
                                                                          Clj.javaCountV a0)
                                                                        let a1 ← (pure (Value.long 0))
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        pure fexpr
                                                                      else
                                                                        Clj.externalV "Java throw at line None"
                                                                  else
                                                                    do
                                                                      let c ← (do
                                                                        let x ← (pure fexpr)
                                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                        pure (Value.bool b))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          let qmexpr ← (pure fexpr)
                                                                          do
                                                                            let c ← ((do
                                                                              let x ← (do
                                                                              let a0 ← (do
                                                                                let o ← (pure qmexpr)
                                                                                Clj.jfield o "kind")
                                                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let p ← Clj.asBool x
                                                                              if p then
                                                                                (do
                                                                                  let y ← (do
                                                                              let a0 ← (do
                                                                                let a0 ← (pure args)
                                                                                Clj.javaCountV a0)
                                                                              let a1 ← (pure (Value.long 0))
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let q ← Clj.asBool y
                                                                                  pure (Value.bool q))
                                                                              else pure (Value.bool false)))
                                                                            let b ← Clj.asBool c
                                                                            if b then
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
                                                                                let a6 ← (pure args)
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
                                                                          let a5 ← (pure args)
                                                                          let a6 ← (pure tailPosition)
                                                                          InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                  else
                                    do
                                      let c ← ((do
                                        let x ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                        pure (Value.bool b))
                                        let p ← Clj.asBool x
                                        if p then
                                          (do
                                            let y ← (do
                                        let a0 ← (pure context)
                                        let a1 ← (pure (Value.kw "EVAL"))
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let q ← Clj.asBool y
                                            pure (Value.bool q))
                                        else pure (Value.bool false)))
                                      let b ← Clj.asBool c
                                      if b then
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
                                                let mut s_2 := (← (do
                                                  let a0 ← (pure arglists)
                                                  Clj.seqV a0))
                                                do
                                                  let mut done2 := false
                                                  while !done2 do
                                                    do
                                                      let c ← (do
                                                        let a0 ← (pure s_2)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let mut args_3 := (← (do
                                                            let r ← (pure s_2)
                                                            Clj.firstV r))
                                                          do
                                                            let c ← (do
                                                              let a0 ← (do
                                                                let r ← (pure args_3)
                                                                Clj.javaCountV r)
                                                              let a1 ← (pure arity)
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let primc ← (do
                                                                  let a0 ← (pure args_3)
                                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                do
                                                                  let c ← (do
                                                                    let a0 ← (pure primc)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      let meta_ ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure Value.nil)
                                                                          let a1 ← (pure Value.nil)
                                                                          Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                        let a1 ← (pure Value.nil)
                                                                        Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                      do
                                                                        let _ ← (Clj.externalV "Java return inside loop")
                                                                  else
                                                                    do
                                                                      let _ ← (Clj.externalV "Java break")
                                                            else
                                                              do
                                                                s_2 := (← (do
                                                                  let r ← (pure s_2)
                                                                  Clj.nextV r))
                                                                pure ()
                                                      else
                                                        done2 := true
                                                do
                                                  let c ← ((do
                                                    let x ← ((do
                                                    let x ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                    pure (Value.bool b))
                                                    let p ← Clj.asBool x
                                                    if p then
                                                      (do
                                                        let y ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure form)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 2))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let q ← Clj.asBool y
                                                        pure (Value.bool q))
                                                    else pure (Value.bool false)))
                                                    let p ← Clj.asBool x
                                                    if p then
                                                      (do
                                                        let y ← (pure (Value.bool false))
                                                        let q ← Clj.asBool y
                                                        pure (Value.bool q))
                                                    else pure (Value.bool false)))
                                                  let b ← Clj.asBool c
                                                  if b then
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
                                                      let mut args := (← (pure (Value.vec [])))
                                                      do
                                                        let mut s := (← (do
                                                          let a0 ← (do
                                                            let r ← (pure form)
                                                            Clj.nextV r)
                                                          Clj.seqV a0))
                                                        do
                                                          let mut done1 := false
                                                          while !done1 do
                                                            do
                                                              let c ← (do
                                                                let a0 ← (pure s)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  args := (← (do
                                                                    let r ← (pure args)
                                                                    let a0 ← (do
                                                                      let a0 ← (pure context)
                                                                      let a1 ← (do
                                                                        let r ← (pure s)
                                                                        Clj.firstV r)
                                                                      Compiler_analyze_2 call [a0, a1])
                                                                    Clj.conjV r a0))
                                                                  do
                                                                    s := (← (do
                                                                      let r ← (pure s)
                                                                      Clj.nextV r))
                                                                    pure ()
                                                              else
                                                                done1 := true
                                                        do
                                                          let c ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                            pure (Value.bool b))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let c ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                pure fexpr
                                                              else
                                                                Clj.externalV "Java throw at line None"
                                                          else
                                                            do
                                                              let c ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                pure (Value.bool b))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  let qmexpr ← (pure fexpr)
                                                                  do
                                                                    let c ← ((do
                                                                      let x ← (do
                                                                      let a0 ← (do
                                                                        let o ← (pure qmexpr)
                                                                        Clj.jfield o "kind")
                                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let p ← Clj.asBool x
                                                                      if p then
                                                                        (do
                                                                          let y ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let q ← Clj.asBool y
                                                                          pure (Value.bool q))
                                                                      else pure (Value.bool false)))
                                                                    let b ← Clj.asBool c
                                                                    if b then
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
                                                                        let a6 ← (pure args)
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
                                                                  let a5 ← (pure args)
                                                                  let a6 ← (pure tailPosition)
                                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                      else
                                        do
                                          let c ← ((do
                                            let x ← ((do
                                            let x ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                            pure (Value.bool b))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (do
                                            let a0 ← (do
                                              let a0 ← (pure form)
                                              Clj.javaCountV a0)
                                            let a1 ← (pure (Value.long 2))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (pure (Value.bool false))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                          let b ← Clj.asBool c
                                          if b then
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
                                              let mut args := (← (pure (Value.vec [])))
                                              do
                                                let mut s := (← (do
                                                  let a0 ← (do
                                                    let r ← (pure form)
                                                    Clj.nextV r)
                                                  Clj.seqV a0))
                                                do
                                                  let mut done1 := false
                                                  while !done1 do
                                                    do
                                                      let c ← (do
                                                        let a0 ← (pure s)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          args := (← (do
                                                            let r ← (pure args)
                                                            let a0 ← (do
                                                              let a0 ← (pure context)
                                                              let a1 ← (do
                                                                let r ← (pure s)
                                                                Clj.firstV r)
                                                              Compiler_analyze_2 call [a0, a1])
                                                            Clj.conjV r a0))
                                                          do
                                                            s := (← (do
                                                              let r ← (pure s)
                                                              Clj.nextV r))
                                                            pure ()
                                                      else
                                                        done1 := true
                                                do
                                                  let c ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                    pure (Value.bool b))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let c ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure args)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 0))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        pure fexpr
                                                      else
                                                        Clj.externalV "Java throw at line None"
                                                  else
                                                    do
                                                      let c ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                        pure (Value.bool b))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let qmexpr ← (pure fexpr)
                                                          do
                                                            let c ← ((do
                                                              let x ← (do
                                                              let a0 ← (do
                                                                let o ← (pure qmexpr)
                                                                Clj.jfield o "kind")
                                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                (do
                                                                  let y ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let q ← Clj.asBool y
                                                                  pure (Value.bool q))
                                                              else pure (Value.bool false)))
                                                            let b ← Clj.asBool c
                                                            if b then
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
                                                                let a6 ← (pure args)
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
                                                          let a5 ← (pure args)
                                                          let a6 ← (pure tailPosition)
                                                          InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let c ← ((do
                                  let x ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                  pure (Value.bool b))
                                  let p ← Clj.asBool x
                                  if p then
                                    (do
                                      let y ← (do
                                  let a0 ← (pure context)
                                  let a1 ← (pure (Value.kw "EVAL"))
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let q ← Clj.asBool y
                                      pure (Value.bool q))
                                  else pure (Value.bool false)))
                                let b ← Clj.asBool c
                                if b then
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
                                          let mut s_2 := (← (do
                                            let a0 ← (pure arglists)
                                            Clj.seqV a0))
                                          do
                                            let mut done2 := false
                                            while !done2 do
                                              do
                                                let c ← (do
                                                  let a0 ← (pure s_2)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let mut args_3 := (← (do
                                                      let r ← (pure s_2)
                                                      Clj.firstV r))
                                                    do
                                                      let c ← (do
                                                        let a0 ← (do
                                                          let r ← (pure args_3)
                                                          Clj.javaCountV r)
                                                        let a1 ← (pure arity)
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let primc ← (do
                                                            let a0 ← (pure args_3)
                                                            Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                          do
                                                            let c ← (do
                                                              let a0 ← (pure primc)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let meta_ ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure Value.nil)
                                                                    let a1 ← (pure Value.nil)
                                                                    Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                  let a1 ← (pure Value.nil)
                                                                  Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                do
                                                                  let _ ← (Clj.externalV "Java return inside loop")
                                                            else
                                                              do
                                                                let _ ← (Clj.externalV "Java break")
                                                      else
                                                        do
                                                          s_2 := (← (do
                                                            let r ← (pure s_2)
                                                            Clj.nextV r))
                                                          pure ()
                                                else
                                                  done2 := true
                                          do
                                            let c ← ((do
                                              let x ← ((do
                                              let x ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                              pure (Value.bool b))
                                              let p ← Clj.asBool x
                                              if p then
                                                (do
                                                  let y ← (do
                                              let a0 ← (do
                                                let a0 ← (pure form)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 2))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let q ← Clj.asBool y
                                                  pure (Value.bool q))
                                              else pure (Value.bool false)))
                                              let p ← Clj.asBool x
                                              if p then
                                                (do
                                                  let y ← (pure (Value.bool false))
                                                  let q ← Clj.asBool y
                                                  pure (Value.bool q))
                                              else pure (Value.bool false)))
                                            let b ← Clj.asBool c
                                            if b then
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
                                                let mut args := (← (pure (Value.vec [])))
                                                do
                                                  let mut s := (← (do
                                                    let a0 ← (do
                                                      let r ← (pure form)
                                                      Clj.nextV r)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done1 := false
                                                    while !done1 do
                                                      do
                                                        let c ← (do
                                                          let a0 ← (pure s)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            args := (← (do
                                                              let r ← (pure args)
                                                              let a0 ← (do
                                                                let a0 ← (pure context)
                                                                let a1 ← (do
                                                                  let r ← (pure s)
                                                                  Clj.firstV r)
                                                                Compiler_analyze_2 call [a0, a1])
                                                              Clj.conjV r a0))
                                                            do
                                                              s := (← (do
                                                                let r ← (pure s)
                                                                Clj.nextV r))
                                                              pure ()
                                                        else
                                                          done1 := true
                                                  do
                                                    let c ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                      pure (Value.bool b))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let c ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          pure fexpr
                                                        else
                                                          Clj.externalV "Java throw at line None"
                                                    else
                                                      do
                                                        let c ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                          pure (Value.bool b))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            let qmexpr ← (pure fexpr)
                                                            do
                                                              let c ← ((do
                                                                let x ← (do
                                                                let a0 ← (do
                                                                  let o ← (pure qmexpr)
                                                                  Clj.jfield o "kind")
                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let p ← Clj.asBool x
                                                                if p then
                                                                  (do
                                                                    let y ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let q ← Clj.asBool y
                                                                    pure (Value.bool q))
                                                                else pure (Value.bool false)))
                                                              let b ← Clj.asBool c
                                                              if b then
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
                                                                  let a6 ← (pure args)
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
                                                            let a5 ← (pure args)
                                                            let a6 ← (pure tailPosition)
                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                else
                                  do
                                    let c ← ((do
                                      let x ← ((do
                                      let x ← (do
                                      let x ← (pure fexpr)
                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                      pure (Value.bool b))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (do
                                      let a0 ← (do
                                        let a0 ← (pure form)
                                        Clj.javaCountV a0)
                                      let a1 ← (pure (Value.long 2))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (pure (Value.bool false))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                    let b ← Clj.asBool c
                                    if b then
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
                                        let mut args := (← (pure (Value.vec [])))
                                        do
                                          let mut s := (← (do
                                            let a0 ← (do
                                              let r ← (pure form)
                                              Clj.nextV r)
                                            Clj.seqV a0))
                                          do
                                            let mut done1 := false
                                            while !done1 do
                                              do
                                                let c ← (do
                                                  let a0 ← (pure s)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    args := (← (do
                                                      let r ← (pure args)
                                                      let a0 ← (do
                                                        let a0 ← (pure context)
                                                        let a1 ← (do
                                                          let r ← (pure s)
                                                          Clj.firstV r)
                                                        Compiler_analyze_2 call [a0, a1])
                                                      Clj.conjV r a0))
                                                    do
                                                      s := (← (do
                                                        let r ← (pure s)
                                                        Clj.nextV r))
                                                      pure ()
                                                else
                                                  done1 := true
                                          do
                                            let c ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                              pure (Value.bool b))
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                let c ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure args)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 0))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                let b ← Clj.asBool c
                                                if b then
                                                  pure fexpr
                                                else
                                                  Clj.externalV "Java throw at line None"
                                            else
                                              do
                                                let c ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                  pure (Value.bool b))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let qmexpr ← (pure fexpr)
                                                    do
                                                      let c ← ((do
                                                        let x ← (do
                                                        let a0 ← (do
                                                          let o ← (pure qmexpr)
                                                          Clj.jfield o "kind")
                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure args)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 0))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                      let b ← Clj.asBool c
                                                      if b then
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
                                                          let a6 ← (pure args)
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
                                                    let a5 ← (pure args)
                                                    let a6 ← (pure tailPosition)
                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                  else
                    do
                      let c ← ((do
                        let x ← ((do
                        let x ← (do
                        let a0 ← (pure (Value.bool false))
                        let b ← Clj.asBool a0
                        pure (Value.bool b))
                        let p ← Clj.asBool x
                        if p then
                          (do
                            let y ← (do
                        let x ← (pure fexpr)
                        let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                        pure (Value.bool b))
                            let q ← Clj.asBool y
                            pure (Value.bool q))
                        else pure (Value.bool false)))
                        let p ← Clj.asBool x
                        if p then
                          (do
                            let y ← (do
                        let a0 ← (pure context)
                        let a1 ← (pure (Value.kw "EVAL"))
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let q ← Clj.asBool y
                            pure (Value.bool q))
                        else pure (Value.bool false)))
                      let b ← Clj.asBool c
                      if b then
                        do
                          let v ← (do
                            let o ← (pure fexpr)
                            Clj.jfield o "var")
                          do
                            let c ← ((do
                              let x ← (do
                              let x ← (do
                                let r ← (pure v)
                                call r "isDynamic" [])
                              let b ← Clj.asBool x
                              pure (Value.bool (!b)))
                              let p ← Clj.asBool x
                              if p then
                                (do
                                  let y ← (do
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
                                  let q ← Clj.asBool y
                                  pure (Value.bool q))
                              else pure (Value.bool false)))
                            let b ← Clj.asBool c
                            if b then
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
                                              let x ← (do
                                              let a0 ← (pure formtag)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let p ← Clj.asBool x
                                              if p then
                                                pure formtag
                                              else
                                                (do
                                                  let x ← (do
                                                  let a0 ← (pure sigtag)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    pure sigtag
                                                  else
                                                    pure vtag)))
                                            let a3 ← (pure tailPosition)
                                            Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                          do
                                            let c ← (do
                                              let a0 ← (pure ret)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let b ← Clj.asBool c
                                            if b then
                                              pure ret
                                            else
                                              do
                                                let c ← ((do
                                                  let x ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                  pure (Value.bool b))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    (do
                                                      let y ← (do
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure (Value.kw "EVAL"))
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let q ← Clj.asBool y
                                                      pure (Value.bool q))
                                                  else pure (Value.bool false)))
                                                let b ← Clj.asBool c
                                                if b then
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
                                                          let mut s_2 := (← (do
                                                            let a0 ← (pure arglists)
                                                            Clj.seqV a0))
                                                          do
                                                            let mut done2 := false
                                                            while !done2 do
                                                              do
                                                                let c ← (do
                                                                  let a0 ← (pure s_2)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    let mut args_3 := (← (do
                                                                      let r ← (pure s_2)
                                                                      Clj.firstV r))
                                                                    do
                                                                      let c ← (do
                                                                        let a0 ← (do
                                                                          let r ← (pure args_3)
                                                                          Clj.javaCountV r)
                                                                        let a1 ← (pure arity)
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          let primc ← (do
                                                                            let a0 ← (pure args_3)
                                                                            Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                          do
                                                                            let c ← (do
                                                                              let a0 ← (pure primc)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              do
                                                                                let meta_ ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure Value.nil)
                                                                                    let a1 ← (pure Value.nil)
                                                                                    Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                  let a1 ← (pure Value.nil)
                                                                                  Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                do
                                                                                  let _ ← (Clj.externalV "Java return inside loop")
                                                                            else
                                                                              do
                                                                                let _ ← (Clj.externalV "Java break")
                                                                      else
                                                                        do
                                                                          s_2 := (← (do
                                                                            let r ← (pure s_2)
                                                                            Clj.nextV r))
                                                                          pure ()
                                                                else
                                                                  done2 := true
                                                          do
                                                            let c ← ((do
                                                              let x ← ((do
                                                              let x ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                              pure (Value.bool b))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                (do
                                                                  let y ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure form)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 2))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let q ← Clj.asBool y
                                                                  pure (Value.bool q))
                                                              else pure (Value.bool false)))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                (do
                                                                  let y ← (pure (Value.bool false))
                                                                  let q ← Clj.asBool y
                                                                  pure (Value.bool q))
                                                              else pure (Value.bool false)))
                                                            let b ← Clj.asBool c
                                                            if b then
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
                                                                let mut args := (← (pure (Value.vec [])))
                                                                do
                                                                  let mut s := (← (do
                                                                    let a0 ← (do
                                                                      let r ← (pure form)
                                                                      Clj.nextV r)
                                                                    Clj.seqV a0))
                                                                  do
                                                                    let mut done1 := false
                                                                    while !done1 do
                                                                      do
                                                                        let c ← (do
                                                                          let a0 ← (pure s)
                                                                          let a1 ← (pure Value.nil)
                                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                        let b ← Clj.asBool c
                                                                        if b then
                                                                          do
                                                                            args := (← (do
                                                                              let r ← (pure args)
                                                                              let a0 ← (do
                                                                                let a0 ← (pure context)
                                                                                let a1 ← (do
                                                                                  let r ← (pure s)
                                                                                  Clj.firstV r)
                                                                                Compiler_analyze_2 call [a0, a1])
                                                                              Clj.conjV r a0))
                                                                            do
                                                                              s := (← (do
                                                                                let r ← (pure s)
                                                                                Clj.nextV r))
                                                                              pure ()
                                                                        else
                                                                          done1 := true
                                                                  do
                                                                    let c ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                      pure (Value.bool b))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      do
                                                                        let c ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let b ← Clj.asBool c
                                                                        if b then
                                                                          pure fexpr
                                                                        else
                                                                          Clj.externalV "Java throw at line None"
                                                                    else
                                                                      do
                                                                        let c ← (do
                                                                          let x ← (pure fexpr)
                                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                          pure (Value.bool b))
                                                                        let b ← Clj.asBool c
                                                                        if b then
                                                                          do
                                                                            let qmexpr ← (pure fexpr)
                                                                            do
                                                                              let c ← ((do
                                                                                let x ← (do
                                                                                let a0 ← (do
                                                                                  let o ← (pure qmexpr)
                                                                                  Clj.jfield o "kind")
                                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let p ← Clj.asBool x
                                                                                if p then
                                                                                  (do
                                                                                    let y ← (do
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure args)
                                                                                  Clj.javaCountV a0)
                                                                                let a1 ← (pure (Value.long 0))
                                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let q ← Clj.asBool y
                                                                                    pure (Value.bool q))
                                                                                else pure (Value.bool false)))
                                                                              let b ← Clj.asBool c
                                                                              if b then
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
                                                                                  let a6 ← (pure args)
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
                                                                            let a5 ← (pure args)
                                                                            let a6 ← (pure tailPosition)
                                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                else
                                                  do
                                                    let c ← ((do
                                                      let x ← ((do
                                                      let x ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                      pure (Value.bool b))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        (do
                                                          let y ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure form)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 2))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let q ← Clj.asBool y
                                                          pure (Value.bool q))
                                                      else pure (Value.bool false)))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        (do
                                                          let y ← (pure (Value.bool false))
                                                          let q ← Clj.asBool y
                                                          pure (Value.bool q))
                                                      else pure (Value.bool false)))
                                                    let b ← Clj.asBool c
                                                    if b then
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
                                                        let mut args := (← (pure (Value.vec [])))
                                                        do
                                                          let mut s := (← (do
                                                            let a0 ← (do
                                                              let r ← (pure form)
                                                              Clj.nextV r)
                                                            Clj.seqV a0))
                                                          do
                                                            let mut done1 := false
                                                            while !done1 do
                                                              do
                                                                let c ← (do
                                                                  let a0 ← (pure s)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    args := (← (do
                                                                      let r ← (pure args)
                                                                      let a0 ← (do
                                                                        let a0 ← (pure context)
                                                                        let a1 ← (do
                                                                          let r ← (pure s)
                                                                          Clj.firstV r)
                                                                        Compiler_analyze_2 call [a0, a1])
                                                                      Clj.conjV r a0))
                                                                    do
                                                                      s := (← (do
                                                                        let r ← (pure s)
                                                                        Clj.nextV r))
                                                                      pure ()
                                                                else
                                                                  done1 := true
                                                          do
                                                            let c ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                              pure (Value.bool b))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let c ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  pure fexpr
                                                                else
                                                                  Clj.externalV "Java throw at line None"
                                                            else
                                                              do
                                                                let c ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                  pure (Value.bool b))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    let qmexpr ← (pure fexpr)
                                                                    do
                                                                      let c ← ((do
                                                                        let x ← (do
                                                                        let a0 ← (do
                                                                          let o ← (pure qmexpr)
                                                                          Clj.jfield o "kind")
                                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let p ← Clj.asBool x
                                                                        if p then
                                                                          (do
                                                                            let y ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure args)
                                                                          Clj.javaCountV a0)
                                                                        let a1 ← (pure (Value.long 0))
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let q ← Clj.asBool y
                                                                            pure (Value.bool q))
                                                                        else pure (Value.bool false)))
                                                                      let b ← Clj.asBool c
                                                                      if b then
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
                                                                          let a6 ← (pure args)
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
                                                                    let a5 ← (pure args)
                                                                    let a6 ← (pure tailPosition)
                                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                            else
                              do
                                let c ← ((do
                                  let x ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                  pure (Value.bool b))
                                  let p ← Clj.asBool x
                                  if p then
                                    (do
                                      let y ← (do
                                  let a0 ← (pure context)
                                  let a1 ← (pure (Value.kw "EVAL"))
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let q ← Clj.asBool y
                                      pure (Value.bool q))
                                  else pure (Value.bool false)))
                                let b ← Clj.asBool c
                                if b then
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
                                          let mut s_2 := (← (do
                                            let a0 ← (pure arglists)
                                            Clj.seqV a0))
                                          do
                                            let mut done2 := false
                                            while !done2 do
                                              do
                                                let c ← (do
                                                  let a0 ← (pure s_2)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let mut args_3 := (← (do
                                                      let r ← (pure s_2)
                                                      Clj.firstV r))
                                                    do
                                                      let c ← (do
                                                        let a0 ← (do
                                                          let r ← (pure args_3)
                                                          Clj.javaCountV r)
                                                        let a1 ← (pure arity)
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let primc ← (do
                                                            let a0 ← (pure args_3)
                                                            Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                          do
                                                            let c ← (do
                                                              let a0 ← (pure primc)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let meta_ ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure Value.nil)
                                                                    let a1 ← (pure Value.nil)
                                                                    Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                  let a1 ← (pure Value.nil)
                                                                  Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                do
                                                                  let _ ← (Clj.externalV "Java return inside loop")
                                                            else
                                                              do
                                                                let _ ← (Clj.externalV "Java break")
                                                      else
                                                        do
                                                          s_2 := (← (do
                                                            let r ← (pure s_2)
                                                            Clj.nextV r))
                                                          pure ()
                                                else
                                                  done2 := true
                                          do
                                            let c ← ((do
                                              let x ← ((do
                                              let x ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                              pure (Value.bool b))
                                              let p ← Clj.asBool x
                                              if p then
                                                (do
                                                  let y ← (do
                                              let a0 ← (do
                                                let a0 ← (pure form)
                                                Clj.javaCountV a0)
                                              let a1 ← (pure (Value.long 2))
                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let q ← Clj.asBool y
                                                  pure (Value.bool q))
                                              else pure (Value.bool false)))
                                              let p ← Clj.asBool x
                                              if p then
                                                (do
                                                  let y ← (pure (Value.bool false))
                                                  let q ← Clj.asBool y
                                                  pure (Value.bool q))
                                              else pure (Value.bool false)))
                                            let b ← Clj.asBool c
                                            if b then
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
                                                let mut args := (← (pure (Value.vec [])))
                                                do
                                                  let mut s := (← (do
                                                    let a0 ← (do
                                                      let r ← (pure form)
                                                      Clj.nextV r)
                                                    Clj.seqV a0))
                                                  do
                                                    let mut done1 := false
                                                    while !done1 do
                                                      do
                                                        let c ← (do
                                                          let a0 ← (pure s)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            args := (← (do
                                                              let r ← (pure args)
                                                              let a0 ← (do
                                                                let a0 ← (pure context)
                                                                let a1 ← (do
                                                                  let r ← (pure s)
                                                                  Clj.firstV r)
                                                                Compiler_analyze_2 call [a0, a1])
                                                              Clj.conjV r a0))
                                                            do
                                                              s := (← (do
                                                                let r ← (pure s)
                                                                Clj.nextV r))
                                                              pure ()
                                                        else
                                                          done1 := true
                                                  do
                                                    let c ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                      pure (Value.bool b))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let c ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          pure fexpr
                                                        else
                                                          Clj.externalV "Java throw at line None"
                                                    else
                                                      do
                                                        let c ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                          pure (Value.bool b))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            let qmexpr ← (pure fexpr)
                                                            do
                                                              let c ← ((do
                                                                let x ← (do
                                                                let a0 ← (do
                                                                  let o ← (pure qmexpr)
                                                                  Clj.jfield o "kind")
                                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let p ← Clj.asBool x
                                                                if p then
                                                                  (do
                                                                    let y ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let q ← Clj.asBool y
                                                                    pure (Value.bool q))
                                                                else pure (Value.bool false)))
                                                              let b ← Clj.asBool c
                                                              if b then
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
                                                                  let a6 ← (pure args)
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
                                                            let a5 ← (pure args)
                                                            let a6 ← (pure tailPosition)
                                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                else
                                  do
                                    let c ← ((do
                                      let x ← ((do
                                      let x ← (do
                                      let x ← (pure fexpr)
                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                      pure (Value.bool b))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (do
                                      let a0 ← (do
                                        let a0 ← (pure form)
                                        Clj.javaCountV a0)
                                      let a1 ← (pure (Value.long 2))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (pure (Value.bool false))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                    let b ← Clj.asBool c
                                    if b then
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
                                        let mut args := (← (pure (Value.vec [])))
                                        do
                                          let mut s := (← (do
                                            let a0 ← (do
                                              let r ← (pure form)
                                              Clj.nextV r)
                                            Clj.seqV a0))
                                          do
                                            let mut done1 := false
                                            while !done1 do
                                              do
                                                let c ← (do
                                                  let a0 ← (pure s)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    args := (← (do
                                                      let r ← (pure args)
                                                      let a0 ← (do
                                                        let a0 ← (pure context)
                                                        let a1 ← (do
                                                          let r ← (pure s)
                                                          Clj.firstV r)
                                                        Compiler_analyze_2 call [a0, a1])
                                                      Clj.conjV r a0))
                                                    do
                                                      s := (← (do
                                                        let r ← (pure s)
                                                        Clj.nextV r))
                                                      pure ()
                                                else
                                                  done1 := true
                                          do
                                            let c ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                              pure (Value.bool b))
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                let c ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure args)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 0))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                let b ← Clj.asBool c
                                                if b then
                                                  pure fexpr
                                                else
                                                  Clj.externalV "Java throw at line None"
                                            else
                                              do
                                                let c ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                  pure (Value.bool b))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let qmexpr ← (pure fexpr)
                                                    do
                                                      let c ← ((do
                                                        let x ← (do
                                                        let a0 ← (do
                                                          let o ← (pure qmexpr)
                                                          Clj.jfield o "kind")
                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure args)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 0))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                      let b ← Clj.asBool c
                                                      if b then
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
                                                          let a6 ← (pure args)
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
                                                    let a5 ← (pure args)
                                                    let a6 ← (pure tailPosition)
                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                      else
                        do
                          let c ← ((do
                            let x ← (do
                            let x ← (pure fexpr)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                            pure (Value.bool b))
                            let p ← Clj.asBool x
                            if p then
                              (do
                                let y ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "EVAL"))
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let q ← Clj.asBool y
                                pure (Value.bool q))
                            else pure (Value.bool false)))
                          let b ← Clj.asBool c
                          if b then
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
                                    let mut s_2 := (← (do
                                      let a0 ← (pure arglists)
                                      Clj.seqV a0))
                                    do
                                      let mut done2 := false
                                      while !done2 do
                                        do
                                          let c ← (do
                                            let a0 ← (pure s_2)
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let b ← Clj.asBool c
                                          if b then
                                            do
                                              let mut args_3 := (← (do
                                                let r ← (pure s_2)
                                                Clj.firstV r))
                                              do
                                                let c ← (do
                                                  let a0 ← (do
                                                    let r ← (pure args_3)
                                                    Clj.javaCountV r)
                                                  let a1 ← (pure arity)
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let primc ← (do
                                                      let a0 ← (pure args_3)
                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                    do
                                                      let c ← (do
                                                        let a0 ← (pure primc)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let meta_ ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure Value.nil)
                                                              let a1 ← (pure Value.nil)
                                                              Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                            let a1 ← (pure Value.nil)
                                                            Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                          do
                                                            let _ ← (Clj.externalV "Java return inside loop")
                                                      else
                                                        do
                                                          let _ ← (Clj.externalV "Java break")
                                                else
                                                  do
                                                    s_2 := (← (do
                                                      let r ← (pure s_2)
                                                      Clj.nextV r))
                                                    pure ()
                                          else
                                            done2 := true
                                    do
                                      let c ← ((do
                                        let x ← ((do
                                        let x ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                        pure (Value.bool b))
                                        let p ← Clj.asBool x
                                        if p then
                                          (do
                                            let y ← (do
                                        let a0 ← (do
                                          let a0 ← (pure form)
                                          Clj.javaCountV a0)
                                        let a1 ← (pure (Value.long 2))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                            let q ← Clj.asBool y
                                            pure (Value.bool q))
                                        else pure (Value.bool false)))
                                        let p ← Clj.asBool x
                                        if p then
                                          (do
                                            let y ← (pure (Value.bool false))
                                            let q ← Clj.asBool y
                                            pure (Value.bool q))
                                        else pure (Value.bool false)))
                                      let b ← Clj.asBool c
                                      if b then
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
                                          let mut args := (← (pure (Value.vec [])))
                                          do
                                            let mut s := (← (do
                                              let a0 ← (do
                                                let r ← (pure form)
                                                Clj.nextV r)
                                              Clj.seqV a0))
                                            do
                                              let mut done1 := false
                                              while !done1 do
                                                do
                                                  let c ← (do
                                                    let a0 ← (pure s)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      args := (← (do
                                                        let r ← (pure args)
                                                        let a0 ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (do
                                                            let r ← (pure s)
                                                            Clj.firstV r)
                                                          Compiler_analyze_2 call [a0, a1])
                                                        Clj.conjV r a0))
                                                      do
                                                        s := (← (do
                                                          let r ← (pure s)
                                                          Clj.nextV r))
                                                        pure ()
                                                  else
                                                    done1 := true
                                            do
                                              let c ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                pure (Value.bool b))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let c ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure args)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 0))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    pure fexpr
                                                  else
                                                    Clj.externalV "Java throw at line None"
                                              else
                                                do
                                                  let c ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                    pure (Value.bool b))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let qmexpr ← (pure fexpr)
                                                      do
                                                        let c ← ((do
                                                          let x ← (do
                                                          let a0 ← (do
                                                            let o ← (pure qmexpr)
                                                            Clj.jfield o "kind")
                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let p ← Clj.asBool x
                                                          if p then
                                                            (do
                                                              let y ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure args)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 0))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let q ← Clj.asBool y
                                                              pure (Value.bool q))
                                                          else pure (Value.bool false)))
                                                        let b ← Clj.asBool c
                                                        if b then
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
                                                            let a6 ← (pure args)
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
                                                      let a5 ← (pure args)
                                                      let a6 ← (pure tailPosition)
                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                          else
                            do
                              let c ← ((do
                                let x ← ((do
                                let x ← (do
                                let x ← (pure fexpr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                pure (Value.bool b))
                                let p ← Clj.asBool x
                                if p then
                                  (do
                                    let y ← (do
                                let a0 ← (do
                                  let a0 ← (pure form)
                                  Clj.javaCountV a0)
                                let a1 ← (pure (Value.long 2))
                                pure (Value.bool (Clj.identicalV a0 a1)))
                                    let q ← Clj.asBool y
                                    pure (Value.bool q))
                                else pure (Value.bool false)))
                                let p ← Clj.asBool x
                                if p then
                                  (do
                                    let y ← (pure (Value.bool false))
                                    let q ← Clj.asBool y
                                    pure (Value.bool q))
                                else pure (Value.bool false)))
                              let b ← Clj.asBool c
                              if b then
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
                                  let mut args := (← (pure (Value.vec [])))
                                  do
                                    let mut s := (← (do
                                      let a0 ← (do
                                        let r ← (pure form)
                                        Clj.nextV r)
                                      Clj.seqV a0))
                                    do
                                      let mut done1 := false
                                      while !done1 do
                                        do
                                          let c ← (do
                                            let a0 ← (pure s)
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let b ← Clj.asBool c
                                          if b then
                                            do
                                              args := (← (do
                                                let r ← (pure args)
                                                let a0 ← (do
                                                  let a0 ← (pure context)
                                                  let a1 ← (do
                                                    let r ← (pure s)
                                                    Clj.firstV r)
                                                  Compiler_analyze_2 call [a0, a1])
                                                Clj.conjV r a0))
                                              do
                                                s := (← (do
                                                  let r ← (pure s)
                                                  Clj.nextV r))
                                                pure ()
                                          else
                                            done1 := true
                                    do
                                      let c ← (do
                                        let x ← (pure fexpr)
                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                        pure (Value.bool b))
                                      let b ← Clj.asBool c
                                      if b then
                                        do
                                          let c ← (do
                                            let a0 ← (do
                                              let a0 ← (pure args)
                                              Clj.javaCountV a0)
                                            let a1 ← (pure (Value.long 0))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                          let b ← Clj.asBool c
                                          if b then
                                            pure fexpr
                                          else
                                            Clj.externalV "Java throw at line None"
                                      else
                                        do
                                          let c ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool c
                                          if b then
                                            do
                                              let qmexpr ← (pure fexpr)
                                              do
                                                let c ← ((do
                                                  let x ← (do
                                                  let a0 ← (do
                                                    let o ← (pure qmexpr)
                                                    Clj.jfield o "kind")
                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    (do
                                                      let y ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure args)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 0))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let q ← Clj.asBool y
                                                      pure (Value.bool q))
                                                  else pure (Value.bool false)))
                                                let b ← Clj.asBool c
                                                if b then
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
                                                    let a6 ← (pure args)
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
                                              let a5 ← (pure args)
                                              let a6 ← (pure tailPosition)
                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
          else
            do
              let fexpr ← (do
                let a0 ← (pure context)
                let a1 ← (do
                  let r ← (pure form)
                  Clj.firstV r)
                Compiler_analyze_2 call [a0, a1])
              do
                let c ← ((do
                  let x ← ((do
                  let x ← (do
                  let x ← (pure fexpr)
                  let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                  pure (Value.bool b))
                  let p ← Clj.asBool x
                  if p then
                    (do
                      let y ← (do
                  let r ← (do
                    let o ← (pure fexpr)
                    Clj.jfield o "var")
                  let a0 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler/INSTANCE")
                  Clj.equivV r a0)
                      let q ← Clj.asBool y
                      pure (Value.bool q))
                  else pure (Value.bool false)))
                  let p ← Clj.asBool x
                  if p then
                    (do
                      let y ← (do
                  let a0 ← (do
                    let a0 ← (pure form)
                    Clj.javaCountV a0)
                  let a1 ← (pure (Value.long 3))
                  pure (Value.bool (Clj.identicalV a0 a1)))
                      let q ← Clj.asBool y
                      pure (Value.bool q))
                  else pure (Value.bool false)))
                let b ← Clj.asBool c
                if b then
                  do
                    let sexpr ← (do
                      let a0 ← (pure (Value.kw "EXPRESSION"))
                      let a1 ← (do
                        let a0 ← (pure form)
                        Clj.secondV a0)
                      Compiler_analyze_2 call [a0, a1])
                    do
                      let c ← (do
                        let x ← (pure sexpr)
                        let b ← Clj.isInstance x "clojure.lang.Compiler.ConstantExpr"
                        pure (Value.bool b))
                      let b ← Clj.asBool c
                      if b then
                        do
                          let val ← (do
                            let r ← (pure sexpr)
                            call r "val" [])
                          do
                            let c ← (do
                              let x ← (pure val)
                              let b ← Clj.isInstance x "java.lang.Class"
                              pure (Value.bool b))
                            let b ← Clj.asBool c
                            if b then
                              Clj.externalV "unmodeled new: clojure.lang.Compiler.InstanceOfExpr"
                            else
                              do
                                let c ← ((do
                                  let x ← ((do
                                  let x ← (do
                                  let a0 ← (pure (Value.bool false))
                                  let b ← Clj.asBool a0
                                  pure (Value.bool b))
                                  let p ← Clj.asBool x
                                  if p then
                                    (do
                                      let y ← (do
                                  let x ← (pure fexpr)
                                  let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                  pure (Value.bool b))
                                      let q ← Clj.asBool y
                                      pure (Value.bool q))
                                  else pure (Value.bool false)))
                                  let p ← Clj.asBool x
                                  if p then
                                    (do
                                      let y ← (do
                                  let a0 ← (pure context)
                                  let a1 ← (pure (Value.kw "EVAL"))
                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let q ← Clj.asBool y
                                      pure (Value.bool q))
                                  else pure (Value.bool false)))
                                let b ← Clj.asBool c
                                if b then
                                  do
                                    let v ← (do
                                      let o ← (pure fexpr)
                                      Clj.jfield o "var")
                                    do
                                      let c ← ((do
                                        let x ← (do
                                        let x ← (do
                                          let r ← (pure v)
                                          call r "isDynamic" [])
                                        let b ← Clj.asBool x
                                        pure (Value.bool (!b)))
                                        let p ← Clj.asBool x
                                        if p then
                                          (do
                                            let y ← (do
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
                                            let q ← Clj.asBool y
                                            pure (Value.bool q))
                                        else pure (Value.bool false)))
                                      let b ← Clj.asBool c
                                      if b then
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
                                                        let x ← (do
                                                        let a0 ← (pure formtag)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          pure formtag
                                                        else
                                                          (do
                                                            let x ← (do
                                                            let a0 ← (pure sigtag)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let p ← Clj.asBool x
                                                            if p then
                                                              pure sigtag
                                                            else
                                                              pure vtag)))
                                                      let a3 ← (pure tailPosition)
                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                                    do
                                                      let c ← (do
                                                        let a0 ← (pure ret)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        pure ret
                                                      else
                                                        do
                                                          let c ← ((do
                                                            let x ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                            pure (Value.bool b))
                                                            let p ← Clj.asBool x
                                                            if p then
                                                              (do
                                                                let y ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (pure (Value.kw "EVAL"))
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let q ← Clj.asBool y
                                                                pure (Value.bool q))
                                                            else pure (Value.bool false)))
                                                          let b ← Clj.asBool c
                                                          if b then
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
                                                                    let mut s_2 := (← (do
                                                                      let a0 ← (pure arglists)
                                                                      Clj.seqV a0))
                                                                    do
                                                                      let mut done2 := false
                                                                      while !done2 do
                                                                        do
                                                                          let c ← (do
                                                                            let a0 ← (pure s_2)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let b ← Clj.asBool c
                                                                          if b then
                                                                            do
                                                                              let mut args_3 := (← (do
                                                                                let r ← (pure s_2)
                                                                                Clj.firstV r))
                                                                              do
                                                                                let c ← (do
                                                                                  let a0 ← (do
                                                                                    let r ← (pure args_3)
                                                                                    Clj.javaCountV r)
                                                                                  let a1 ← (pure arity)
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let b ← Clj.asBool c
                                                                                if b then
                                                                                  do
                                                                                    let primc ← (do
                                                                                      let a0 ← (pure args_3)
                                                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                                    do
                                                                                      let c ← (do
                                                                                        let a0 ← (pure primc)
                                                                                        let a1 ← (pure Value.nil)
                                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                      let b ← Clj.asBool c
                                                                                      if b then
                                                                                        do
                                                                                          let meta_ ← (do
                                                                                            let a0 ← (do
                                                                                              let a0 ← (pure Value.nil)
                                                                                              let a1 ← (pure Value.nil)
                                                                                              Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                            let a1 ← (pure Value.nil)
                                                                                            Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                          do
                                                                                            let _ ← (Clj.externalV "Java return inside loop")
                                                                                      else
                                                                                        do
                                                                                          let _ ← (Clj.externalV "Java break")
                                                                                else
                                                                                  do
                                                                                    s_2 := (← (do
                                                                                      let r ← (pure s_2)
                                                                                      Clj.nextV r))
                                                                                    pure ()
                                                                          else
                                                                            done2 := true
                                                                    do
                                                                      let c ← ((do
                                                                        let x ← ((do
                                                                        let x ← (do
                                                                        let x ← (pure fexpr)
                                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                        pure (Value.bool b))
                                                                        let p ← Clj.asBool x
                                                                        if p then
                                                                          (do
                                                                            let y ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure form)
                                                                          Clj.javaCountV a0)
                                                                        let a1 ← (pure (Value.long 2))
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let q ← Clj.asBool y
                                                                            pure (Value.bool q))
                                                                        else pure (Value.bool false)))
                                                                        let p ← Clj.asBool x
                                                                        if p then
                                                                          (do
                                                                            let y ← (pure (Value.bool false))
                                                                            let q ← Clj.asBool y
                                                                            pure (Value.bool q))
                                                                        else pure (Value.bool false)))
                                                                      let b ← Clj.asBool c
                                                                      if b then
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
                                                                          let mut args := (← (pure (Value.vec [])))
                                                                          do
                                                                            let mut s := (← (do
                                                                              let a0 ← (do
                                                                                let r ← (pure form)
                                                                                Clj.nextV r)
                                                                              Clj.seqV a0))
                                                                            do
                                                                              let mut done1 := false
                                                                              while !done1 do
                                                                                do
                                                                                  let c ← (do
                                                                                    let a0 ← (pure s)
                                                                                    let a1 ← (pure Value.nil)
                                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                  let b ← Clj.asBool c
                                                                                  if b then
                                                                                    do
                                                                                      args := (← (do
                                                                                        let r ← (pure args)
                                                                                        let a0 ← (do
                                                                                          let a0 ← (pure context)
                                                                                          let a1 ← (do
                                                                                            let r ← (pure s)
                                                                                            Clj.firstV r)
                                                                                          Compiler_analyze_2 call [a0, a1])
                                                                                        Clj.conjV r a0))
                                                                                      do
                                                                                        s := (← (do
                                                                                          let r ← (pure s)
                                                                                          Clj.nextV r))
                                                                                        pure ()
                                                                                  else
                                                                                    done1 := true
                                                                            do
                                                                              let c ← (do
                                                                                let x ← (pure fexpr)
                                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                                pure (Value.bool b))
                                                                              let b ← Clj.asBool c
                                                                              if b then
                                                                                do
                                                                                  let c ← (do
                                                                                    let a0 ← (do
                                                                                      let a0 ← (pure args)
                                                                                      Clj.javaCountV a0)
                                                                                    let a1 ← (pure (Value.long 0))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let b ← Clj.asBool c
                                                                                  if b then
                                                                                    pure fexpr
                                                                                  else
                                                                                    Clj.externalV "Java throw at line None"
                                                                              else
                                                                                do
                                                                                  let c ← (do
                                                                                    let x ← (pure fexpr)
                                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                                    pure (Value.bool b))
                                                                                  let b ← Clj.asBool c
                                                                                  if b then
                                                                                    do
                                                                                      let qmexpr ← (pure fexpr)
                                                                                      do
                                                                                        let c ← ((do
                                                                                          let x ← (do
                                                                                          let a0 ← (do
                                                                                            let o ← (pure qmexpr)
                                                                                            Clj.jfield o "kind")
                                                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                          let p ← Clj.asBool x
                                                                                          if p then
                                                                                            (do
                                                                                              let y ← (do
                                                                                          let a0 ← (do
                                                                                            let a0 ← (pure args)
                                                                                            Clj.javaCountV a0)
                                                                                          let a1 ← (pure (Value.long 0))
                                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                              let q ← Clj.asBool y
                                                                                              pure (Value.bool q))
                                                                                          else pure (Value.bool false)))
                                                                                        let b ← Clj.asBool c
                                                                                        if b then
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
                                                                                            let a6 ← (pure args)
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
                                                                                      let a5 ← (pure args)
                                                                                      let a6 ← (pure tailPosition)
                                                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                          else
                                                            do
                                                              let c ← ((do
                                                                let x ← ((do
                                                                let x ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                pure (Value.bool b))
                                                                let p ← Clj.asBool x
                                                                if p then
                                                                  (do
                                                                    let y ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure form)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 2))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let q ← Clj.asBool y
                                                                    pure (Value.bool q))
                                                                else pure (Value.bool false)))
                                                                let p ← Clj.asBool x
                                                                if p then
                                                                  (do
                                                                    let y ← (pure (Value.bool false))
                                                                    let q ← Clj.asBool y
                                                                    pure (Value.bool q))
                                                                else pure (Value.bool false)))
                                                              let b ← Clj.asBool c
                                                              if b then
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
                                                                  let mut args := (← (pure (Value.vec [])))
                                                                  do
                                                                    let mut s := (← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure form)
                                                                        Clj.nextV r)
                                                                      Clj.seqV a0))
                                                                    do
                                                                      let mut done1 := false
                                                                      while !done1 do
                                                                        do
                                                                          let c ← (do
                                                                            let a0 ← (pure s)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let b ← Clj.asBool c
                                                                          if b then
                                                                            do
                                                                              args := (← (do
                                                                                let r ← (pure args)
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (do
                                                                                    let r ← (pure s)
                                                                                    Clj.firstV r)
                                                                                  Compiler_analyze_2 call [a0, a1])
                                                                                Clj.conjV r a0))
                                                                              do
                                                                                s := (← (do
                                                                                  let r ← (pure s)
                                                                                  Clj.nextV r))
                                                                                pure ()
                                                                          else
                                                                            done1 := true
                                                                    do
                                                                      let c ← (do
                                                                        let x ← (pure fexpr)
                                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                        pure (Value.bool b))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          let c ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let b ← Clj.asBool c
                                                                          if b then
                                                                            pure fexpr
                                                                          else
                                                                            Clj.externalV "Java throw at line None"
                                                                      else
                                                                        do
                                                                          let c ← (do
                                                                            let x ← (pure fexpr)
                                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                            pure (Value.bool b))
                                                                          let b ← Clj.asBool c
                                                                          if b then
                                                                            do
                                                                              let qmexpr ← (pure fexpr)
                                                                              do
                                                                                let c ← ((do
                                                                                  let x ← (do
                                                                                  let a0 ← (do
                                                                                    let o ← (pure qmexpr)
                                                                                    Clj.jfield o "kind")
                                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let p ← Clj.asBool x
                                                                                  if p then
                                                                                    (do
                                                                                      let y ← (do
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure args)
                                                                                    Clj.javaCountV a0)
                                                                                  let a1 ← (pure (Value.long 0))
                                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                      let q ← Clj.asBool y
                                                                                      pure (Value.bool q))
                                                                                  else pure (Value.bool false)))
                                                                                let b ← Clj.asBool c
                                                                                if b then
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
                                                                                    let a6 ← (pure args)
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
                                                                              let a5 ← (pure args)
                                                                              let a6 ← (pure tailPosition)
                                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                      else
                                        do
                                          let c ← ((do
                                            let x ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                            pure (Value.bool b))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (do
                                            let a0 ← (pure context)
                                            let a1 ← (pure (Value.kw "EVAL"))
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                          let b ← Clj.asBool c
                                          if b then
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
                                                    let mut s_2 := (← (do
                                                      let a0 ← (pure arglists)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done2 := false
                                                      while !done2 do
                                                        do
                                                          let c ← (do
                                                            let a0 ← (pure s_2)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let mut args_3 := (← (do
                                                                let r ← (pure s_2)
                                                                Clj.firstV r))
                                                              do
                                                                let c ← (do
                                                                  let a0 ← (do
                                                                    let r ← (pure args_3)
                                                                    Clj.javaCountV r)
                                                                  let a1 ← (pure arity)
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    let primc ← (do
                                                                      let a0 ← (pure args_3)
                                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                    do
                                                                      let c ← (do
                                                                        let a0 ← (pure primc)
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          let meta_ ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure Value.nil)
                                                                              let a1 ← (pure Value.nil)
                                                                              Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                            let a1 ← (pure Value.nil)
                                                                            Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                          do
                                                                            let _ ← (Clj.externalV "Java return inside loop")
                                                                      else
                                                                        do
                                                                          let _ ← (Clj.externalV "Java break")
                                                                else
                                                                  do
                                                                    s_2 := (← (do
                                                                      let r ← (pure s_2)
                                                                      Clj.nextV r))
                                                                    pure ()
                                                          else
                                                            done2 := true
                                                    do
                                                      let c ← ((do
                                                        let x ← ((do
                                                        let x ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                        pure (Value.bool b))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure form)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 2))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (pure (Value.bool false))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                      let b ← Clj.asBool c
                                                      if b then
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
                                                          let mut args := (← (pure (Value.vec [])))
                                                          do
                                                            let mut s := (← (do
                                                              let a0 ← (do
                                                                let r ← (pure form)
                                                                Clj.nextV r)
                                                              Clj.seqV a0))
                                                            do
                                                              let mut done1 := false
                                                              while !done1 do
                                                                do
                                                                  let c ← (do
                                                                    let a0 ← (pure s)
                                                                    let a1 ← (pure Value.nil)
                                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      args := (← (do
                                                                        let r ← (pure args)
                                                                        let a0 ← (do
                                                                          let a0 ← (pure context)
                                                                          let a1 ← (do
                                                                            let r ← (pure s)
                                                                            Clj.firstV r)
                                                                          Compiler_analyze_2 call [a0, a1])
                                                                        Clj.conjV r a0))
                                                                      do
                                                                        s := (← (do
                                                                          let r ← (pure s)
                                                                          Clj.nextV r))
                                                                        pure ()
                                                                  else
                                                                    done1 := true
                                                            do
                                                              let c ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                pure (Value.bool b))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  let c ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    pure fexpr
                                                                  else
                                                                    Clj.externalV "Java throw at line None"
                                                              else
                                                                do
                                                                  let c ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      let qmexpr ← (pure fexpr)
                                                                      do
                                                                        let c ← ((do
                                                                          let x ← (do
                                                                          let a0 ← (do
                                                                            let o ← (pure qmexpr)
                                                                            Clj.jfield o "kind")
                                                                          let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let p ← Clj.asBool x
                                                                          if p then
                                                                            (do
                                                                              let y ← (do
                                                                          let a0 ← (do
                                                                            let a0 ← (pure args)
                                                                            Clj.javaCountV a0)
                                                                          let a1 ← (pure (Value.long 0))
                                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let q ← Clj.asBool y
                                                                              pure (Value.bool q))
                                                                          else pure (Value.bool false)))
                                                                        let b ← Clj.asBool c
                                                                        if b then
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
                                                                            let a6 ← (pure args)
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
                                                                      let a5 ← (pure args)
                                                                      let a6 ← (pure tailPosition)
                                                                      InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                          else
                                            do
                                              let c ← ((do
                                                let x ← ((do
                                                let x ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                pure (Value.bool b))
                                                let p ← Clj.asBool x
                                                if p then
                                                  (do
                                                    let y ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 2))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let q ← Clj.asBool y
                                                    pure (Value.bool q))
                                                else pure (Value.bool false)))
                                                let p ← Clj.asBool x
                                                if p then
                                                  (do
                                                    let y ← (pure (Value.bool false))
                                                    let q ← Clj.asBool y
                                                    pure (Value.bool q))
                                                else pure (Value.bool false)))
                                              let b ← Clj.asBool c
                                              if b then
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
                                                  let mut args := (← (pure (Value.vec [])))
                                                  do
                                                    let mut s := (← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.nextV r)
                                                      Clj.seqV a0))
                                                    do
                                                      let mut done1 := false
                                                      while !done1 do
                                                        do
                                                          let c ← (do
                                                            let a0 ← (pure s)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              args := (← (do
                                                                let r ← (pure args)
                                                                let a0 ← (do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (do
                                                                    let r ← (pure s)
                                                                    Clj.firstV r)
                                                                  Compiler_analyze_2 call [a0, a1])
                                                                Clj.conjV r a0))
                                                              do
                                                                s := (← (do
                                                                  let r ← (pure s)
                                                                  Clj.nextV r))
                                                                pure ()
                                                          else
                                                            done1 := true
                                                    do
                                                      let c ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                        pure (Value.bool b))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let c ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            pure fexpr
                                                          else
                                                            Clj.externalV "Java throw at line None"
                                                      else
                                                        do
                                                          let c ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                            pure (Value.bool b))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let qmexpr ← (pure fexpr)
                                                              do
                                                                let c ← ((do
                                                                  let x ← (do
                                                                  let a0 ← (do
                                                                    let o ← (pure qmexpr)
                                                                    Clj.jfield o "kind")
                                                                  let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let p ← Clj.asBool x
                                                                  if p then
                                                                    (do
                                                                      let y ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure args)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 0))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let q ← Clj.asBool y
                                                                      pure (Value.bool q))
                                                                  else pure (Value.bool false)))
                                                                let b ← Clj.asBool c
                                                                if b then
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
                                                                    let a6 ← (pure args)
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
                                                              let a5 ← (pure args)
                                                              let a6 ← (pure tailPosition)
                                                              InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                else
                                  do
                                    let c ← ((do
                                      let x ← (do
                                      let x ← (pure fexpr)
                                      let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                      pure (Value.bool b))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (do
                                      let a0 ← (pure context)
                                      let a1 ← (pure (Value.kw "EVAL"))
                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                    let b ← Clj.asBool c
                                    if b then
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
                                              let mut s_2 := (← (do
                                                let a0 ← (pure arglists)
                                                Clj.seqV a0))
                                              do
                                                let mut done2 := false
                                                while !done2 do
                                                  do
                                                    let c ← (do
                                                      let a0 ← (pure s_2)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let mut args_3 := (← (do
                                                          let r ← (pure s_2)
                                                          Clj.firstV r))
                                                        do
                                                          let c ← (do
                                                            let a0 ← (do
                                                              let r ← (pure args_3)
                                                              Clj.javaCountV r)
                                                            let a1 ← (pure arity)
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let primc ← (do
                                                                let a0 ← (pure args_3)
                                                                Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                              do
                                                                let c ← (do
                                                                  let a0 ← (pure primc)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    let meta_ ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure Value.nil)
                                                                        let a1 ← (pure Value.nil)
                                                                        Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                      let a1 ← (pure Value.nil)
                                                                      Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                    do
                                                                      let _ ← (Clj.externalV "Java return inside loop")
                                                                else
                                                                  do
                                                                    let _ ← (Clj.externalV "Java break")
                                                          else
                                                            do
                                                              s_2 := (← (do
                                                                let r ← (pure s_2)
                                                                Clj.nextV r))
                                                              pure ()
                                                    else
                                                      done2 := true
                                              do
                                                let c ← ((do
                                                  let x ← ((do
                                                  let x ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                  pure (Value.bool b))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    (do
                                                      let y ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure form)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 2))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let q ← Clj.asBool y
                                                      pure (Value.bool q))
                                                  else pure (Value.bool false)))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    (do
                                                      let y ← (pure (Value.bool false))
                                                      let q ← Clj.asBool y
                                                      pure (Value.bool q))
                                                  else pure (Value.bool false)))
                                                let b ← Clj.asBool c
                                                if b then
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
                                                    let mut args := (← (pure (Value.vec [])))
                                                    do
                                                      let mut s := (← (do
                                                        let a0 ← (do
                                                          let r ← (pure form)
                                                          Clj.nextV r)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done1 := false
                                                        while !done1 do
                                                          do
                                                            let c ← (do
                                                              let a0 ← (pure s)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                args := (← (do
                                                                  let r ← (pure args)
                                                                  let a0 ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (do
                                                                      let r ← (pure s)
                                                                      Clj.firstV r)
                                                                    Compiler_analyze_2 call [a0, a1])
                                                                  Clj.conjV r a0))
                                                                do
                                                                  s := (← (do
                                                                    let r ← (pure s)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                            else
                                                              done1 := true
                                                      do
                                                        let c ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                          pure (Value.bool b))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            let c ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              pure fexpr
                                                            else
                                                              Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let c ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                              pure (Value.bool b))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let qmexpr ← (pure fexpr)
                                                                do
                                                                  let c ← ((do
                                                                    let x ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure qmexpr)
                                                                      Clj.jfield o "kind")
                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let p ← Clj.asBool x
                                                                    if p then
                                                                      (do
                                                                        let y ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let q ← Clj.asBool y
                                                                        pure (Value.bool q))
                                                                    else pure (Value.bool false)))
                                                                  let b ← Clj.asBool c
                                                                  if b then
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
                                                                      let a6 ← (pure args)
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
                                                                let a5 ← (pure args)
                                                                let a6 ← (pure tailPosition)
                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                    else
                                      do
                                        let c ← ((do
                                          let x ← ((do
                                          let x ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let p ← Clj.asBool x
                                          if p then
                                            (do
                                              let y ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let q ← Clj.asBool y
                                              pure (Value.bool q))
                                          else pure (Value.bool false)))
                                          let p ← Clj.asBool x
                                          if p then
                                            (do
                                              let y ← (pure (Value.bool false))
                                              let q ← Clj.asBool y
                                              pure (Value.bool q))
                                          else pure (Value.bool false)))
                                        let b ← Clj.asBool c
                                        if b then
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
                                            let mut args := (← (pure (Value.vec [])))
                                            do
                                              let mut s := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done1 := false
                                                while !done1 do
                                                  do
                                                    let c ← (do
                                                      let a0 ← (pure s)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        args := (← (do
                                                          let r ← (pure args)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s := (← (do
                                                            let r ← (pure s)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done1 := true
                                              do
                                                let c ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let c ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let c ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let c ← ((do
                                                            let x ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let p ← Clj.asBool x
                                                            if p then
                                                              (do
                                                                let y ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let q ← Clj.asBool y
                                                                pure (Value.bool q))
                                                            else pure (Value.bool false)))
                                                          let b ← Clj.asBool c
                                                          if b then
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
                                                              let a6 ← (pure args)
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
                                                        let a5 ← (pure args)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                      else
                        do
                          let c ← ((do
                            let x ← ((do
                            let x ← (do
                            let a0 ← (pure (Value.bool false))
                            let b ← Clj.asBool a0
                            pure (Value.bool b))
                            let p ← Clj.asBool x
                            if p then
                              (do
                                let y ← (do
                            let x ← (pure fexpr)
                            let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                            pure (Value.bool b))
                                let q ← Clj.asBool y
                                pure (Value.bool q))
                            else pure (Value.bool false)))
                            let p ← Clj.asBool x
                            if p then
                              (do
                                let y ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "EVAL"))
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let q ← Clj.asBool y
                                pure (Value.bool q))
                            else pure (Value.bool false)))
                          let b ← Clj.asBool c
                          if b then
                            do
                              let v ← (do
                                let o ← (pure fexpr)
                                Clj.jfield o "var")
                              do
                                let c ← ((do
                                  let x ← (do
                                  let x ← (do
                                    let r ← (pure v)
                                    call r "isDynamic" [])
                                  let b ← Clj.asBool x
                                  pure (Value.bool (!b)))
                                  let p ← Clj.asBool x
                                  if p then
                                    (do
                                      let y ← (do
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
                                      let q ← Clj.asBool y
                                      pure (Value.bool q))
                                  else pure (Value.bool false)))
                                let b ← Clj.asBool c
                                if b then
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
                                                  let x ← (do
                                                  let a0 ← (pure formtag)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    pure formtag
                                                  else
                                                    (do
                                                      let x ← (do
                                                      let a0 ← (pure sigtag)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        pure sigtag
                                                      else
                                                        pure vtag)))
                                                let a3 ← (pure tailPosition)
                                                Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                              do
                                                let c ← (do
                                                  let a0 ← (pure ret)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  pure ret
                                                else
                                                  do
                                                    let c ← ((do
                                                      let x ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                      pure (Value.bool b))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        (do
                                                          let y ← (do
                                                      let a0 ← (pure context)
                                                      let a1 ← (pure (Value.kw "EVAL"))
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let q ← Clj.asBool y
                                                          pure (Value.bool q))
                                                      else pure (Value.bool false)))
                                                    let b ← Clj.asBool c
                                                    if b then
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
                                                              let mut s_2 := (← (do
                                                                let a0 ← (pure arglists)
                                                                Clj.seqV a0))
                                                              do
                                                                let mut done2 := false
                                                                while !done2 do
                                                                  do
                                                                    let c ← (do
                                                                      let a0 ← (pure s_2)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      do
                                                                        let mut args_3 := (← (do
                                                                          let r ← (pure s_2)
                                                                          Clj.firstV r))
                                                                        do
                                                                          let c ← (do
                                                                            let a0 ← (do
                                                                              let r ← (pure args_3)
                                                                              Clj.javaCountV r)
                                                                            let a1 ← (pure arity)
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let b ← Clj.asBool c
                                                                          if b then
                                                                            do
                                                                              let primc ← (do
                                                                                let a0 ← (pure args_3)
                                                                                Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                              do
                                                                                let c ← (do
                                                                                  let a0 ← (pure primc)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                                let b ← Clj.asBool c
                                                                                if b then
                                                                                  do
                                                                                    let meta_ ← (do
                                                                                      let a0 ← (do
                                                                                        let a0 ← (pure Value.nil)
                                                                                        let a1 ← (pure Value.nil)
                                                                                        Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                      let a1 ← (pure Value.nil)
                                                                                      Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                    do
                                                                                      let _ ← (Clj.externalV "Java return inside loop")
                                                                                else
                                                                                  do
                                                                                    let _ ← (Clj.externalV "Java break")
                                                                          else
                                                                            do
                                                                              s_2 := (← (do
                                                                                let r ← (pure s_2)
                                                                                Clj.nextV r))
                                                                              pure ()
                                                                    else
                                                                      done2 := true
                                                              do
                                                                let c ← ((do
                                                                  let x ← ((do
                                                                  let x ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                                  pure (Value.bool b))
                                                                  let p ← Clj.asBool x
                                                                  if p then
                                                                    (do
                                                                      let y ← (do
                                                                  let a0 ← (do
                                                                    let a0 ← (pure form)
                                                                    Clj.javaCountV a0)
                                                                  let a1 ← (pure (Value.long 2))
                                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let q ← Clj.asBool y
                                                                      pure (Value.bool q))
                                                                  else pure (Value.bool false)))
                                                                  let p ← Clj.asBool x
                                                                  if p then
                                                                    (do
                                                                      let y ← (pure (Value.bool false))
                                                                      let q ← Clj.asBool y
                                                                      pure (Value.bool q))
                                                                  else pure (Value.bool false)))
                                                                let b ← Clj.asBool c
                                                                if b then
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
                                                                    let mut args := (← (pure (Value.vec [])))
                                                                    do
                                                                      let mut s := (← (do
                                                                        let a0 ← (do
                                                                          let r ← (pure form)
                                                                          Clj.nextV r)
                                                                        Clj.seqV a0))
                                                                      do
                                                                        let mut done1 := false
                                                                        while !done1 do
                                                                          do
                                                                            let c ← (do
                                                                              let a0 ← (pure s)
                                                                              let a1 ← (pure Value.nil)
                                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              do
                                                                                args := (← (do
                                                                                  let r ← (pure args)
                                                                                  let a0 ← (do
                                                                                    let a0 ← (pure context)
                                                                                    let a1 ← (do
                                                                                      let r ← (pure s)
                                                                                      Clj.firstV r)
                                                                                    Compiler_analyze_2 call [a0, a1])
                                                                                  Clj.conjV r a0))
                                                                                do
                                                                                  s := (← (do
                                                                                    let r ← (pure s)
                                                                                    Clj.nextV r))
                                                                                  pure ()
                                                                            else
                                                                              done1 := true
                                                                      do
                                                                        let c ← (do
                                                                          let x ← (pure fexpr)
                                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                          pure (Value.bool b))
                                                                        let b ← Clj.asBool c
                                                                        if b then
                                                                          do
                                                                            let c ← (do
                                                                              let a0 ← (do
                                                                                let a0 ← (pure args)
                                                                                Clj.javaCountV a0)
                                                                              let a1 ← (pure (Value.long 0))
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              pure fexpr
                                                                            else
                                                                              Clj.externalV "Java throw at line None"
                                                                        else
                                                                          do
                                                                            let c ← (do
                                                                              let x ← (pure fexpr)
                                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                              pure (Value.bool b))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              do
                                                                                let qmexpr ← (pure fexpr)
                                                                                do
                                                                                  let c ← ((do
                                                                                    let x ← (do
                                                                                    let a0 ← (do
                                                                                      let o ← (pure qmexpr)
                                                                                      Clj.jfield o "kind")
                                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                    let p ← Clj.asBool x
                                                                                    if p then
                                                                                      (do
                                                                                        let y ← (do
                                                                                    let a0 ← (do
                                                                                      let a0 ← (pure args)
                                                                                      Clj.javaCountV a0)
                                                                                    let a1 ← (pure (Value.long 0))
                                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                        let q ← Clj.asBool y
                                                                                        pure (Value.bool q))
                                                                                    else pure (Value.bool false)))
                                                                                  let b ← Clj.asBool c
                                                                                  if b then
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
                                                                                      let a6 ← (pure args)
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
                                                                                let a5 ← (pure args)
                                                                                let a6 ← (pure tailPosition)
                                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                                    else
                                                      do
                                                        let c ← ((do
                                                          let x ← ((do
                                                          let x ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                          pure (Value.bool b))
                                                          let p ← Clj.asBool x
                                                          if p then
                                                            (do
                                                              let y ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure form)
                                                            Clj.javaCountV a0)
                                                          let a1 ← (pure (Value.long 2))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let q ← Clj.asBool y
                                                              pure (Value.bool q))
                                                          else pure (Value.bool false)))
                                                          let p ← Clj.asBool x
                                                          if p then
                                                            (do
                                                              let y ← (pure (Value.bool false))
                                                              let q ← Clj.asBool y
                                                              pure (Value.bool q))
                                                          else pure (Value.bool false)))
                                                        let b ← Clj.asBool c
                                                        if b then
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
                                                            let mut args := (← (pure (Value.vec [])))
                                                            do
                                                              let mut s := (← (do
                                                                let a0 ← (do
                                                                  let r ← (pure form)
                                                                  Clj.nextV r)
                                                                Clj.seqV a0))
                                                              do
                                                                let mut done1 := false
                                                                while !done1 do
                                                                  do
                                                                    let c ← (do
                                                                      let a0 ← (pure s)
                                                                      let a1 ← (pure Value.nil)
                                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      do
                                                                        args := (← (do
                                                                          let r ← (pure args)
                                                                          let a0 ← (do
                                                                            let a0 ← (pure context)
                                                                            let a1 ← (do
                                                                              let r ← (pure s)
                                                                              Clj.firstV r)
                                                                            Compiler_analyze_2 call [a0, a1])
                                                                          Clj.conjV r a0))
                                                                        do
                                                                          s := (← (do
                                                                            let r ← (pure s)
                                                                            Clj.nextV r))
                                                                          pure ()
                                                                    else
                                                                      done1 := true
                                                              do
                                                                let c ← (do
                                                                  let x ← (pure fexpr)
                                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                  pure (Value.bool b))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    let c ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      pure fexpr
                                                                    else
                                                                      Clj.externalV "Java throw at line None"
                                                                else
                                                                  do
                                                                    let c ← (do
                                                                      let x ← (pure fexpr)
                                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                      pure (Value.bool b))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      do
                                                                        let qmexpr ← (pure fexpr)
                                                                        do
                                                                          let c ← ((do
                                                                            let x ← (do
                                                                            let a0 ← (do
                                                                              let o ← (pure qmexpr)
                                                                              Clj.jfield o "kind")
                                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                            let p ← Clj.asBool x
                                                                            if p then
                                                                              (do
                                                                                let y ← (do
                                                                            let a0 ← (do
                                                                              let a0 ← (pure args)
                                                                              Clj.javaCountV a0)
                                                                            let a1 ← (pure (Value.long 0))
                                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                let q ← Clj.asBool y
                                                                                pure (Value.bool q))
                                                                            else pure (Value.bool false)))
                                                                          let b ← Clj.asBool c
                                                                          if b then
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
                                                                              let a6 ← (pure args)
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
                                                                        let a5 ← (pure args)
                                                                        let a6 ← (pure tailPosition)
                                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                else
                                  do
                                    let c ← ((do
                                      let x ← (do
                                      let x ← (pure fexpr)
                                      let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                      pure (Value.bool b))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (do
                                      let a0 ← (pure context)
                                      let a1 ← (pure (Value.kw "EVAL"))
                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                    let b ← Clj.asBool c
                                    if b then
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
                                              let mut s_2 := (← (do
                                                let a0 ← (pure arglists)
                                                Clj.seqV a0))
                                              do
                                                let mut done2 := false
                                                while !done2 do
                                                  do
                                                    let c ← (do
                                                      let a0 ← (pure s_2)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let mut args_3 := (← (do
                                                          let r ← (pure s_2)
                                                          Clj.firstV r))
                                                        do
                                                          let c ← (do
                                                            let a0 ← (do
                                                              let r ← (pure args_3)
                                                              Clj.javaCountV r)
                                                            let a1 ← (pure arity)
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let primc ← (do
                                                                let a0 ← (pure args_3)
                                                                Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                              do
                                                                let c ← (do
                                                                  let a0 ← (pure primc)
                                                                  let a1 ← (pure Value.nil)
                                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    let meta_ ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure Value.nil)
                                                                        let a1 ← (pure Value.nil)
                                                                        Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                      let a1 ← (pure Value.nil)
                                                                      Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                    do
                                                                      let _ ← (Clj.externalV "Java return inside loop")
                                                                else
                                                                  do
                                                                    let _ ← (Clj.externalV "Java break")
                                                          else
                                                            do
                                                              s_2 := (← (do
                                                                let r ← (pure s_2)
                                                                Clj.nextV r))
                                                              pure ()
                                                    else
                                                      done2 := true
                                              do
                                                let c ← ((do
                                                  let x ← ((do
                                                  let x ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                  pure (Value.bool b))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    (do
                                                      let y ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure form)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 2))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let q ← Clj.asBool y
                                                      pure (Value.bool q))
                                                  else pure (Value.bool false)))
                                                  let p ← Clj.asBool x
                                                  if p then
                                                    (do
                                                      let y ← (pure (Value.bool false))
                                                      let q ← Clj.asBool y
                                                      pure (Value.bool q))
                                                  else pure (Value.bool false)))
                                                let b ← Clj.asBool c
                                                if b then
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
                                                    let mut args := (← (pure (Value.vec [])))
                                                    do
                                                      let mut s := (← (do
                                                        let a0 ← (do
                                                          let r ← (pure form)
                                                          Clj.nextV r)
                                                        Clj.seqV a0))
                                                      do
                                                        let mut done1 := false
                                                        while !done1 do
                                                          do
                                                            let c ← (do
                                                              let a0 ← (pure s)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                args := (← (do
                                                                  let r ← (pure args)
                                                                  let a0 ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (do
                                                                      let r ← (pure s)
                                                                      Clj.firstV r)
                                                                    Compiler_analyze_2 call [a0, a1])
                                                                  Clj.conjV r a0))
                                                                do
                                                                  s := (← (do
                                                                    let r ← (pure s)
                                                                    Clj.nextV r))
                                                                  pure ()
                                                            else
                                                              done1 := true
                                                      do
                                                        let c ← (do
                                                          let x ← (pure fexpr)
                                                          let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                          pure (Value.bool b))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            let c ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              pure fexpr
                                                            else
                                                              Clj.externalV "Java throw at line None"
                                                        else
                                                          do
                                                            let c ← (do
                                                              let x ← (pure fexpr)
                                                              let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                              pure (Value.bool b))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let qmexpr ← (pure fexpr)
                                                                do
                                                                  let c ← ((do
                                                                    let x ← (do
                                                                    let a0 ← (do
                                                                      let o ← (pure qmexpr)
                                                                      Clj.jfield o "kind")
                                                                    let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let p ← Clj.asBool x
                                                                    if p then
                                                                      (do
                                                                        let y ← (do
                                                                    let a0 ← (do
                                                                      let a0 ← (pure args)
                                                                      Clj.javaCountV a0)
                                                                    let a1 ← (pure (Value.long 0))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                        let q ← Clj.asBool y
                                                                        pure (Value.bool q))
                                                                    else pure (Value.bool false)))
                                                                  let b ← Clj.asBool c
                                                                  if b then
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
                                                                      let a6 ← (pure args)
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
                                                                let a5 ← (pure args)
                                                                let a6 ← (pure tailPosition)
                                                                InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                    else
                                      do
                                        let c ← ((do
                                          let x ← ((do
                                          let x ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                          pure (Value.bool b))
                                          let p ← Clj.asBool x
                                          if p then
                                            (do
                                              let y ← (do
                                          let a0 ← (do
                                            let a0 ← (pure form)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 2))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                              let q ← Clj.asBool y
                                              pure (Value.bool q))
                                          else pure (Value.bool false)))
                                          let p ← Clj.asBool x
                                          if p then
                                            (do
                                              let y ← (pure (Value.bool false))
                                              let q ← Clj.asBool y
                                              pure (Value.bool q))
                                          else pure (Value.bool false)))
                                        let b ← Clj.asBool c
                                        if b then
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
                                            let mut args := (← (pure (Value.vec [])))
                                            do
                                              let mut s := (← (do
                                                let a0 ← (do
                                                  let r ← (pure form)
                                                  Clj.nextV r)
                                                Clj.seqV a0))
                                              do
                                                let mut done1 := false
                                                while !done1 do
                                                  do
                                                    let c ← (do
                                                      let a0 ← (pure s)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        args := (← (do
                                                          let r ← (pure args)
                                                          let a0 ← (do
                                                            let a0 ← (pure context)
                                                            let a1 ← (do
                                                              let r ← (pure s)
                                                              Clj.firstV r)
                                                            Compiler_analyze_2 call [a0, a1])
                                                          Clj.conjV r a0))
                                                        do
                                                          s := (← (do
                                                            let r ← (pure s)
                                                            Clj.nextV r))
                                                          pure ()
                                                    else
                                                      done1 := true
                                              do
                                                let c ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                  pure (Value.bool b))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let c ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      pure fexpr
                                                    else
                                                      Clj.externalV "Java throw at line None"
                                                else
                                                  do
                                                    let c ← (do
                                                      let x ← (pure fexpr)
                                                      let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                      pure (Value.bool b))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let qmexpr ← (pure fexpr)
                                                        do
                                                          let c ← ((do
                                                            let x ← (do
                                                            let a0 ← (do
                                                              let o ← (pure qmexpr)
                                                              Clj.jfield o "kind")
                                                            let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let p ← Clj.asBool x
                                                            if p then
                                                              (do
                                                                let y ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure args)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 0))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let q ← Clj.asBool y
                                                                pure (Value.bool q))
                                                            else pure (Value.bool false)))
                                                          let b ← Clj.asBool c
                                                          if b then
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
                                                              let a6 ← (pure args)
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
                                                        let a5 ← (pure args)
                                                        let a6 ← (pure tailPosition)
                                                        InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                          else
                            do
                              let c ← ((do
                                let x ← (do
                                let x ← (pure fexpr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                pure (Value.bool b))
                                let p ← Clj.asBool x
                                if p then
                                  (do
                                    let y ← (do
                                let a0 ← (pure context)
                                let a1 ← (pure (Value.kw "EVAL"))
                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                    let q ← Clj.asBool y
                                    pure (Value.bool q))
                                else pure (Value.bool false)))
                              let b ← Clj.asBool c
                              if b then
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
                                        let mut s_2 := (← (do
                                          let a0 ← (pure arglists)
                                          Clj.seqV a0))
                                        do
                                          let mut done2 := false
                                          while !done2 do
                                            do
                                              let c ← (do
                                                let a0 ← (pure s_2)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let mut args_3 := (← (do
                                                    let r ← (pure s_2)
                                                    Clj.firstV r))
                                                  do
                                                    let c ← (do
                                                      let a0 ← (do
                                                        let r ← (pure args_3)
                                                        Clj.javaCountV r)
                                                      let a1 ← (pure arity)
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let primc ← (do
                                                          let a0 ← (pure args_3)
                                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                        do
                                                          let c ← (do
                                                            let a0 ← (pure primc)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let meta_ ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure Value.nil)
                                                                  let a1 ← (pure Value.nil)
                                                                  Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                let a1 ← (pure Value.nil)
                                                                Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                              do
                                                                let _ ← (Clj.externalV "Java return inside loop")
                                                          else
                                                            do
                                                              let _ ← (Clj.externalV "Java break")
                                                    else
                                                      do
                                                        s_2 := (← (do
                                                          let r ← (pure s_2)
                                                          Clj.nextV r))
                                                        pure ()
                                              else
                                                done2 := true
                                        do
                                          let c ← ((do
                                            let x ← ((do
                                            let x ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                            pure (Value.bool b))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (do
                                            let a0 ← (do
                                              let a0 ← (pure form)
                                              Clj.javaCountV a0)
                                            let a1 ← (pure (Value.long 2))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (pure (Value.bool false))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                          let b ← Clj.asBool c
                                          if b then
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
                                              let mut args := (← (pure (Value.vec [])))
                                              do
                                                let mut s := (← (do
                                                  let a0 ← (do
                                                    let r ← (pure form)
                                                    Clj.nextV r)
                                                  Clj.seqV a0))
                                                do
                                                  let mut done1 := false
                                                  while !done1 do
                                                    do
                                                      let c ← (do
                                                        let a0 ← (pure s)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          args := (← (do
                                                            let r ← (pure args)
                                                            let a0 ← (do
                                                              let a0 ← (pure context)
                                                              let a1 ← (do
                                                                let r ← (pure s)
                                                                Clj.firstV r)
                                                              Compiler_analyze_2 call [a0, a1])
                                                            Clj.conjV r a0))
                                                          do
                                                            s := (← (do
                                                              let r ← (pure s)
                                                              Clj.nextV r))
                                                            pure ()
                                                      else
                                                        done1 := true
                                                do
                                                  let c ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                    pure (Value.bool b))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let c ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure args)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 0))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        pure fexpr
                                                      else
                                                        Clj.externalV "Java throw at line None"
                                                  else
                                                    do
                                                      let c ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                        pure (Value.bool b))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let qmexpr ← (pure fexpr)
                                                          do
                                                            let c ← ((do
                                                              let x ← (do
                                                              let a0 ← (do
                                                                let o ← (pure qmexpr)
                                                                Clj.jfield o "kind")
                                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                (do
                                                                  let y ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let q ← Clj.asBool y
                                                                  pure (Value.bool q))
                                                              else pure (Value.bool false)))
                                                            let b ← Clj.asBool c
                                                            if b then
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
                                                                let a6 ← (pure args)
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
                                                          let a5 ← (pure args)
                                                          let a6 ← (pure tailPosition)
                                                          InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let c ← ((do
                                    let x ← ((do
                                    let x ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                    pure (Value.bool b))
                                    let p ← Clj.asBool x
                                    if p then
                                      (do
                                        let y ← (do
                                    let a0 ← (do
                                      let a0 ← (pure form)
                                      Clj.javaCountV a0)
                                    let a1 ← (pure (Value.long 2))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let q ← Clj.asBool y
                                        pure (Value.bool q))
                                    else pure (Value.bool false)))
                                    let p ← Clj.asBool x
                                    if p then
                                      (do
                                        let y ← (pure (Value.bool false))
                                        let q ← Clj.asBool y
                                        pure (Value.bool q))
                                    else pure (Value.bool false)))
                                  let b ← Clj.asBool c
                                  if b then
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
                                      let mut args := (← (pure (Value.vec [])))
                                      do
                                        let mut s := (← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.nextV r)
                                          Clj.seqV a0))
                                        do
                                          let mut done1 := false
                                          while !done1 do
                                            do
                                              let c ← (do
                                                let a0 ← (pure s)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  args := (← (do
                                                    let r ← (pure args)
                                                    let a0 ← (do
                                                      let a0 ← (pure context)
                                                      let a1 ← (do
                                                        let r ← (pure s)
                                                        Clj.firstV r)
                                                      Compiler_analyze_2 call [a0, a1])
                                                    Clj.conjV r a0))
                                                  do
                                                    s := (← (do
                                                      let r ← (pure s)
                                                      Clj.nextV r))
                                                    pure ()
                                              else
                                                done1 := true
                                        do
                                          let c ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool c
                                          if b then
                                            do
                                              let c ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure args)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 0))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let b ← Clj.asBool c
                                              if b then
                                                pure fexpr
                                              else
                                                Clj.externalV "Java throw at line None"
                                          else
                                            do
                                              let c ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                pure (Value.bool b))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let qmexpr ← (pure fexpr)
                                                  do
                                                    let c ← ((do
                                                      let x ← (do
                                                      let a0 ← (do
                                                        let o ← (pure qmexpr)
                                                        Clj.jfield o "kind")
                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        (do
                                                          let y ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let q ← Clj.asBool y
                                                          pure (Value.bool q))
                                                      else pure (Value.bool false)))
                                                    let b ← Clj.asBool c
                                                    if b then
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
                                                        let a6 ← (pure args)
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
                                                  let a5 ← (pure args)
                                                  let a6 ← (pure tailPosition)
                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                else
                  do
                    let c ← ((do
                      let x ← ((do
                      let x ← (do
                      let a0 ← (pure (Value.bool false))
                      let b ← Clj.asBool a0
                      pure (Value.bool b))
                      let p ← Clj.asBool x
                      if p then
                        (do
                          let y ← (do
                      let x ← (pure fexpr)
                      let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                      pure (Value.bool b))
                          let q ← Clj.asBool y
                          pure (Value.bool q))
                      else pure (Value.bool false)))
                      let p ← Clj.asBool x
                      if p then
                        (do
                          let y ← (do
                      let a0 ← (pure context)
                      let a1 ← (pure (Value.kw "EVAL"))
                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let q ← Clj.asBool y
                          pure (Value.bool q))
                      else pure (Value.bool false)))
                    let b ← Clj.asBool c
                    if b then
                      do
                        let v ← (do
                          let o ← (pure fexpr)
                          Clj.jfield o "var")
                        do
                          let c ← ((do
                            let x ← (do
                            let x ← (do
                              let r ← (pure v)
                              call r "isDynamic" [])
                            let b ← Clj.asBool x
                            pure (Value.bool (!b)))
                            let p ← Clj.asBool x
                            if p then
                              (do
                                let y ← (do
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
                                let q ← Clj.asBool y
                                pure (Value.bool q))
                            else pure (Value.bool false)))
                          let b ← Clj.asBool c
                          if b then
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
                                            let x ← (do
                                            let a0 ← (pure formtag)
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let p ← Clj.asBool x
                                            if p then
                                              pure formtag
                                            else
                                              (do
                                                let x ← (do
                                                let a0 ← (pure sigtag)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let p ← Clj.asBool x
                                                if p then
                                                  pure sigtag
                                                else
                                                  pure vtag)))
                                          let a3 ← (pure tailPosition)
                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.StaticInvokeExpr/parse")
                                        do
                                          let c ← (do
                                            let a0 ← (pure ret)
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let b ← Clj.asBool c
                                          if b then
                                            pure ret
                                          else
                                            do
                                              let c ← ((do
                                                let x ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                                pure (Value.bool b))
                                                let p ← Clj.asBool x
                                                if p then
                                                  (do
                                                    let y ← (do
                                                let a0 ← (pure context)
                                                let a1 ← (pure (Value.kw "EVAL"))
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let q ← Clj.asBool y
                                                    pure (Value.bool q))
                                                else pure (Value.bool false)))
                                              let b ← Clj.asBool c
                                              if b then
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
                                                        let mut s_2 := (← (do
                                                          let a0 ← (pure arglists)
                                                          Clj.seqV a0))
                                                        do
                                                          let mut done2 := false
                                                          while !done2 do
                                                            do
                                                              let c ← (do
                                                                let a0 ← (pure s_2)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  let mut args_3 := (← (do
                                                                    let r ← (pure s_2)
                                                                    Clj.firstV r))
                                                                  do
                                                                    let c ← (do
                                                                      let a0 ← (do
                                                                        let r ← (pure args_3)
                                                                        Clj.javaCountV r)
                                                                      let a1 ← (pure arity)
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      do
                                                                        let primc ← (do
                                                                          let a0 ← (pure args_3)
                                                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                                        do
                                                                          let c ← (do
                                                                            let a0 ← (pure primc)
                                                                            let a1 ← (pure Value.nil)
                                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                          let b ← Clj.asBool c
                                                                          if b then
                                                                            do
                                                                              let meta_ ← (do
                                                                                let a0 ← (do
                                                                                  let a0 ← (pure Value.nil)
                                                                                  let a1 ← (pure Value.nil)
                                                                                  Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                                let a1 ← (pure Value.nil)
                                                                                Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                              do
                                                                                let _ ← (Clj.externalV "Java return inside loop")
                                                                          else
                                                                            do
                                                                              let _ ← (Clj.externalV "Java break")
                                                                    else
                                                                      do
                                                                        s_2 := (← (do
                                                                          let r ← (pure s_2)
                                                                          Clj.nextV r))
                                                                        pure ()
                                                              else
                                                                done2 := true
                                                        do
                                                          let c ← ((do
                                                            let x ← ((do
                                                            let x ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                            pure (Value.bool b))
                                                            let p ← Clj.asBool x
                                                            if p then
                                                              (do
                                                                let y ← (do
                                                            let a0 ← (do
                                                              let a0 ← (pure form)
                                                              Clj.javaCountV a0)
                                                            let a1 ← (pure (Value.long 2))
                                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                                let q ← Clj.asBool y
                                                                pure (Value.bool q))
                                                            else pure (Value.bool false)))
                                                            let p ← Clj.asBool x
                                                            if p then
                                                              (do
                                                                let y ← (pure (Value.bool false))
                                                                let q ← Clj.asBool y
                                                                pure (Value.bool q))
                                                            else pure (Value.bool false)))
                                                          let b ← Clj.asBool c
                                                          if b then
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
                                                              let mut args := (← (pure (Value.vec [])))
                                                              do
                                                                let mut s := (← (do
                                                                  let a0 ← (do
                                                                    let r ← (pure form)
                                                                    Clj.nextV r)
                                                                  Clj.seqV a0))
                                                                do
                                                                  let mut done1 := false
                                                                  while !done1 do
                                                                    do
                                                                      let c ← (do
                                                                        let a0 ← (pure s)
                                                                        let a1 ← (pure Value.nil)
                                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          args := (← (do
                                                                            let r ← (pure args)
                                                                            let a0 ← (do
                                                                              let a0 ← (pure context)
                                                                              let a1 ← (do
                                                                                let r ← (pure s)
                                                                                Clj.firstV r)
                                                                              Compiler_analyze_2 call [a0, a1])
                                                                            Clj.conjV r a0))
                                                                          do
                                                                            s := (← (do
                                                                              let r ← (pure s)
                                                                              Clj.nextV r))
                                                                            pure ()
                                                                      else
                                                                        done1 := true
                                                                do
                                                                  let c ← (do
                                                                    let x ← (pure fexpr)
                                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      let c ← (do
                                                                        let a0 ← (do
                                                                          let a0 ← (pure args)
                                                                          Clj.javaCountV a0)
                                                                        let a1 ← (pure (Value.long 0))
                                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        pure fexpr
                                                                      else
                                                                        Clj.externalV "Java throw at line None"
                                                                  else
                                                                    do
                                                                      let c ← (do
                                                                        let x ← (pure fexpr)
                                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                        pure (Value.bool b))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          let qmexpr ← (pure fexpr)
                                                                          do
                                                                            let c ← ((do
                                                                              let x ← (do
                                                                              let a0 ← (do
                                                                                let o ← (pure qmexpr)
                                                                                Clj.jfield o "kind")
                                                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                              let p ← Clj.asBool x
                                                                              if p then
                                                                                (do
                                                                                  let y ← (do
                                                                              let a0 ← (do
                                                                                let a0 ← (pure args)
                                                                                Clj.javaCountV a0)
                                                                              let a1 ← (pure (Value.long 0))
                                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                                  let q ← Clj.asBool y
                                                                                  pure (Value.bool q))
                                                                              else pure (Value.bool false)))
                                                                            let b ← Clj.asBool c
                                                                            if b then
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
                                                                                let a6 ← (pure args)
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
                                                                          let a5 ← (pure args)
                                                                          let a6 ← (pure tailPosition)
                                                                          InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                                              else
                                                do
                                                  let c ← ((do
                                                    let x ← ((do
                                                    let x ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                                    pure (Value.bool b))
                                                    let p ← Clj.asBool x
                                                    if p then
                                                      (do
                                                        let y ← (do
                                                    let a0 ← (do
                                                      let a0 ← (pure form)
                                                      Clj.javaCountV a0)
                                                    let a1 ← (pure (Value.long 2))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let q ← Clj.asBool y
                                                        pure (Value.bool q))
                                                    else pure (Value.bool false)))
                                                    let p ← Clj.asBool x
                                                    if p then
                                                      (do
                                                        let y ← (pure (Value.bool false))
                                                        let q ← Clj.asBool y
                                                        pure (Value.bool q))
                                                    else pure (Value.bool false)))
                                                  let b ← Clj.asBool c
                                                  if b then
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
                                                      let mut args := (← (pure (Value.vec [])))
                                                      do
                                                        let mut s := (← (do
                                                          let a0 ← (do
                                                            let r ← (pure form)
                                                            Clj.nextV r)
                                                          Clj.seqV a0))
                                                        do
                                                          let mut done1 := false
                                                          while !done1 do
                                                            do
                                                              let c ← (do
                                                                let a0 ← (pure s)
                                                                let a1 ← (pure Value.nil)
                                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  args := (← (do
                                                                    let r ← (pure args)
                                                                    let a0 ← (do
                                                                      let a0 ← (pure context)
                                                                      let a1 ← (do
                                                                        let r ← (pure s)
                                                                        Clj.firstV r)
                                                                      Compiler_analyze_2 call [a0, a1])
                                                                    Clj.conjV r a0))
                                                                  do
                                                                    s := (← (do
                                                                      let r ← (pure s)
                                                                      Clj.nextV r))
                                                                    pure ()
                                                              else
                                                                done1 := true
                                                        do
                                                          let c ← (do
                                                            let x ← (pure fexpr)
                                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                            pure (Value.bool b))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let c ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure args)
                                                                  Clj.javaCountV a0)
                                                                let a1 ← (pure (Value.long 0))
                                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                pure fexpr
                                                              else
                                                                Clj.externalV "Java throw at line None"
                                                          else
                                                            do
                                                              let c ← (do
                                                                let x ← (pure fexpr)
                                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                                pure (Value.bool b))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  let qmexpr ← (pure fexpr)
                                                                  do
                                                                    let c ← ((do
                                                                      let x ← (do
                                                                      let a0 ← (do
                                                                        let o ← (pure qmexpr)
                                                                        Clj.jfield o "kind")
                                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let p ← Clj.asBool x
                                                                      if p then
                                                                        (do
                                                                          let y ← (do
                                                                      let a0 ← (do
                                                                        let a0 ← (pure args)
                                                                        Clj.javaCountV a0)
                                                                      let a1 ← (pure (Value.long 0))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                          let q ← Clj.asBool y
                                                                          pure (Value.bool q))
                                                                      else pure (Value.bool false)))
                                                                    let b ← Clj.asBool c
                                                                    if b then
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
                                                                        let a6 ← (pure args)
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
                                                                  let a5 ← (pure args)
                                                                  let a6 ← (pure tailPosition)
                                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                          else
                            do
                              let c ← ((do
                                let x ← (do
                                let x ← (pure fexpr)
                                let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                                pure (Value.bool b))
                                let p ← Clj.asBool x
                                if p then
                                  (do
                                    let y ← (do
                                let a0 ← (pure context)
                                let a1 ← (pure (Value.kw "EVAL"))
                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                    let q ← Clj.asBool y
                                    pure (Value.bool q))
                                else pure (Value.bool false)))
                              let b ← Clj.asBool c
                              if b then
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
                                        let mut s_2 := (← (do
                                          let a0 ← (pure arglists)
                                          Clj.seqV a0))
                                        do
                                          let mut done2 := false
                                          while !done2 do
                                            do
                                              let c ← (do
                                                let a0 ← (pure s_2)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let mut args_3 := (← (do
                                                    let r ← (pure s_2)
                                                    Clj.firstV r))
                                                  do
                                                    let c ← (do
                                                      let a0 ← (do
                                                        let r ← (pure args_3)
                                                        Clj.javaCountV r)
                                                      let a1 ← (pure arity)
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let primc ← (do
                                                          let a0 ← (pure args_3)
                                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                        do
                                                          let c ← (do
                                                            let a0 ← (pure primc)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let meta_ ← (do
                                                                let a0 ← (do
                                                                  let a0 ← (pure Value.nil)
                                                                  let a1 ← (pure Value.nil)
                                                                  Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                                let a1 ← (pure Value.nil)
                                                                Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                              do
                                                                let _ ← (Clj.externalV "Java return inside loop")
                                                          else
                                                            do
                                                              let _ ← (Clj.externalV "Java break")
                                                    else
                                                      do
                                                        s_2 := (← (do
                                                          let r ← (pure s_2)
                                                          Clj.nextV r))
                                                        pure ()
                                              else
                                                done2 := true
                                        do
                                          let c ← ((do
                                            let x ← ((do
                                            let x ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                            pure (Value.bool b))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (do
                                            let a0 ← (do
                                              let a0 ← (pure form)
                                              Clj.javaCountV a0)
                                            let a1 ← (pure (Value.long 2))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (pure (Value.bool false))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                          let b ← Clj.asBool c
                                          if b then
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
                                              let mut args := (← (pure (Value.vec [])))
                                              do
                                                let mut s := (← (do
                                                  let a0 ← (do
                                                    let r ← (pure form)
                                                    Clj.nextV r)
                                                  Clj.seqV a0))
                                                do
                                                  let mut done1 := false
                                                  while !done1 do
                                                    do
                                                      let c ← (do
                                                        let a0 ← (pure s)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          args := (← (do
                                                            let r ← (pure args)
                                                            let a0 ← (do
                                                              let a0 ← (pure context)
                                                              let a1 ← (do
                                                                let r ← (pure s)
                                                                Clj.firstV r)
                                                              Compiler_analyze_2 call [a0, a1])
                                                            Clj.conjV r a0))
                                                          do
                                                            s := (← (do
                                                              let r ← (pure s)
                                                              Clj.nextV r))
                                                            pure ()
                                                      else
                                                        done1 := true
                                                do
                                                  let c ← (do
                                                    let x ← (pure fexpr)
                                                    let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                                    pure (Value.bool b))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let c ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure args)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 0))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        pure fexpr
                                                      else
                                                        Clj.externalV "Java throw at line None"
                                                  else
                                                    do
                                                      let c ← (do
                                                        let x ← (pure fexpr)
                                                        let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                        pure (Value.bool b))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let qmexpr ← (pure fexpr)
                                                          do
                                                            let c ← ((do
                                                              let x ← (do
                                                              let a0 ← (do
                                                                let o ← (pure qmexpr)
                                                                Clj.jfield o "kind")
                                                              let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                              let p ← Clj.asBool x
                                                              if p then
                                                                (do
                                                                  let y ← (do
                                                              let a0 ← (do
                                                                let a0 ← (pure args)
                                                                Clj.javaCountV a0)
                                                              let a1 ← (pure (Value.long 0))
                                                              pure (Value.bool (Clj.identicalV a0 a1)))
                                                                  let q ← Clj.asBool y
                                                                  pure (Value.bool q))
                                                              else pure (Value.bool false)))
                                                            let b ← Clj.asBool c
                                                            if b then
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
                                                                let a6 ← (pure args)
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
                                                          let a5 ← (pure args)
                                                          let a6 ← (pure tailPosition)
                                                          InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                              else
                                do
                                  let c ← ((do
                                    let x ← ((do
                                    let x ← (do
                                    let x ← (pure fexpr)
                                    let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                    pure (Value.bool b))
                                    let p ← Clj.asBool x
                                    if p then
                                      (do
                                        let y ← (do
                                    let a0 ← (do
                                      let a0 ← (pure form)
                                      Clj.javaCountV a0)
                                    let a1 ← (pure (Value.long 2))
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                        let q ← Clj.asBool y
                                        pure (Value.bool q))
                                    else pure (Value.bool false)))
                                    let p ← Clj.asBool x
                                    if p then
                                      (do
                                        let y ← (pure (Value.bool false))
                                        let q ← Clj.asBool y
                                        pure (Value.bool q))
                                    else pure (Value.bool false)))
                                  let b ← Clj.asBool c
                                  if b then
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
                                      let mut args := (← (pure (Value.vec [])))
                                      do
                                        let mut s := (← (do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            Clj.nextV r)
                                          Clj.seqV a0))
                                        do
                                          let mut done1 := false
                                          while !done1 do
                                            do
                                              let c ← (do
                                                let a0 ← (pure s)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  args := (← (do
                                                    let r ← (pure args)
                                                    let a0 ← (do
                                                      let a0 ← (pure context)
                                                      let a1 ← (do
                                                        let r ← (pure s)
                                                        Clj.firstV r)
                                                      Compiler_analyze_2 call [a0, a1])
                                                    Clj.conjV r a0))
                                                  do
                                                    s := (← (do
                                                      let r ← (pure s)
                                                      Clj.nextV r))
                                                    pure ()
                                              else
                                                done1 := true
                                        do
                                          let c ← (do
                                            let x ← (pure fexpr)
                                            let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                            pure (Value.bool b))
                                          let b ← Clj.asBool c
                                          if b then
                                            do
                                              let c ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure args)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 0))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let b ← Clj.asBool c
                                              if b then
                                                pure fexpr
                                              else
                                                Clj.externalV "Java throw at line None"
                                          else
                                            do
                                              let c ← (do
                                                let x ← (pure fexpr)
                                                let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                pure (Value.bool b))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let qmexpr ← (pure fexpr)
                                                  do
                                                    let c ← ((do
                                                      let x ← (do
                                                      let a0 ← (do
                                                        let o ← (pure qmexpr)
                                                        Clj.jfield o "kind")
                                                      let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        (do
                                                          let y ← (do
                                                      let a0 ← (do
                                                        let a0 ← (pure args)
                                                        Clj.javaCountV a0)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let q ← Clj.asBool y
                                                          pure (Value.bool q))
                                                      else pure (Value.bool false)))
                                                    let b ← Clj.asBool c
                                                    if b then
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
                                                        let a6 ← (pure args)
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
                                                  let a5 ← (pure args)
                                                  let a6 ← (pure tailPosition)
                                                  InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                    else
                      do
                        let c ← ((do
                          let x ← (do
                          let x ← (pure fexpr)
                          let b ← Clj.isInstance x "clojure.lang.Compiler.VarExpr"
                          pure (Value.bool b))
                          let p ← Clj.asBool x
                          if p then
                            (do
                              let y ← (do
                          let a0 ← (pure context)
                          let a1 ← (pure (Value.kw "EVAL"))
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let q ← Clj.asBool y
                              pure (Value.bool q))
                          else pure (Value.bool false)))
                        let b ← Clj.asBool c
                        if b then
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
                                  let mut s_2 := (← (do
                                    let a0 ← (pure arglists)
                                    Clj.seqV a0))
                                  do
                                    let mut done2 := false
                                    while !done2 do
                                      do
                                        let c ← (do
                                          let a0 ← (pure s_2)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let b ← Clj.asBool c
                                        if b then
                                          do
                                            let mut args_3 := (← (do
                                              let r ← (pure s_2)
                                              Clj.firstV r))
                                            do
                                              let c ← (do
                                                let a0 ← (do
                                                  let r ← (pure args_3)
                                                  Clj.javaCountV r)
                                                let a1 ← (pure arity)
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let primc ← (do
                                                    let a0 ← (pure args_3)
                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.FnMethod/primInterface")
                                                  do
                                                    let c ← (do
                                                      let a0 ← (pure primc)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let meta_ ← (do
                                                          let a0 ← (do
                                                            let a0 ← (pure Value.nil)
                                                            let a1 ← (pure Value.nil)
                                                            Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                          let a1 ← (pure Value.nil)
                                                          Clj.externalV "unmodeled static: clojure.lang.RT/conj")
                                                        do
                                                          let _ ← (Clj.externalV "Java return inside loop")
                                                    else
                                                      do
                                                        let _ ← (Clj.externalV "Java break")
                                              else
                                                do
                                                  s_2 := (← (do
                                                    let r ← (pure s_2)
                                                    Clj.nextV r))
                                                  pure ()
                                        else
                                          done2 := true
                                  do
                                    let c ← ((do
                                      let x ← ((do
                                      let x ← (do
                                      let x ← (pure fexpr)
                                      let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                                      pure (Value.bool b))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (do
                                      let a0 ← (do
                                        let a0 ← (pure form)
                                        Clj.javaCountV a0)
                                      let a1 ← (pure (Value.long 2))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                      let p ← Clj.asBool x
                                      if p then
                                        (do
                                          let y ← (pure (Value.bool false))
                                          let q ← Clj.asBool y
                                          pure (Value.bool q))
                                      else pure (Value.bool false)))
                                    let b ← Clj.asBool c
                                    if b then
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
                                        let mut args := (← (pure (Value.vec [])))
                                        do
                                          let mut s := (← (do
                                            let a0 ← (do
                                              let r ← (pure form)
                                              Clj.nextV r)
                                            Clj.seqV a0))
                                          do
                                            let mut done1 := false
                                            while !done1 do
                                              do
                                                let c ← (do
                                                  let a0 ← (pure s)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    args := (← (do
                                                      let r ← (pure args)
                                                      let a0 ← (do
                                                        let a0 ← (pure context)
                                                        let a1 ← (do
                                                          let r ← (pure s)
                                                          Clj.firstV r)
                                                        Compiler_analyze_2 call [a0, a1])
                                                      Clj.conjV r a0))
                                                    do
                                                      s := (← (do
                                                        let r ← (pure s)
                                                        Clj.nextV r))
                                                      pure ()
                                                else
                                                  done1 := true
                                          do
                                            let c ← (do
                                              let x ← (pure fexpr)
                                              let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                              pure (Value.bool b))
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                let c ← (do
                                                  let a0 ← (do
                                                    let a0 ← (pure args)
                                                    Clj.javaCountV a0)
                                                  let a1 ← (pure (Value.long 0))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                let b ← Clj.asBool c
                                                if b then
                                                  pure fexpr
                                                else
                                                  Clj.externalV "Java throw at line None"
                                            else
                                              do
                                                let c ← (do
                                                  let x ← (pure fexpr)
                                                  let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                                  pure (Value.bool b))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let qmexpr ← (pure fexpr)
                                                    do
                                                      let c ← ((do
                                                        let x ← (do
                                                        let a0 ← (do
                                                          let o ← (pure qmexpr)
                                                          Clj.jfield o "kind")
                                                        let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (do
                                                        let a0 ← (do
                                                          let a0 ← (pure args)
                                                          Clj.javaCountV a0)
                                                        let a1 ← (pure (Value.long 0))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                      let b ← Clj.asBool c
                                                      if b then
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
                                                          let a6 ← (pure args)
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
                                                    let a5 ← (pure args)
                                                    let a6 ← (pure tailPosition)
                                                    InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
                        else
                          do
                            let c ← ((do
                              let x ← ((do
                              let x ← (do
                              let x ← (pure fexpr)
                              let b ← Clj.isInstance x "clojure.lang.Compiler.KeywordExpr"
                              pure (Value.bool b))
                              let p ← Clj.asBool x
                              if p then
                                (do
                                  let y ← (do
                              let a0 ← (do
                                let a0 ← (pure form)
                                Clj.javaCountV a0)
                              let a1 ← (pure (Value.long 2))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                                  let q ← Clj.asBool y
                                  pure (Value.bool q))
                              else pure (Value.bool false)))
                              let p ← Clj.asBool x
                              if p then
                                (do
                                  let y ← (pure (Value.bool false))
                                  let q ← Clj.asBool y
                                  pure (Value.bool q))
                              else pure (Value.bool false)))
                            let b ← Clj.asBool c
                            if b then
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
                                let mut args := (← (pure (Value.vec [])))
                                do
                                  let mut s := (← (do
                                    let a0 ← (do
                                      let r ← (pure form)
                                      Clj.nextV r)
                                    Clj.seqV a0))
                                  do
                                    let mut done1 := false
                                    while !done1 do
                                      do
                                        let c ← (do
                                          let a0 ← (pure s)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let b ← Clj.asBool c
                                        if b then
                                          do
                                            args := (← (do
                                              let r ← (pure args)
                                              let a0 ← (do
                                                let a0 ← (pure context)
                                                let a1 ← (do
                                                  let r ← (pure s)
                                                  Clj.firstV r)
                                                Compiler_analyze_2 call [a0, a1])
                                              Clj.conjV r a0))
                                            do
                                              s := (← (do
                                                let r ← (pure s)
                                                Clj.nextV r))
                                              pure ()
                                        else
                                          done1 := true
                                  do
                                    let c ← (do
                                      let x ← (pure fexpr)
                                      let b ← Clj.isInstance x "clojure.lang.Compiler.StaticFieldExpr"
                                      pure (Value.bool b))
                                    let b ← Clj.asBool c
                                    if b then
                                      do
                                        let c ← (do
                                          let a0 ← (do
                                            let a0 ← (pure args)
                                            Clj.javaCountV a0)
                                          let a1 ← (pure (Value.long 0))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                        let b ← Clj.asBool c
                                        if b then
                                          pure fexpr
                                        else
                                          Clj.externalV "Java throw at line None"
                                    else
                                      do
                                        let c ← (do
                                          let x ← (pure fexpr)
                                          let b ← Clj.isInstance x "clojure.lang.Compiler.QualifiedMethodExpr"
                                          pure (Value.bool b))
                                        let b ← Clj.asBool c
                                        if b then
                                          do
                                            let qmexpr ← (pure fexpr)
                                            do
                                              let c ← ((do
                                                let x ← (do
                                                let a0 ← (do
                                                  let o ← (pure qmexpr)
                                                  Clj.jfield o "kind")
                                                let a1 ← (Clj.externalV "unmodeled static field: clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/INSTANCE")
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                let p ← Clj.asBool x
                                                if p then
                                                  (do
                                                    let y ← (do
                                                let a0 ← (do
                                                  let a0 ← (pure args)
                                                  Clj.javaCountV a0)
                                                let a1 ← (pure (Value.long 0))
                                                pure (Value.bool (Clj.identicalV a0 a1)))
                                                    let q ← Clj.asBool y
                                                    pure (Value.bool q))
                                                else pure (Value.bool false)))
                                              let b ← Clj.asBool c
                                              if b then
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
                                                  let a6 ← (pure args)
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
                                            let a5 ← (pure args)
                                            let a6 ← (pure tailPosition)
                                            InvokeExpr_new call [a0, a1, a2, a3, a4, a5, a6]
  partial def InvokeExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.InvokeExpr/eval" args.length)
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
                  let c ← (do
                    let a0 ← (pure i)
                    let a1 ← (do
                      let r ← (Clj.jfield this "args")
                      Clj.javaCountV r)
                    Clj.lt a0 a1)
                  let b ← Clj.asBool c
                  if b then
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
              Clj.invokeValue r a0
  partial def BodyExprParser_parse (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 2 then
      .error (.arity "clojure.lang.Compiler.BodyExpr.Parser/parse" args.length)
    else
      let context := args.getD 0 Value.nil
      let frms := args.getD 1 Value.nil
      do
        let mut forms := (← (pure frms))
        do
          let c ← (do
            let a0 ← (do
              let a0 ← (pure forms)
              Clj.firstV a0)
            let a1 ← (pure (Value.sym "do"))
            Clj.equivV a0 a1)
          let b ← Clj.asBool c
          if b then
            do
              forms := (← (do
                let a0 ← (pure forms)
                Clj.nextV a0))
              do
                let mut exprs := (← (pure (Value.vec [])))
                do
                  do
                    let mut done1 := false
                    while !done1 do
                      do
                        let c ← (do
                          let a0 ← (pure forms)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                        let b ← Clj.asBool c
                        if b then
                          do
                            let e ← ((do
                              let x ← ((do
                              let x ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "EVAL"))
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let p ← Clj.asBool x
                              if p then
                                (do
                                  let y ← ((do
                              let x ← (do
                              let a0 ← (pure context)
                              let a1 ← (pure (Value.kw "STATEMENT"))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                              let p ← Clj.asBool x
                              if p then
                                pure (Value.bool true)
                              else
                                (do
                                  let y ← (do
                              let a0 ← (do
                                let r ← (pure forms)
                                Clj.nextV r)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                  let q ← Clj.asBool y
                                  pure (Value.bool q))))
                                  let q ← Clj.asBool y
                                  pure (Value.bool q))
                              else pure (Value.bool false)))
                              let p ← Clj.asBool x
                              if p then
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
                              exprs := (← (do
                                let r ← (pure exprs)
                                let a0 ← (pure e)
                                Clj.conjV r a0))
                              do
                                forms := (← (do
                                  let r ← (pure forms)
                                  Clj.nextV r))
                                pure ()
                        else
                          done1 := true
                  do
                    let c ← (do
                      let a0 ← (do
                        let r ← (pure exprs)
                        Clj.javaCountV r)
                      let a1 ← (pure (Value.long 0))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let b ← Clj.asBool c
                    if b then
                      do
                        exprs := (← (do
                          let r ← (pure exprs)
                          let a0 ← (pure (Value.jobj "clojure.lang.Compiler.NilExpr" []))
                          Clj.conjV r a0))
                        do
                          let a0 ← (pure exprs)
                          BodyExpr_new call [a0]
                    else
                      do
                        let a0 ← (pure exprs)
                        BodyExpr_new call [a0]
          else
            do
              let mut exprs := (← (pure (Value.vec [])))
              do
                do
                  let mut done1 := false
                  while !done1 do
                    do
                      let c ← (do
                        let a0 ← (pure forms)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                      let b ← Clj.asBool c
                      if b then
                        do
                          let e ← ((do
                            let x ← ((do
                            let x ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "EVAL"))
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let p ← Clj.asBool x
                            if p then
                              (do
                                let y ← ((do
                            let x ← (do
                            let a0 ← (pure context)
                            let a1 ← (pure (Value.kw "STATEMENT"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                            let p ← Clj.asBool x
                            if p then
                              pure (Value.bool true)
                            else
                              (do
                                let y ← (do
                            let a0 ← (do
                              let r ← (pure forms)
                              Clj.nextV r)
                            let a1 ← (pure Value.nil)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                let q ← Clj.asBool y
                                pure (Value.bool q))))
                                let q ← Clj.asBool y
                                pure (Value.bool q))
                            else pure (Value.bool false)))
                            let p ← Clj.asBool x
                            if p then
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
                            exprs := (← (do
                              let r ← (pure exprs)
                              let a0 ← (pure e)
                              Clj.conjV r a0))
                            do
                              forms := (← (do
                                let r ← (pure forms)
                                Clj.nextV r))
                              pure ()
                      else
                        done1 := true
                do
                  let c ← (do
                    let a0 ← (do
                      let r ← (pure exprs)
                      Clj.javaCountV r)
                    let a1 ← (pure (Value.long 0))
                    pure (Value.bool (Clj.identicalV a0 a1)))
                  let b ← Clj.asBool c
                  if b then
                    do
                      exprs := (← (do
                        let r ← (pure exprs)
                        let a0 ← (pure (Value.jobj "clojure.lang.Compiler.NilExpr" []))
                        Clj.conjV r a0))
                      do
                        let a0 ← (pure exprs)
                        BodyExpr_new call [a0]
                  else
                    do
                      let a0 ← (pure exprs)
                      BodyExpr_new call [a0]
  partial def BodyExpr_eval (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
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
  partial def BindingInit_binding (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.BindingInit/binding" args.length)
    else
      Clj.jfield this "binding"
  partial def BindingInit_init (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
    if args.length != 0 then
      .error (.arity "clojure.lang.Compiler.BindingInit/init" args.length)
    else
      Clj.jfield this "init"
  partial def Compiler_analyze_3 (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 3 then
      .error (.arity "clojure.lang.Compiler/analyze" args.length)
    else
      let context := args.getD 0 Value.nil
      let mut form := args.getD 1 Value.nil
      let name := args.getD 2 Value.nil
      do
        let c ← (do
          let x ← (pure form)
          let b ← Clj.isInstance x "clojure.lang.LazySeq"
          pure (Value.bool b))
        let b ← Clj.asBool c
        if b then
          do
            let mform ← (pure form)
            do
              form := (← (do
                let a0 ← (pure form)
                Clj.seqV a0))
              do
                let c ← (do
                  let a0 ← (pure form)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let b ← Clj.asBool c
                if b then
                  do
                    form := (← (pure (Value.lst [])))
                    do
                      form := (← (do
                        let r ← (pure form)
                        pure r))
                      do
                        let c ← (do
                          let a0 ← (pure form)
                          let a1 ← (pure Value.nil)
                          pure (Value.bool (Clj.identicalV a0 a1)))
                        let b ← Clj.asBool c
                        if b then
                          pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
                        else
                          do
                            let c ← (do
                              let a0 ← (pure form)
                              let a1 ← (pure (Value.bool true))
                              pure (Value.bool (Clj.identicalV a0 a1)))
                            let b ← Clj.asBool c
                            if b then
                              pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
                            else
                              do
                                let c ← (do
                                  let a0 ← (pure form)
                                  let a1 ← (pure (Value.bool false))
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                let b ← Clj.asBool c
                                if b then
                                  pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                                else
                                  do
                                    let fclass ← (do
                                      let r ← (pure form)
                                      pure (Clj.classOfV r))
                                    do
                                      let c ← (do
                                        let a0 ← (pure fclass)
                                        let a1 ← (pure (Value.str "clojure.lang.Symbol"))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                      let b ← Clj.asBool c
                                      if b then
                                        do
                                          let a0 ← (pure form)
                                          Clj.externalV "unmodeled static: clojure.lang.Compiler/analyzeSymbol"
                                      else
                                        do
                                          let c ← (do
                                            let a0 ← (pure fclass)
                                            let a1 ← (pure (Value.str "clojure.lang.Keyword"))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                          let b ← Clj.asBool c
                                          if b then
                                            do
                                              let a0 ← (pure form)
                                              KeywordExpr_new call [a0]
                                          else
                                            do
                                              let c ← (do
                                                let x ← (pure form)
                                                let b ← Clj.isInstance x "java.lang.Number"
                                                pure (Value.bool b))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let a0 ← (pure form)
                                                  NumberExpr_parse call [a0]
                                              else
                                                do
                                                  let c ← (do
                                                    let a0 ← (pure fclass)
                                                    let a1 ← (pure (Value.str "java.lang.String"))
                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        pure r)
                                                      StringExpr_new call [a0]
                                                  else
                                                    do
                                                      let c ← ((do
                                                        let x ← ((do
                                                        let x ← ((do
                                                        let x ← (do
                                                        let x ← (pure form)
                                                        let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                                        pure (Value.bool b))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (do
                                                        let x ← (do
                                                          let x ← (pure form)
                                                          let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                          pure (Value.bool b))
                                                        let b ← Clj.asBool x
                                                        pure (Value.bool (!b)))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (do
                                                        let x ← (do
                                                          let x ← (pure form)
                                                          let b ← Clj.isInstance x "clojure.lang.IType"
                                                          pure (Value.bool b))
                                                        let b ← Clj.asBool x
                                                        pure (Value.bool (!b)))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                        let p ← Clj.asBool x
                                                        if p then
                                                          (do
                                                            let y ← (do
                                                        let a0 ← (do
                                                          let r ← (pure form)
                                                          Clj.javaCountV r)
                                                        let a1 ← (pure (Value.long 0))
                                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                                            let q ← Clj.asBool y
                                                            pure (Value.bool q))
                                                        else pure (Value.bool false)))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let mut ret := (← (do
                                                            let a0 ← (pure form)
                                                            EmptyExpr_new call [a0]))
                                                          do
                                                            let c ← (do
                                                              let a0 ← (pure Value.nil)
                                                              let a1 ← (pure Value.nil)
                                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                ret := (← (do
                                                                  let a0 ← (pure ret)
                                                                  let a1 ← (do
                                                                    let a0 ← ((do
                                                                      let x ← (do
                                                                      let a0 ← (pure context)
                                                                      let a1 ← (pure (Value.kw "EVAL"))
                                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                                      let p ← Clj.asBool x
                                                                      if p then
                                                                        pure context
                                                                      else
                                                                        pure (Value.kw "EXPRESSION")))
                                                                    let a1 ← (do
                                                                      let r ← (pure form)
                                                                      pure Value.nil)
                                                                    MapExpr_parse call [a0, a1])
                                                                  MetaExpr_new call [a0, a1]))
                                                                pure ret
                                                            else
                                                              pure ret
                                                      else
                                                        do
                                                          let c ← (do
                                                            let x ← (pure form)
                                                            let b ← Clj.isInstance x "clojure.lang.ISeq"
                                                            pure (Value.bool b))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let a0 ← (pure context)
                                                              let a1 ← (pure form)
                                                              let a2 ← (pure name)
                                                              Compiler_analyzeSeq call [a0, a1, a2]
                                                          else
                                                            do
                                                              let c ← (do
                                                                let x ← (pure form)
                                                                let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                                pure (Value.bool b))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (pure form)
                                                                  VectorExpr_parse call [a0, a1]
                                                              else
                                                                do
                                                                  let c ← (do
                                                                    let x ← (pure form)
                                                                    let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      let a0 ← (pure form)
                                                                      ConstantExpr_new call [a0]
                                                                  else
                                                                    do
                                                                      let c ← (do
                                                                        let x ← (pure form)
                                                                        let b ← Clj.isInstance x "clojure.lang.IType"
                                                                        pure (Value.bool b))
                                                                      let b ← Clj.asBool c
                                                                      if b then
                                                                        do
                                                                          let a0 ← (pure form)
                                                                          ConstantExpr_new call [a0]
                                                                      else
                                                                        do
                                                                          let c ← (do
                                                                            let x ← (pure form)
                                                                            let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                                                                            pure (Value.bool b))
                                                                          let b ← Clj.asBool c
                                                                          if b then
                                                                            do
                                                                              let a0 ← (pure context)
                                                                              let a1 ← (pure form)
                                                                              MapExpr_parse call [a0, a1]
                                                                          else
                                                                            do
                                                                              let c ← (do
                                                                                let x ← (pure form)
                                                                                let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                                                                                pure (Value.bool b))
                                                                              let b ← Clj.asBool c
                                                                              if b then
                                                                                do
                                                                                  let a0 ← (pure context)
                                                                                  let a1 ← (pure form)
                                                                                  SetExpr_parse call [a0, a1]
                                                                              else
                                                                                do
                                                                                  let a0 ← (pure form)
                                                                                  ConstantExpr_new call [a0]
                else
                  do
                    form := (← (do
                      let r ← (pure form)
                      pure r))
                    do
                      let c ← (do
                        let a0 ← (pure form)
                        let a1 ← (pure Value.nil)
                        pure (Value.bool (Clj.identicalV a0 a1)))
                      let b ← Clj.asBool c
                      if b then
                        pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
                      else
                        do
                          let c ← (do
                            let a0 ← (pure form)
                            let a1 ← (pure (Value.bool true))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                          let b ← Clj.asBool c
                          if b then
                            pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
                          else
                            do
                              let c ← (do
                                let a0 ← (pure form)
                                let a1 ← (pure (Value.bool false))
                                pure (Value.bool (Clj.identicalV a0 a1)))
                              let b ← Clj.asBool c
                              if b then
                                pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                              else
                                do
                                  let fclass ← (do
                                    let r ← (pure form)
                                    pure (Clj.classOfV r))
                                  do
                                    let c ← (do
                                      let a0 ← (pure fclass)
                                      let a1 ← (pure (Value.str "clojure.lang.Symbol"))
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                    let b ← Clj.asBool c
                                    if b then
                                      do
                                        let a0 ← (pure form)
                                        Clj.externalV "unmodeled static: clojure.lang.Compiler/analyzeSymbol"
                                    else
                                      do
                                        let c ← (do
                                          let a0 ← (pure fclass)
                                          let a1 ← (pure (Value.str "clojure.lang.Keyword"))
                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                        let b ← Clj.asBool c
                                        if b then
                                          do
                                            let a0 ← (pure form)
                                            KeywordExpr_new call [a0]
                                        else
                                          do
                                            let c ← (do
                                              let x ← (pure form)
                                              let b ← Clj.isInstance x "java.lang.Number"
                                              pure (Value.bool b))
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                let a0 ← (pure form)
                                                NumberExpr_parse call [a0]
                                            else
                                              do
                                                let c ← (do
                                                  let a0 ← (pure fclass)
                                                  let a1 ← (pure (Value.str "java.lang.String"))
                                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let a0 ← (do
                                                      let r ← (pure form)
                                                      pure r)
                                                    StringExpr_new call [a0]
                                                else
                                                  do
                                                    let c ← ((do
                                                      let x ← ((do
                                                      let x ← ((do
                                                      let x ← (do
                                                      let x ← (pure form)
                                                      let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                                      pure (Value.bool b))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        (do
                                                          let y ← (do
                                                      let x ← (do
                                                        let x ← (pure form)
                                                        let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                        pure (Value.bool b))
                                                      let b ← Clj.asBool x
                                                      pure (Value.bool (!b)))
                                                          let q ← Clj.asBool y
                                                          pure (Value.bool q))
                                                      else pure (Value.bool false)))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        (do
                                                          let y ← (do
                                                      let x ← (do
                                                        let x ← (pure form)
                                                        let b ← Clj.isInstance x "clojure.lang.IType"
                                                        pure (Value.bool b))
                                                      let b ← Clj.asBool x
                                                      pure (Value.bool (!b)))
                                                          let q ← Clj.asBool y
                                                          pure (Value.bool q))
                                                      else pure (Value.bool false)))
                                                      let p ← Clj.asBool x
                                                      if p then
                                                        (do
                                                          let y ← (do
                                                      let a0 ← (do
                                                        let r ← (pure form)
                                                        Clj.javaCountV r)
                                                      let a1 ← (pure (Value.long 0))
                                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let q ← Clj.asBool y
                                                          pure (Value.bool q))
                                                      else pure (Value.bool false)))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let mut ret := (← (do
                                                          let a0 ← (pure form)
                                                          EmptyExpr_new call [a0]))
                                                        do
                                                          let c ← (do
                                                            let a0 ← (pure Value.nil)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              ret := (← (do
                                                                let a0 ← (pure ret)
                                                                let a1 ← (do
                                                                  let a0 ← ((do
                                                                    let x ← (do
                                                                    let a0 ← (pure context)
                                                                    let a1 ← (pure (Value.kw "EVAL"))
                                                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                                                    let p ← Clj.asBool x
                                                                    if p then
                                                                      pure context
                                                                    else
                                                                      pure (Value.kw "EXPRESSION")))
                                                                  let a1 ← (do
                                                                    let r ← (pure form)
                                                                    pure Value.nil)
                                                                  MapExpr_parse call [a0, a1])
                                                                MetaExpr_new call [a0, a1]))
                                                              pure ret
                                                          else
                                                            pure ret
                                                    else
                                                      do
                                                        let c ← (do
                                                          let x ← (pure form)
                                                          let b ← Clj.isInstance x "clojure.lang.ISeq"
                                                          pure (Value.bool b))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            let a0 ← (pure context)
                                                            let a1 ← (pure form)
                                                            let a2 ← (pure name)
                                                            Compiler_analyzeSeq call [a0, a1, a2]
                                                        else
                                                          do
                                                            let c ← (do
                                                              let x ← (pure form)
                                                              let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                              pure (Value.bool b))
                                                            let b ← Clj.asBool c
                                                            if b then
                                                              do
                                                                let a0 ← (pure context)
                                                                let a1 ← (pure form)
                                                                VectorExpr_parse call [a0, a1]
                                                            else
                                                              do
                                                                let c ← (do
                                                                  let x ← (pure form)
                                                                  let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                                  pure (Value.bool b))
                                                                let b ← Clj.asBool c
                                                                if b then
                                                                  do
                                                                    let a0 ← (pure form)
                                                                    ConstantExpr_new call [a0]
                                                                else
                                                                  do
                                                                    let c ← (do
                                                                      let x ← (pure form)
                                                                      let b ← Clj.isInstance x "clojure.lang.IType"
                                                                      pure (Value.bool b))
                                                                    let b ← Clj.asBool c
                                                                    if b then
                                                                      do
                                                                        let a0 ← (pure form)
                                                                        ConstantExpr_new call [a0]
                                                                    else
                                                                      do
                                                                        let c ← (do
                                                                          let x ← (pure form)
                                                                          let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                                                                          pure (Value.bool b))
                                                                        let b ← Clj.asBool c
                                                                        if b then
                                                                          do
                                                                            let a0 ← (pure context)
                                                                            let a1 ← (pure form)
                                                                            MapExpr_parse call [a0, a1]
                                                                        else
                                                                          do
                                                                            let c ← (do
                                                                              let x ← (pure form)
                                                                              let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                                                                              pure (Value.bool b))
                                                                            let b ← Clj.asBool c
                                                                            if b then
                                                                              do
                                                                                let a0 ← (pure context)
                                                                                let a1 ← (pure form)
                                                                                SetExpr_parse call [a0, a1]
                                                                            else
                                                                              do
                                                                                let a0 ← (pure form)
                                                                                ConstantExpr_new call [a0]
        else
          do
            let c ← (do
              let a0 ← (pure form)
              let a1 ← (pure Value.nil)
              pure (Value.bool (Clj.identicalV a0 a1)))
            let b ← Clj.asBool c
            if b then
              pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])
            else
              do
                let c ← (do
                  let a0 ← (pure form)
                  let a1 ← (pure (Value.bool true))
                  pure (Value.bool (Clj.identicalV a0 a1)))
                let b ← Clj.asBool c
                if b then
                  pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])
                else
                  do
                    let c ← (do
                      let a0 ← (pure form)
                      let a1 ← (pure (Value.bool false))
                      pure (Value.bool (Clj.identicalV a0 a1)))
                    let b ← Clj.asBool c
                    if b then
                      pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])
                    else
                      do
                        let fclass ← (do
                          let r ← (pure form)
                          pure (Clj.classOfV r))
                        do
                          let c ← (do
                            let a0 ← (pure fclass)
                            let a1 ← (pure (Value.str "clojure.lang.Symbol"))
                            pure (Value.bool (Clj.identicalV a0 a1)))
                          let b ← Clj.asBool c
                          if b then
                            do
                              let a0 ← (pure form)
                              Clj.externalV "unmodeled static: clojure.lang.Compiler/analyzeSymbol"
                          else
                            do
                              let c ← (do
                                let a0 ← (pure fclass)
                                let a1 ← (pure (Value.str "clojure.lang.Keyword"))
                                pure (Value.bool (Clj.identicalV a0 a1)))
                              let b ← Clj.asBool c
                              if b then
                                do
                                  let a0 ← (pure form)
                                  KeywordExpr_new call [a0]
                              else
                                do
                                  let c ← (do
                                    let x ← (pure form)
                                    let b ← Clj.isInstance x "java.lang.Number"
                                    pure (Value.bool b))
                                  let b ← Clj.asBool c
                                  if b then
                                    do
                                      let a0 ← (pure form)
                                      NumberExpr_parse call [a0]
                                  else
                                    do
                                      let c ← (do
                                        let a0 ← (pure fclass)
                                        let a1 ← (pure (Value.str "java.lang.String"))
                                        pure (Value.bool (Clj.identicalV a0 a1)))
                                      let b ← Clj.asBool c
                                      if b then
                                        do
                                          let a0 ← (do
                                            let r ← (pure form)
                                            pure r)
                                          StringExpr_new call [a0]
                                      else
                                        do
                                          let c ← ((do
                                            let x ← ((do
                                            let x ← ((do
                                            let x ← (do
                                            let x ← (pure form)
                                            let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
                                            pure (Value.bool b))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (do
                                            let x ← (do
                                              let x ← (pure form)
                                              let b ← Clj.isInstance x "clojure.lang.IRecord"
                                              pure (Value.bool b))
                                            let b ← Clj.asBool x
                                            pure (Value.bool (!b)))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (do
                                            let x ← (do
                                              let x ← (pure form)
                                              let b ← Clj.isInstance x "clojure.lang.IType"
                                              pure (Value.bool b))
                                            let b ← Clj.asBool x
                                            pure (Value.bool (!b)))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                            let p ← Clj.asBool x
                                            if p then
                                              (do
                                                let y ← (do
                                            let a0 ← (do
                                              let r ← (pure form)
                                              Clj.javaCountV r)
                                            let a1 ← (pure (Value.long 0))
                                            pure (Value.bool (Clj.identicalV a0 a1)))
                                                let q ← Clj.asBool y
                                                pure (Value.bool q))
                                            else pure (Value.bool false)))
                                          let b ← Clj.asBool c
                                          if b then
                                            do
                                              let mut ret := (← (do
                                                let a0 ← (pure form)
                                                EmptyExpr_new call [a0]))
                                              do
                                                let c ← (do
                                                  let a0 ← (pure Value.nil)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    ret := (← (do
                                                      let a0 ← (pure ret)
                                                      let a1 ← (do
                                                        let a0 ← ((do
                                                          let x ← (do
                                                          let a0 ← (pure context)
                                                          let a1 ← (pure (Value.kw "EVAL"))
                                                          pure (Value.bool (Clj.identicalV a0 a1)))
                                                          let p ← Clj.asBool x
                                                          if p then
                                                            pure context
                                                          else
                                                            pure (Value.kw "EXPRESSION")))
                                                        let a1 ← (do
                                                          let r ← (pure form)
                                                          pure Value.nil)
                                                        MapExpr_parse call [a0, a1])
                                                      MetaExpr_new call [a0, a1]))
                                                    pure ret
                                                else
                                                  pure ret
                                          else
                                            do
                                              let c ← (do
                                                let x ← (pure form)
                                                let b ← Clj.isInstance x "clojure.lang.ISeq"
                                                pure (Value.bool b))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure form)
                                                  let a2 ← (pure name)
                                                  Compiler_analyzeSeq call [a0, a1, a2]
                                              else
                                                do
                                                  let c ← (do
                                                    let x ← (pure form)
                                                    let b ← Clj.isInstance x "clojure.lang.IPersistentVector"
                                                    pure (Value.bool b))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let a0 ← (pure context)
                                                      let a1 ← (pure form)
                                                      VectorExpr_parse call [a0, a1]
                                                  else
                                                    do
                                                      let c ← (do
                                                        let x ← (pure form)
                                                        let b ← Clj.isInstance x "clojure.lang.IRecord"
                                                        pure (Value.bool b))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let a0 ← (pure form)
                                                          ConstantExpr_new call [a0]
                                                      else
                                                        do
                                                          let c ← (do
                                                            let x ← (pure form)
                                                            let b ← Clj.isInstance x "clojure.lang.IType"
                                                            pure (Value.bool b))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let a0 ← (pure form)
                                                              ConstantExpr_new call [a0]
                                                          else
                                                            do
                                                              let c ← (do
                                                                let x ← (pure form)
                                                                let b ← Clj.isInstance x "clojure.lang.IPersistentMap"
                                                                pure (Value.bool b))
                                                              let b ← Clj.asBool c
                                                              if b then
                                                                do
                                                                  let a0 ← (pure context)
                                                                  let a1 ← (pure form)
                                                                  MapExpr_parse call [a0, a1]
                                                              else
                                                                do
                                                                  let c ← (do
                                                                    let x ← (pure form)
                                                                    let b ← Clj.isInstance x "clojure.lang.IPersistentSet"
                                                                    pure (Value.bool b))
                                                                  let b ← Clj.asBool c
                                                                  if b then
                                                                    do
                                                                      let a0 ← (pure context)
                                                                      let a1 ← (pure form)
                                                                      SetExpr_parse call [a0, a1]
                                                                  else
                                                                    do
                                                                      let a0 ← (pure form)
                                                                      ConstantExpr_new call [a0]
  partial def Compiler_analyzeSeq (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 3 then
      .error (.arity "clojure.lang.Compiler/analyzeSeq" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      let name := args.getD 2 Value.nil
      do
        let mut line := (← (pure (Value.long 0)))
        do
          let mut column := (← (pure (Value.long 0)))
          do
            let c ← ((do
              let x ← (do
              let a0 ← (pure Value.nil)
              let a1 ← (pure Value.nil)
              pure (Value.bool ((!Clj.identicalV a0 a1))))
              let p ← Clj.asBool x
              if p then
                (do
                  let y ← (do
              let r ← (pure Value.nil)
              let a0 ← (pure (Value.kw "line"))
              Clj.containsV r a0)
                  let q ← Clj.asBool y
                  pure (Value.bool q))
              else pure (Value.bool false)))
            let b ← Clj.asBool c
            if b then
              do
                line := (← (do
                  let r ← (pure Value.nil)
                  let a0 ← (pure (Value.kw "line"))
                  call r "valAt" [a0]))
                do
                  let c ← ((do
                    let x ← (do
                    let a0 ← (pure Value.nil)
                    let a1 ← (pure Value.nil)
                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                    let p ← Clj.asBool x
                    if p then
                      (do
                        let y ← (do
                    let r ← (pure Value.nil)
                    let a0 ← (pure (Value.kw "column"))
                    Clj.containsV r a0)
                        let q ← Clj.asBool y
                        pure (Value.bool q))
                    else pure (Value.bool false)))
                  let b ← Clj.asBool c
                  if b then
                    do
                      column := (← (do
                        let r ← (pure Value.nil)
                        let a0 ← (pure (Value.kw "column"))
                        call r "valAt" [a0]))
                      do
                        let _ ← (pure Value.nil)
                        do
                          let mut op := (← (pure Value.nil))
                          do
                            let me ← (do
                              let a0 ← (pure form)
                              pure a0)
                            do
                              let c ← (do
                                let a0 ← (pure me)
                                let a1 ← (pure form)
                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                              let b ← Clj.asBool c
                              if b then
                                do
                                  let a0 ← (pure context)
                                  let a1 ← (pure me)
                                  let a2 ← (pure name)
                                  Compiler_analyze_3 call [a0, a1, a2]
                              else
                                do
                                  op := (← (do
                                    let a0 ← (pure form)
                                    Clj.firstV a0))
                                  do
                                    let c ← (do
                                      let a0 ← (pure op)
                                      let a1 ← (pure Value.nil)
                                      pure (Value.bool (Clj.identicalV a0 a1)))
                                    let b ← Clj.asBool c
                                    if b then
                                      Clj.externalV "Java throw at line None"
                                    else
                                      do
                                        let inline ← (pure Value.nil)
                                        do
                                          let c ← (do
                                            let a0 ← (pure inline)
                                            let a1 ← (pure Value.nil)
                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                          let b ← Clj.asBool c
                                          if b then
                                            do
                                              let iform ← (do
                                                let r ← (pure inline)
                                                let a0 ← (do
                                                  let a0 ← (pure form)
                                                  Clj.nextV a0)
                                                Clj.invokeValue r a0)
                                              do
                                                let c ← (do
                                                  let a0 ← (pure iform)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let a0 ← (pure context)
                                                    let a1 ← (do
                                                      let a0 ← (pure form)
                                                      let a1 ← (pure iform)
                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag")
                                                    Compiler_analyze_2 call [a0, a1]
                                                else
                                                  do
                                                    let mut p := Value.nil
                                                    do
                                                      let c ← (do
                                                        let r ← (pure op)
                                                        let a0 ← (pure (Value.sym "fn"))
                                                        Clj.equivV r a0)
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let a0 ← (pure context)
                                                          let a1 ← (pure form)
                                                          let a2 ← (pure name)
                                                          Clj.externalV "unmodeled static: clojure.lang.Compiler.FnExpr/parse"
                                                      else
                                                        do
                                                          p := (← (do
                                                            let a0 ← (pure op)
                                                            match a0 with
                                                              | .sym "quote" => ConstantExprParser_new call []
                                                              | .sym "do" => BodyExprParser_new call []
                                                              | _ => pure Value.nil))
                                                          let c ← (do
                                                            let a0 ← (pure p)
                                                            let a1 ← (pure Value.nil)
                                                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                          let b ← Clj.asBool c
                                                          if b then
                                                            do
                                                              let r ← (pure p)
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
                                              let mut p := Value.nil
                                              do
                                                let c ← (do
                                                  let r ← (pure op)
                                                  let a0 ← (pure (Value.sym "fn"))
                                                  Clj.equivV r a0)
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure form)
                                                    let a2 ← (pure name)
                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler.FnExpr/parse"
                                                else
                                                  do
                                                    p := (← (do
                                                      let a0 ← (pure op)
                                                      match a0 with
                                                        | .sym "quote" => ConstantExprParser_new call []
                                                        | .sym "do" => BodyExprParser_new call []
                                                        | _ => pure Value.nil))
                                                    let c ← (do
                                                      let a0 ← (pure p)
                                                      let a1 ← (pure Value.nil)
                                                      pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let r ← (pure p)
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
                      let _ ← (pure Value.nil)
                      do
                        let mut op := (← (pure Value.nil))
                        do
                          let me ← (do
                            let a0 ← (pure form)
                            pure a0)
                          do
                            let c ← (do
                              let a0 ← (pure me)
                              let a1 ← (pure form)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let b ← Clj.asBool c
                            if b then
                              do
                                let a0 ← (pure context)
                                let a1 ← (pure me)
                                let a2 ← (pure name)
                                Compiler_analyze_3 call [a0, a1, a2]
                            else
                              do
                                op := (← (do
                                  let a0 ← (pure form)
                                  Clj.firstV a0))
                                do
                                  let c ← (do
                                    let a0 ← (pure op)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                  let b ← Clj.asBool c
                                  if b then
                                    Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let inline ← (pure Value.nil)
                                      do
                                        let c ← (do
                                          let a0 ← (pure inline)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let b ← Clj.asBool c
                                        if b then
                                          do
                                            let iform ← (do
                                              let r ← (pure inline)
                                              let a0 ← (do
                                                let a0 ← (pure form)
                                                Clj.nextV a0)
                                              Clj.invokeValue r a0)
                                            do
                                              let c ← (do
                                                let a0 ← (pure iform)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (do
                                                    let a0 ← (pure form)
                                                    let a1 ← (pure iform)
                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag")
                                                  Compiler_analyze_2 call [a0, a1]
                                              else
                                                do
                                                  let mut p := Value.nil
                                                  do
                                                    let c ← (do
                                                      let r ← (pure op)
                                                      let a0 ← (pure (Value.sym "fn"))
                                                      Clj.equivV r a0)
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let a0 ← (pure context)
                                                        let a1 ← (pure form)
                                                        let a2 ← (pure name)
                                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.FnExpr/parse"
                                                    else
                                                      do
                                                        p := (← (do
                                                          let a0 ← (pure op)
                                                          match a0 with
                                                            | .sym "quote" => ConstantExprParser_new call []
                                                            | .sym "do" => BodyExprParser_new call []
                                                            | _ => pure Value.nil))
                                                        let c ← (do
                                                          let a0 ← (pure p)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            let r ← (pure p)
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
                                            let mut p := Value.nil
                                            do
                                              let c ← (do
                                                let r ← (pure op)
                                                let a0 ← (pure (Value.sym "fn"))
                                                Clj.equivV r a0)
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure form)
                                                  let a2 ← (pure name)
                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.FnExpr/parse"
                                              else
                                                do
                                                  p := (← (do
                                                    let a0 ← (pure op)
                                                    match a0 with
                                                      | .sym "quote" => ConstantExprParser_new call []
                                                      | .sym "do" => BodyExprParser_new call []
                                                      | _ => pure Value.nil))
                                                  let c ← (do
                                                    let a0 ← (pure p)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let r ← (pure p)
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
                let c ← ((do
                  let x ← (do
                  let a0 ← (pure Value.nil)
                  let a1 ← (pure Value.nil)
                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                  let p ← Clj.asBool x
                  if p then
                    (do
                      let y ← (do
                  let r ← (pure Value.nil)
                  let a0 ← (pure (Value.kw "column"))
                  Clj.containsV r a0)
                      let q ← Clj.asBool y
                      pure (Value.bool q))
                  else pure (Value.bool false)))
                let b ← Clj.asBool c
                if b then
                  do
                    column := (← (do
                      let r ← (pure Value.nil)
                      let a0 ← (pure (Value.kw "column"))
                      call r "valAt" [a0]))
                    do
                      let _ ← (pure Value.nil)
                      do
                        let mut op := (← (pure Value.nil))
                        do
                          let me ← (do
                            let a0 ← (pure form)
                            pure a0)
                          do
                            let c ← (do
                              let a0 ← (pure me)
                              let a1 ← (pure form)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let b ← Clj.asBool c
                            if b then
                              do
                                let a0 ← (pure context)
                                let a1 ← (pure me)
                                let a2 ← (pure name)
                                Compiler_analyze_3 call [a0, a1, a2]
                            else
                              do
                                op := (← (do
                                  let a0 ← (pure form)
                                  Clj.firstV a0))
                                do
                                  let c ← (do
                                    let a0 ← (pure op)
                                    let a1 ← (pure Value.nil)
                                    pure (Value.bool (Clj.identicalV a0 a1)))
                                  let b ← Clj.asBool c
                                  if b then
                                    Clj.externalV "Java throw at line None"
                                  else
                                    do
                                      let inline ← (pure Value.nil)
                                      do
                                        let c ← (do
                                          let a0 ← (pure inline)
                                          let a1 ← (pure Value.nil)
                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                        let b ← Clj.asBool c
                                        if b then
                                          do
                                            let iform ← (do
                                              let r ← (pure inline)
                                              let a0 ← (do
                                                let a0 ← (pure form)
                                                Clj.nextV a0)
                                              Clj.invokeValue r a0)
                                            do
                                              let c ← (do
                                                let a0 ← (pure iform)
                                                let a1 ← (pure Value.nil)
                                                pure (Value.bool ((!Clj.identicalV a0 a1))))
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (do
                                                    let a0 ← (pure form)
                                                    let a1 ← (pure iform)
                                                    Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag")
                                                  Compiler_analyze_2 call [a0, a1]
                                              else
                                                do
                                                  let mut p := Value.nil
                                                  do
                                                    let c ← (do
                                                      let r ← (pure op)
                                                      let a0 ← (pure (Value.sym "fn"))
                                                      Clj.equivV r a0)
                                                    let b ← Clj.asBool c
                                                    if b then
                                                      do
                                                        let a0 ← (pure context)
                                                        let a1 ← (pure form)
                                                        let a2 ← (pure name)
                                                        Clj.externalV "unmodeled static: clojure.lang.Compiler.FnExpr/parse"
                                                    else
                                                      do
                                                        p := (← (do
                                                          let a0 ← (pure op)
                                                          match a0 with
                                                            | .sym "quote" => ConstantExprParser_new call []
                                                            | .sym "do" => BodyExprParser_new call []
                                                            | _ => pure Value.nil))
                                                        let c ← (do
                                                          let a0 ← (pure p)
                                                          let a1 ← (pure Value.nil)
                                                          pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                        let b ← Clj.asBool c
                                                        if b then
                                                          do
                                                            let r ← (pure p)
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
                                            let mut p := Value.nil
                                            do
                                              let c ← (do
                                                let r ← (pure op)
                                                let a0 ← (pure (Value.sym "fn"))
                                                Clj.equivV r a0)
                                              let b ← Clj.asBool c
                                              if b then
                                                do
                                                  let a0 ← (pure context)
                                                  let a1 ← (pure form)
                                                  let a2 ← (pure name)
                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler.FnExpr/parse"
                                              else
                                                do
                                                  p := (← (do
                                                    let a0 ← (pure op)
                                                    match a0 with
                                                      | .sym "quote" => ConstantExprParser_new call []
                                                      | .sym "do" => BodyExprParser_new call []
                                                      | _ => pure Value.nil))
                                                  let c ← (do
                                                    let a0 ← (pure p)
                                                    let a1 ← (pure Value.nil)
                                                    pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let r ← (pure p)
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
                    let _ ← (pure Value.nil)
                    do
                      let mut op := (← (pure Value.nil))
                      do
                        let me ← (do
                          let a0 ← (pure form)
                          pure a0)
                        do
                          let c ← (do
                            let a0 ← (pure me)
                            let a1 ← (pure form)
                            pure (Value.bool ((!Clj.identicalV a0 a1))))
                          let b ← Clj.asBool c
                          if b then
                            do
                              let a0 ← (pure context)
                              let a1 ← (pure me)
                              let a2 ← (pure name)
                              Compiler_analyze_3 call [a0, a1, a2]
                          else
                            do
                              op := (← (do
                                let a0 ← (pure form)
                                Clj.firstV a0))
                              do
                                let c ← (do
                                  let a0 ← (pure op)
                                  let a1 ← (pure Value.nil)
                                  pure (Value.bool (Clj.identicalV a0 a1)))
                                let b ← Clj.asBool c
                                if b then
                                  Clj.externalV "Java throw at line None"
                                else
                                  do
                                    let inline ← (pure Value.nil)
                                    do
                                      let c ← (do
                                        let a0 ← (pure inline)
                                        let a1 ← (pure Value.nil)
                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                      let b ← Clj.asBool c
                                      if b then
                                        do
                                          let iform ← (do
                                            let r ← (pure inline)
                                            let a0 ← (do
                                              let a0 ← (pure form)
                                              Clj.nextV a0)
                                            Clj.invokeValue r a0)
                                          do
                                            let c ← (do
                                              let a0 ← (pure iform)
                                              let a1 ← (pure Value.nil)
                                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                let a0 ← (pure context)
                                                let a1 ← (do
                                                  let a0 ← (pure form)
                                                  let a1 ← (pure iform)
                                                  Clj.externalV "unmodeled static: clojure.lang.Compiler/preserveTag")
                                                Compiler_analyze_2 call [a0, a1]
                                            else
                                              do
                                                let mut p := Value.nil
                                                do
                                                  let c ← (do
                                                    let r ← (pure op)
                                                    let a0 ← (pure (Value.sym "fn"))
                                                    Clj.equivV r a0)
                                                  let b ← Clj.asBool c
                                                  if b then
                                                    do
                                                      let a0 ← (pure context)
                                                      let a1 ← (pure form)
                                                      let a2 ← (pure name)
                                                      Clj.externalV "unmodeled static: clojure.lang.Compiler.FnExpr/parse"
                                                  else
                                                    do
                                                      p := (← (do
                                                        let a0 ← (pure op)
                                                        match a0 with
                                                          | .sym "quote" => ConstantExprParser_new call []
                                                          | .sym "do" => BodyExprParser_new call []
                                                          | _ => pure Value.nil))
                                                      let c ← (do
                                                        let a0 ← (pure p)
                                                        let a1 ← (pure Value.nil)
                                                        pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                      let b ← Clj.asBool c
                                                      if b then
                                                        do
                                                          let r ← (pure p)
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
                                          let mut p := Value.nil
                                          do
                                            let c ← (do
                                              let r ← (pure op)
                                              let a0 ← (pure (Value.sym "fn"))
                                              Clj.equivV r a0)
                                            let b ← Clj.asBool c
                                            if b then
                                              do
                                                let a0 ← (pure context)
                                                let a1 ← (pure form)
                                                let a2 ← (pure name)
                                                Clj.externalV "unmodeled static: clojure.lang.Compiler.FnExpr/parse"
                                            else
                                              do
                                                p := (← (do
                                                  let a0 ← (pure op)
                                                  match a0 with
                                                    | .sym "quote" => ConstantExprParser_new call []
                                                    | .sym "do" => BodyExprParser_new call []
                                                    | _ => pure Value.nil))
                                                let c ← (do
                                                  let a0 ← (pure p)
                                                  let a1 ← (pure Value.nil)
                                                  pure (Value.bool ((!Clj.identicalV a0 a1))))
                                                let b ← Clj.asBool c
                                                if b then
                                                  do
                                                    let r ← (pure p)
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure form)
                                                    call r "parse" [a0, a1]
                                                else
                                                  do
                                                    let a0 ← (pure context)
                                                    let a1 ← (pure form)
                                                    InvokeExpr_parse call [a0, a1]
  partial def Compiler_analyze_2 (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 2 then
      .error (.arity "clojure.lang.Compiler/analyze" args.length)
    else
      let context := args.getD 0 Value.nil
      let form := args.getD 1 Value.nil
      do
        let a0 ← (pure context)
        let a1 ← (pure form)
        let a2 ← (pure Value.nil)
        Compiler_analyze_3 call [a0, a1, a2]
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
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
  | "clojure.lang.Compiler.KeywordExpr", "val" => some (KeywordExpr_val call recv args)
  | "clojure.lang.Compiler.LiteralExpr", "eval" => some (LiteralExpr_eval call recv args)
  | "clojure.lang.Compiler.NumberExpr", "val" => some (NumberExpr_val call recv args)
  | "clojure.lang.Compiler.ConstantExpr", "val" => some (ConstantExpr_val call recv args)
  | "clojure.lang.Compiler.ConstantExpr.Parser", "parse" => some (ConstantExprParser_parse call recv args)
  | "clojure.lang.Compiler.NilExpr", "val" => some (NilExpr_val call recv args)
  | "clojure.lang.Compiler.BooleanExpr", "val" => some (BooleanExpr_val call recv args)
  | "clojure.lang.Compiler.StringExpr", "val" => some (StringExpr_val call recv args)
  | "clojure.lang.Compiler.MetaExpr", "eval" => some (MetaExpr_eval call recv args)
  | "clojure.lang.Compiler.IfExpr", "eval" => some (IfExpr_eval call recv args)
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

end CompilerAnalyzeGen
