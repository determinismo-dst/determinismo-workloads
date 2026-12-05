import Clj.Rt

/-! A small evaluator for analyzed/raw Clojure forms, used as the runtime boundary for
functions and `let` until Compiler's bytecode emitter is translated. It evaluates the literal
forms, `quote`, `do`, `if`, `let*`/`loop*`, `fn*` and invocation, with an explicit lexical
environment. The analyzed `FnExpr` carries its source form; evaluating it produces a
`clj.lean.Fn` value that captures that form, and invocation interprets the form with arguments
bound in the environment. -/
namespace Clj

def envLookup (env : List (String × Value)) (name : String) : Option Value :=
  env.reverse.find? (fun (k, _) => k == name) |>.map Prod.snd

def envExtend (env : List (String × Value)) (name : String) (v : Value) : List (String × Value) :=
  env ++ [(name, v)]

mutual
  partial def evalForm (env : List (String × Value)) (form : Value) : Run Value := do
    match form with
    | .sym s =>
        match envLookup env s with
        | some v => pure v
        | none => .error (.external s!"unresolved symbol {s}")
    | .vec xs => do
        let ys ← xs.mapM (evalForm env)
        pure (.vec ys)
    | .mapv xs => do
        let ys ← xs.mapM (fun (k, v) => do
          let k' ← evalForm env k
          let v' ← evalForm env v
          pure (k', v'))
        pure (.mapv ys)
    | .setv xs => do
        let ys ← xs.mapM (evalForm env)
        pure (.setv ys)
    | .lst forms => evalList env forms
    | _ => pure form

  partial def evalBody (env : List (String × Value)) : List Value → Run Value
    | [] => pure .nil
    | [x] => evalForm env x
    | x :: xs => do
        let _ ← evalForm env x
        evalBody env xs

  partial def evalList (env : List (String × Value)) : List Value → Run Value
    | [] => pure (.lst [])
    | op :: args =>
        match op with
        | .sym "quote" => pure (args.headD .nil)
        | .sym "do" => evalBody env args
        | .sym "if" =>
            match args with
            | c :: t :: rest => do
                let cv ← evalForm env c
                if truthy cv then evalForm env t
                else evalBody env rest
            | _ => .error (.arity "if" args.length)
        | .sym "let*" | .sym "loop*" =>
            match args with
            | bindings :: body => evalLet env bindings body
            | _ => .error (.arity "let" args.length)
        | .sym "fn*" => evalFn env args
        | _ => do
            let f ← evalForm env op
            let argv ← args.mapM (evalForm env)
            applyAnalyzed f argv

  partial def evalLet (env : List (String × Value)) (bindings : Value) (body : List Value) : Run Value := do
    let bs ← seqList bindings
    let rec go (env : List (String × Value)) : List Value → Run Value
      | [] => evalBody env body
      | name :: init :: rest =>
          match name with
          | .sym s => do
              let v ← evalForm env init
              go (envExtend env s v) rest
          | _ => .error (.type "let binding name")
      | _ => .error (.type "let bindings")
    go env bs

  partial def evalFn (env : List (String × Value)) (args : List Value) : Run Value :=
    match args with
    | [] => .error (.arity "fn" 0)
    | a :: rest =>
        let (name, params, body) :=
          match a, rest with
          | .sym _, params :: body => (some a, params, body)
          | params, body => (none, params, body)
        pure (.jobj "clj.lean.Fn"
          [("name", name.getD .nil), ("params", params), ("body", .lst body),
           ("env", .vec (env.map (fun (k, v) => .vec [.str k, v])))])

  partial def applyAnalyzed (f : Value) (args : List Value) : Run Value := do
    match f with
    | .jobj "clj.lean.Fn" fs =>
        let params := (fs.find? (fun (n, _) => n == "params")).map (fun (_, v) => v) |>.getD (.vec [])
        let body := (fs.find? (fun (n, _) => n == "body")).map (fun (_, v) => v) |>.getD (.lst [])
        let envv := (fs.find? (fun (n, _) => n == "env")).map (fun (_, v) => v) |>.getD (.vec [])
        let ps ← seqList params
        if ps.length != args.length then
          .error (.arity "fn invocation" args.length)
        else do
          let env ← seqList envv
          let env := env.map (fun e => match e with
            | .vec [.str k, v] => (k, v)
            | _ => ("", .nil))
          let rec bind (env : List (String × Value)) : List Value → List Value → Run (List (String × Value))
            | [], [] => pure env
            | .sym s :: ps, v :: vs => bind (envExtend env s v) ps vs
            | _, _ => .error (.type "fn parameters")
          let env' ← bind env ps args
          let bodyForms ← seqList body
          evalBody env' bodyForms
    | _ =>
        match applyValue f args with
        | some r => r
        | none => .error (.external "apply on unmodeled function")
end

def fnFromSrc (src : Value) : Run Value := do
  let forms ← seqList src
  match forms with
  | _ :: rest => evalFn [] rest
  | [] => .error (.type "empty fn source")

def invokeAnalyzed (f : Value) (args : Value) : Run Value := do
  let xs ← seqList args
  applyAnalyzed f xs

end Clj
