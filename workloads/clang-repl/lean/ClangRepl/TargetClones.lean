import ClangRepl.Driver

/-!
# C40: a `target_clones` feature clone is re-emitted in a later PTU

`target_clones` generates a default clone, a feature clone, an ifunc resolver, and the
dispatch machinery. Native clang/ld accepts

```
__attribute__((target_clones("+crc"))) int f(){ return 7; }
```

(with a warning that the feature string is unsupported) and the native control runs;
`nm` shows `_f._Mcrc`, `_f.default`, `_f.ifunc`, `_f.resolver`.

clang-repl's definition-only PTU works, but the PTU that calls `f()` re-emits the feature clone.
The JIT then rejects it:

```
error: In incr_module_2, duplicate definition of symbol '__Z1fv._Mcrc'
```

`f()` never returns 7. A single `default` clone and a plain function work.
-/

namespace ClangRepl.TargetClones

/-- A `target_clones` configuration. -/
inductive Attrib where
  | plain
  | default
  | feature (name : String)
  deriving Repr, DecidableEq

/-- The mangled clone symbols: `__Z1fv.default`, and `__Z1fv._Mcrc` for `+crc`. -/
def symbols : Attrib → List String
  | .plain => []
  | .default => ["__Z1fv.default"]
  | .feature n => ["__Z1fv._M" ++ n, "__Z1fv.default"]

/-- The REPL emits a feature clone again in the PTU that calls it. The default clone and a
plain function are emitted once. -/
def ptus : Attrib → List (List String)
  | .plain => [[], []]
  | .default => [symbols .default]
  | .feature n => [symbols (.feature n), symbols (.feature n)]

def dupError (s : String) : String :=
  "duplicate definition of symbol '" ++ s ++ "'"

def insertSymbol (syms : List String) (s : String) : Except String (List String) :=
  if s ∈ syms then .error (dupError s) else .ok (s :: syms)

def insertAll (syms : List String) : List String → Except String (List String)
  | [] => .ok syms
  | s :: rest =>
    match insertSymbol syms s with
    | .error e => .error e
    | .ok syms' => insertAll syms' rest

def runPtus (syms : List String) : List (List String) → Except String (List String)
  | [] => .ok syms
  | defs :: rest =>
    match insertAll syms defs with
    | .error e => .error e
    | .ok syms' => runPtus syms' rest

/-- A `+crc` feature clone is emitted twice, so the JIT rejects `__Z1fv._Mcrc`. -/
theorem feature_clone_duplicate :
    runPtus [] (ptus (.feature "crc")) =
      .error (dupError "__Z1fv._Mcrc") := rfl

/-- A single default clone is emitted once and works. -/
theorem default_clone_ok :
    runPtus [] (ptus .default) = .ok ["__Z1fv.default"] := rfl

/-- Multiple plain PTUs define no clone and are fine. -/
theorem plain_ok : runPtus [] (ptus .plain) = .ok [] := rfl

/-- The feature clone is emitted in both the defining and the calling PTU. -/
theorem feature_clone_reemitted : (ptus (.feature "crc")).length = 2 := rfl

/-- The driver hands `f()` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "f()".toList = .act (.parseAndExecute "f()".toList) := by
  decide

end ClangRepl.TargetClones
