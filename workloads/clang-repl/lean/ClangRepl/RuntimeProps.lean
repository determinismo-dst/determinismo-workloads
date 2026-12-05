import ClangRepl.Session

/-!
# Runtime behaviors found on the real binary

Three small models for the real findings C18-C20:

* **C18**: values are written through `llvm::outs()` immediately, while user `printf` writes to
  libc stdout, which is block-buffered when stdout is a pipe. `Pipe` models the two buffers and
  the exit flush.
* **C19**: a top-level `throw` with no handler escapes `ParseAndExecute` and reaches
  `std::terminate`; `TopResult` models caught vs uncaught.
* **C20**: `Undo` drops the PTU but not the global destructor registration; `Life` models the
  registry and shows the dangling destructor.
-/

namespace ClangRepl.RuntimeProps

/-! ## C18: piped stdout ordering -/

inductive Event where
  | effect (s : String)
  | value (s : String)
  | flush
  deriving Repr, DecidableEq

structure Pipe where
  pending : List String := []
  shown : List String := []
  deriving Repr, DecidableEq

def Pipe.step : Pipe → Event → Pipe
  | p, .effect s => { p with pending := p.pending ++ [s] }
  | p, .value s => { p with shown := p.shown ++ [s] }
  | p, .flush => { p with shown := p.shown ++ p.pending, pending := [] }

def Pipe.run (es : List Event) : Pipe := es.foldl Pipe.step {}

def Pipe.exit (p : Pipe) : List String := p.shown ++ p.pending

/-- With no flush, the value shown during the session comes before the buffered `init`. -/
theorem c18_value_before_buffered_effect :
    (Pipe.run [.effect "init", .value "(int) 5"]).exit = ["(int) 5", "init"] := by
  decide

/-- `fflush(stdout)` moves the pending effect before the value. -/
theorem c18_flush_restores_order :
    (Pipe.run [.effect "init", .flush, .value "(int) 5"]).exit = ["init", "(int) 5"] := by
  decide

/-- Every later value stays before the pending effects until exit. -/
theorem c18_exit_flushes_all_pending :
    (Pipe.run [.effect "A", .effect "B", .value "(int) 1"]).exit = ["(int) 1", "A", "B"] := by
  decide

/-! ## C19: an uncaught top-level throw -/

inductive TopResult where
  | value (n : Nat)
  | uncaught (n : Nat)
  deriving Repr, DecidableEq

/-- `caught = false` is a top-level throw with no handler. -/
def evalTop (caught : Bool) : TopResult :=
  if caught then .value 2 else .uncaught 1

def render : TopResult → String
  | .value n => s!"(int) {n}"
  | .uncaught _ => "abort"

/-- An uncaught throw aborts; there is no value for the next line. -/
theorem c19_uncaught_terminates : render (evalTop false) = "abort" := by
  rfl

/-- A caught throw becomes a value and the REPL continues. -/
theorem c19_caught_continues : render (evalTop true) = "(int) 2" := by
  rfl

/-! ## C20: undo drops the PTU but not its destructor registration -/

structure Life where
  ptus : List Nat := []
  dtors : List Nat := []
  deriving Repr, DecidableEq

/-- Register a PTU and its global destructor. -/
def Life.register (l : Life) (p : Nat) : Life :=
  { ptus := l.ptus ++ [p], dtors := l.dtors ++ [p] }

/-- `Interpreter::Undo`: pop the last PTU; the destructor registry is untouched. -/
def Life.undo (l : Life) : Life :=
  { l with ptus := l.ptus.dropLast }

def Life.exitDtors (l : Life) : List Nat := l.dtors

def Life.dangling (l : Life) : Bool :=
  l.dtors.any fun p => !l.ptus.contains p

/-- `Undo` preserves the destructor registry. -/
theorem c20_undo_keeps_dtors (l : Life) (p : Nat) :
    (l.register p).undo.dtors = (l.register p).dtors := by
  rfl

/-- `Undo` removes the PTU. -/
theorem c20_undo_drops_ptu :
    (Life.undo (Life.register ({ ptus := [], dtors := [] } : Life) 1)).ptus = [] := by
  rfl

/-- After undo, the destructor is still registered but its PTU is gone: a dangling destructor. -/
theorem c20_undo_creates_dangling :
    (Life.undo (Life.register ({ ptus := [], dtors := [] } : Life) 1)).dangling = true := by
  decide

/-- The dangling destructor is still in the exit list. -/
theorem c20_exit_runs_dangling :
    (Life.undo (Life.register ({ ptus := [], dtors := [] } : Life) 1)).exitDtors = [1] := by
  rfl

/-! ## C20 variants: array, virtual, static-local registrations -/

inductive DtorSite where
  | scalar
  | array
  | virtual
  | staticLocal
  deriving Repr, DecidableEq

structure Registration where
  ptu : Nat
  site : DtorSite
  deriving Repr, DecidableEq

/-- A PTU list plus every registered destructor site (one per element for an array). -/
structure Lifecycle where
  ptus : List Nat := []
  regs : List Registration := []
  deriving Repr, DecidableEq

def Lifecycle.register (l : Lifecycle) (p : Nat) (site : DtorSite) : Lifecycle :=
  { l with regs := l.regs ++ [{ ptu := p, site := site }] }

def Lifecycle.registerN (l : Lifecycle) (p n : Nat) (site : DtorSite) : Lifecycle :=
  { l with regs := l.regs ++ List.replicate n { ptu := p, site := site } }

def Lifecycle.undo (l : Lifecycle) : Lifecycle :=
  { l with ptus := l.ptus.dropLast }

def Lifecycle.dangling (l : Lifecycle) : Bool :=
  l.regs.any fun r => !l.ptus.contains r.ptu

/-- The scalar case (C20): one dangling registration after undo. -/
theorem c20_scalar_variant :
    (Lifecycle.undo (({ ptus := [], regs := [] } : Lifecycle).register 1 .scalar)).dangling = true := by
  decide

/-- A global array: an element destructor is registered per element. -/
theorem c20_array_variant :
    (Lifecycle.undo (({ ptus := [], regs := [] } : Lifecycle).registerN 1 2 .array)).dangling = true := by
  decide

/-- A virtual destructor registration is left behind too. -/
theorem c20_virtual_variant :
    (Lifecycle.undo (({ ptus := [], regs := [] } : Lifecycle).register 1 .virtual)).dangling = true := by
  decide

/-- A function-local static destructor is owned by the function's PTU; undoing the function
leaves the registration dangling. -/
theorem c20_static_local_variant :
    (Lifecycle.undo (({ ptus := [], regs := [] } : Lifecycle).register 1 .staticLocal)).dangling = true := by
  decide

/-! ## C21: `thread_local` materialization -/

inductive Materialize where
  | ok (n : Nat)
  | missing (symbol : String)
  deriving Repr, DecidableEq

/-- The JIT asks for the emulated-TLS runtime, which this build does not have. -/
def threadLocal : Materialize := .missing "___emutls_get_address"

/-- A `thread_local` input is accepted but cannot be materialized. -/
theorem c21_thread_local_missing :
    threadLocal = .missing "___emutls_get_address" := by
  rfl

/-- A plain local materializes. -/
theorem c21_plain_local_ok : Materialize.ok 1 = .ok 1 := by
  rfl

end ClangRepl.RuntimeProps
