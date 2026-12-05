import ClangRepl.Session

/-!
# Runtime behaviors found on the real binary

Small models for the real findings C18-C22:

* **C18**: values are written through `llvm::outs()` immediately, while user `printf` writes to
  libc stdout, which is block-buffered when stdout is a pipe. `Pipe` models the two buffers and
  the exit flush.
* **C19**: a top-level `throw` with no handler escapes `ParseAndExecute` and reaches
  `std::terminate`; `TopResult` models caught vs uncaught.
* **C20**: `Undo` drops the PTU but not the global destructor registration; `Life` models the
  registry and shows the dangling destructor.
* **C21**: a valid `thread_local` cannot be materialized (`___emutls_get_address`).
* **C22**: an `atexit` handler registered by the undone PTU stays in libc's table and is called
  at process exit; the crash does not depend on the handler body.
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

/-! ## C22: a stale `atexit` registration in the JIT's deinit list -/

/-- What sits at the registered handler's address when the interpreter tears down.

`handler` is the original (possibly trivial) body still mapped: teardown is harmless.
`valuePrinter` is the next PTU's `__stmts__` wrapper, which calls
`__clang_Interpreter_SetValueNoAlloc` and crashes in `Value::Value` on the half-destroyed
interpreter. `unmapped` would jump into a hole. -/
inductive HandlerCode where
  | handler
  | valuePrinter
  | unmapped
  deriving Repr, DecidableEq

inductive Teardown where
  | ok
  | crashInValue
  | crashJump
  deriving Repr, DecidableEq

/-- The interpreter's deinit list: one entry per `atexit` registration. The handler body is
abstracted away; the observed crash is decided by what later occupies its address. -/
structure Atexit where
  regs : List HandlerCode := []
  deriving Repr, DecidableEq

/-- `atexit(f)` adds the address of `f` to the module's deinit list. -/
def Atexit.register (a : Atexit) : Atexit :=
  { a with regs := .handler :: a.regs }

/-- `Interpreter::Undo` removes the PTU but not its `atexit` entry. (The old code stays mapped
until teardown, so undo alone is harmless.) -/
def Atexit.undo (a : Atexit) : Atexit := a

/-- The next PTU reuses the freed code address. With no user function there, the address holds
the PTU's value-printing `__stmts__` wrapper. -/
def Atexit.reuseWithValuePrinter (a : Atexit) : Atexit :=
  { a with regs := a.regs.map fun c => if c = .handler then .valuePrinter else c }

/-- Teardown runs the deinit list. A stale entry that now holds the value-printing wrapper
calls back into the dying interpreter. -/
def Atexit.teardown (a : Atexit) : Teardown :=
  if a.regs.contains .valuePrinter then .crashInValue
  else if a.regs.contains .unmapped then .crashJump
  else .ok

/-- `Undo` leaves the registration in place. -/
theorem c22_registration_survives_undo (a : Atexit) :
    a.undo.regs = a.regs := rfl

/-- The exact repro: one PTU defines `f` and calls `atexit(f)`; `%undo` removes that PTU, and a
later value PTU reuses the address with its `__stmts__` wrapper. Teardown crashes in
`Value::Value` under `Interpreter::~Interpreter`. -/
theorem c22_repro :
    (({} : Atexit).register.undo.reuseWithValuePrinter).teardown = .crashInValue := by
  decide

/-- The first control: after `%undo` alone, no later PTU reuses the address, so teardown is
harmless (the real binary exits 0). -/
theorem c22_undo_alone_ok :
    (({} : Atexit).register.undo).teardown = .ok := by
  decide

/-- The second control: without an `atexit` registration, a later value PTU cannot hurt
teardown (the real binary exits 0). -/
theorem c22_no_registration_ok :
    ({} : Atexit).reuseWithValuePrinter.teardown = .ok := by
  decide

/-- A reused *user* function (not the value wrapper) is harmless: the address is reused by
`g`, teardown runs `g` and exits 0. -/
theorem c22_reuse_user_code_ok (a : Atexit) (h : a.regs = [.handler]) :
    a.teardown = .ok := by
  simp [Atexit.teardown, h]

/-! ## C23: `Undo` reuses a PTU's code under a thread the JIT started -/

/-- Which function sits at the address a thread is executing. -/
inductive LiveCode where
  | spin
  | g
  deriving Repr, DecidableEq

/-- A JIT-started thread, the address of its spinning function and the address of the slot its
program counter is at. `Undo` removes the PTU but the thread keeps running; the next PTU can reuse
the address for a different function. -/
structure JitThread where
  running : Bool := false
  spinAddr : Nat := 7
  slotAddr : Nat := 7
  code : LiveCode := .spin
  deriving Repr, DecidableEq

/-- The real repro: `spin` starts a detached pthread and spins. -/
def JitThread.start : JitThread :=
  { running := true, spinAddr := 7, slotAddr := 7, code := .spin }

/-- `%undo` removes the PTU; the detached thread is still running (and the old code is still
mapped until the next PTU reuses the address). -/
def JitThread.undo (t : JitThread) : JitThread := t

/-- The next PTU places `g` at the spinning thread's address. -/
def JitThread.reuse (t : JitThread) : JitThread := { t with code := .g }

/-- The function the thread executes on its next step. -/
def JitThread.next (t : JitThread) : Option LiveCode :=
  if t.running then some t.code else none

/-- The detached thread survives `undo` and keeps executing `spin`. -/
theorem c23_thread_survives_undo : JitThread.start.undo.next = some .spin := rfl

/-- The new PTU's `g` is at exactly the spinning thread's address. -/
theorem c23_same_address : JitThread.start.undo.reuse.slotAddr = JitThread.start.spinAddr := rfl

/-- After reuse the running thread executes the new PTU's `g`, not its own `spin`. -/
theorem c23_reuse_swaps_running_code : JitThread.start.undo.reuse.next = some .g := rfl

/-! ## C24: a surviving global function pointer across `undo` -/

/-- What is at the address a user-held function pointer points to. -/
inductive FnCode where
  | oldFunction (n : Nat)
  | newCode (n : Nat)
  | unmapped
  deriving Repr, DecidableEq

/-- A global `void*` holding a function address. `undo` removes the defining PTU but does not
change the pointer; a later PTU can place different code at that address. -/
structure FnPtr where
  code : FnCode := .oldFunction 42
  deriving Repr, DecidableEq

def FnPtr.undo (p : FnPtr) : FnPtr := p

def FnPtr.reuse (p : FnPtr) (c : FnCode) : FnPtr := { p with code := c }

def FnPtr.call (p : FnPtr) : FnCode := p.code

/-- Immediately after `undo` the old code is still mapped and the call still returns 42. -/
theorem c24_undo_keeps_code :
    (FnPtr.undo {}).call = .oldFunction 42 := rfl

/-- A later PTU that reuses the address silently runs the new code. -/
theorem c24_reuse_garbage :
    ((FnPtr.undo {}).reuse (.newCode 788867344)).call = .newCode 788867344 := rfl

/-- If the reused code is not call-compatible, the call crashes. -/
theorem c24_reuse_crash :
    ((FnPtr.undo {}).reuse .unmapped).call = .unmapped := rfl

/-! ## C27: `exit()` from a PTU skips the JIT's atexit list

LLJIT interposes `atexit` and `__cxa_atexit` with hidden JIT definitions
(`LLJIT.cpp` 190-200). They register into a per-JITDylib list, which `__lljit_run_atexits`
runs when the JITDylib is destroyed (i.e. when the `Interpreter` is destroyed by `%quit` or
EOF). A libc `exit()` called from JIT code does not see that list and never reaches the
`Interpreter` destructor, so the handlers never run. Native `exit()` runs them. -/

/-- Commands that affect the JIT's atexit list. -/
inductive ExitCmd where
  /-- `atexit(f)` or a static/global destructor: registered in the JITDylib's list. -/
  | atexit (name : String)
  /-- `%quit`/EOF: destroys the `Interpreter`, which runs the JITDylib's atexit list. -/
  | quitRepl
  /-- A libc `exit()` call from JIT code: it bypasses the JIT teardown. -/
  | exitFromJit
  deriving Repr, DecidableEq

/-- `pending` are JIT-registered handlers (newest first); `printed` are the ones already run. -/
structure ExitState where
  pending : List String := []
  printed : List String := []
  deriving Repr, DecidableEq

def ExitState.step : ExitState → ExitCmd → ExitState
  | s, .atexit name => { s with pending := name :: s.pending }
  | s, .quitRepl => { s with pending := [], printed := s.printed ++ s.pending }
  | s, .exitFromJit => s

def ExitState.run : ExitState → List ExitCmd → ExitState
  | s, [] => s
  | s, c :: cs => (s.step c).run cs

/-- Normal teardown runs the handler. -/
theorem c27_quit_runs_atexit :
    (ExitState.run {} [.atexit "F", .quitRepl]).printed = ["F"] := rfl

/-- `exit()` from JIT code runs nothing. -/
theorem c27_exit_skips_atexit :
    (ExitState.run {} [.atexit "F", .exitFromJit]).printed = [] := rfl

/-- The same holds for a static local destructor, registered the same way. -/
theorem c27_exit_skips_static_dtor :
    (ExitState.run {} [.atexit "D", .exitFromJit]).printed = [] := rfl

/-- Hence the two termination paths differ observably. -/
theorem c27_exit_differs_from_quit :
    (ExitState.run {} [.atexit "F", .exitFromJit]).printed ≠
      (ExitState.run {} [.atexit "F", .quitRepl]).printed := by
  decide

/-- `exit()` leaves the JIT handlers pending forever (the process is gone). -/
theorem c27_exit_leaves_pending (s : ExitState) (h : s.pending ≠ []) :
    (s.step .exitFromJit).pending ≠ [] := by
  simpa [ExitState.step] using h

end ClangRepl.RuntimeProps
