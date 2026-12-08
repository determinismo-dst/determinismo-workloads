import Diff.Exec
import Diff.SimpAttr

/-! Calls through the dispatcher reach the generated function's body, with one less fuel. -/

namespace Diff.Sim
open Cpp Gen Diff

theorem run_0 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::CreatePayload(void *, size_t, size_t)» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::CreatePayload(void *, size_t, size_t)» (run ext n) n args) w := rfl

theorem run_1 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::getPayload()» (run ext n) n args) w := rfl

theorem run_2 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2» (run ext n) n args) w := rfl

theorem run_3 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayloadOffset()» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::getPayloadOffset()» (run ext n) n args) w := rfl

theorem run_4 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getFromPayload(void *)» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::getFromPayload(void *)» (run ext n) n args) w := rfl

theorem run_5 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Retain()» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::Retain()» (run ext n) n args) w := rfl

theorem run_6 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::Release()» (run ext n) n args) w := rfl

theorem run_7 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» (run ext n) n args) w := rfl

theorem run_8 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::ValueStorage(void *, size_t, size_t)» args) w = exec («Value.cpp:(anonymous namespace)::ValueStorage::ValueStorage(void *, size_t, size_t)» (run ext n) n args) w := rfl

theorem run_9 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::Value(const Value &)» args) w = exec («clang::Value::Value(const Value &)» (run ext n) n args) w := rfl

theorem run_10 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::Value(Value &&)» args) w = exec («clang::Value::Value(Value &&)» (run ext n) n args) w := rfl

theorem run_11 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::operator=(const Value &)» args) w = exec («clang::Value::operator=(const Value &)» (run ext n) n args) w := rfl

theorem run_12 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::operator=(Value &&)» args) w = exec («clang::Value::operator=(Value &&)» (run ext n) n args) w := rfl

theorem run_13 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::clear()» args) w = exec («clang::Value::clear()» (run ext n) n args) w := rfl

theorem run_14 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::~Value()» args) w = exec («clang::Value::~Value()» (run ext n) n args) w := rfl

theorem run_15 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::getPtr()» args) w = exec («clang::Value::getPtr()» (run ext n) n args) w := rfl

theorem run_16 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::isManuallyAlloc()» args) w = exec («clang::Value::isManuallyAlloc()» (run ext n) n args) w := rfl

theorem run_17 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::getKind()» args) w = exec («clang::Value::getKind()» (run ext n) n args) w := rfl

theorem run_18 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::setKind(Kind)» args) w = exec («clang::Value::setKind(Kind)» (run ext n) n args) w := rfl

theorem run_19 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«clang::Value::setPtr(void *)» args) w = exec («clang::Value::setPtr(void *)» (run ext n) n args) w := rfl

theorem run_20 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«std::exchange(const class clang::Interpreter *&, nullptr_t &&)» args) w = exec («std::exchange(const class clang::Interpreter *&, nullptr_t &&)» (run ext n) n args) w := rfl

theorem run_21 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«std::exchange(void *&, nullptr_t &&)» args) w = exec («std::exchange(void *&, nullptr_t &&)» (run ext n) n args) w := rfl

theorem run_22 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«std::exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)» args) w = exec («std::exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)» (run ext n) n args) w := rfl

theorem run_23 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«std::exchange(_Bool &, _Bool &&)» args) w = exec («std::exchange(_Bool &, _Bool &&)» (run ext n) n args) w := rfl

theorem run_24 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«std::__exchange(const class clang::Interpreter *&, nullptr_t &&)» args) w = exec («std::__exchange(const class clang::Interpreter *&, nullptr_t &&)» (run ext n) n args) w := rfl

theorem run_25 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«std::__exchange(void *&, nullptr_t &&)» args) w = exec («std::__exchange(void *&, nullptr_t &&)» (run ext n) n args) w := rfl

theorem run_26 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«std::__exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)» args) w = exec («std::__exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)» (run ext n) n args) w := rfl

theorem run_27 (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (args : List Val) (w : World) :
    exec (run ext (n + 1) Fn.«std::__exchange(_Bool &, _Bool &&)» args) w = exec («std::__exchange(_Bool &, _Bool &&)» (run ext n) n args) w := rfl

theorem run_ext (ext : (String → List Val → M Val) → String → List Val → M Val) (n : Nat) (name : String) (args : List Val) :
    run ext (n + 1) (Fn.ext name) args = ext (fun m a => run ext n (Fn.ofName m) a) name args := rfl

open Diff in
/-- The name of the `d`-th destructor the JIT compiled. -/
def jitName (d : Nat) : String := jitDtors.getD d "jit:dtor?"

theorem jitDtor_eq (d : Nat) : jitDtor d = .fn (jitName d) := rfl

set_option maxRecDepth 100000 in
theorem ofName_jit (d : Nat) (h : d < 10) : Fn.ofName (jitName d) = .ext (jitName d) := by
  match d, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl

set_option maxRecDepth 100000 in
theorem ext_jit (call : String → List Val → M Val) (d : Nat) (h : d < 10) (args : List Val) :
    ext call (jitName d) args = (do event "dtor" (.int d :: args); pure .unit) := by
  match d, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl


@[sx] theorem exec_run_jit (n : Nat) (d : Nat) (h : d < 10) (args : List Val) (w : World) :
    exec (run ext (n + 1) (Fn.ofName (jitName d)) args) w =
      (.ok .unit, { w with events := w.events.push { what := "dtor", args := .int d :: args } }) := by
  rw [ofName_jit d h]
  show exec (ext (fun m a => run ext n (Fn.ofName m) a) (jitName d) args) w = _
  rw [ext_jit _ d h]
  rfl

@[sx] theorem exec_run_memcmp (n : Nat) (a b : Val) (k : Int) (w : World) :
    exec (run ext (n + 1) (Fn.ext "memcmp") [a, b, .int k]) w = exec (do pure (Val.int (← memcmp a b k.toNat))) w := rfl

@[sx] theorem exec_run_memcpy (n : Nat) (a b : Val) (k : Int) (w : World) :
    exec (run ext (n + 1) (Fn.ext "memcpy") [a, b, .int k]) w = exec (do memcpy a b k.toNat; pure a) w := rfl

end Diff.Sim
