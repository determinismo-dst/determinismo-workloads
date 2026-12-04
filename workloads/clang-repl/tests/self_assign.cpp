// The replica's ClangRepl.Value.self_copy_assign_uaf as a test of the clangInterpreter library.
//
// ClangRepl.rst: "In case of objects, the ``Value`` class provides reference-counted memory
// management", and its library example captures a result with
// `Interp.ParseAndExecute("getGlobal()", &V)`. A C++ class must survive `v = v`.
//
// The value holds an object (`T{1}`, a class with a destructor), so it owns a reference-counted
// storage alone (count 1). `operator=(const Value &)` (Value.cpp 186-200) releases its own storage
// first, which frees it and runs `~T`, then retains the same, freed storage.
//
// Documented result: `~T` runs once, when the value goes, and no memory error.
// Run under valgrind: a prediction holds when valgrind reports an invalid read or write in
// ValueStorage::Retain or Release, or `~T` runs before "-- end".
//
// Control (`SELF_ASSIGN=0`): a second value copies the first and is assigned to it; no error.

#include "clang/Frontend/CompilerInstance.h"
#include "clang/Interpreter/Interpreter.h"
#include "clang/Interpreter/Value.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/TargetSelect.h"

#include <cstdio>
#include <cstdlib>

int main() {
  llvm::InitializeNativeTarget();
  llvm::InitializeNativeTargetAsmPrinter();

  clang::IncrementalCompilerBuilder CB;
  auto CI = llvm::cantFail(CB.CreateCpp());
  auto Interp = llvm::cantFail(clang::Interpreter::create(std::move(CI)));

  llvm::cantFail(Interp->ParseAndExecute("extern \"C\" int printf(const char *, ...);"));
  llvm::cantFail(Interp->ParseAndExecute(
      "struct T { int x; ~T() { printf(\"~T %d\\n\", x); } };"));

  bool Self = !getenv("SELF_ASSIGN") || getenv("SELF_ASSIGN")[0] != '0';
  {
    clang::Value V;
    llvm::cantFail(Interp->ParseAndExecute("T{1}", &V));
    std::printf("captured, valid=%d\n", (int)V.isValid());
    std::fflush(stdout);
    if (Self) {
      clang::Value &Alias = V;
      V = Alias; // a self copy-assignment
    } else {
      clang::Value W = V;
      V = W;
    }
    std::printf("-- end\n");
    std::fflush(stdout);
  }
  std::printf("-- value gone\n");
  return 0;
}
