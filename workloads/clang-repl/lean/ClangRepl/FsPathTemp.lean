import ClangRepl.Driver

/-!
# C50: a temporary `std::filesystem::path` misses libc++ path/string helpers

```
#include <filesystem>
std::filesystem::temp_directory_path().empty()
```

fails to materialize libc++ `path`/`string` helpers (`path::~path`, `__compressed_pair...first`,
string `__get_short_size`, ...), so the JIT reports missing symbols and no `(bool) false` is
printed. `file_size("/tmp/...")` with an implicit path temporary fails the same way.

A named path works:

```
std::filesystem::path p = std::filesystem::temp_directory_path();
p.empty()                     -> false
std::filesystem::path q("/tmp/x"); file_size(q) -> 5
```

Native clang++/libc++ returns false / 5. This is the C43/C44 temporary-helper family for
`std::filesystem::path`.
-/

namespace ClangRepl.FsPathTemp

/-- Where the filesystem path is used. -/
inductive Use where
  | tempPath
  | namedPath
  | fileSizeTemp
  | fileSizeNamed
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing
  deriving Repr, DecidableEq

/-- The result: temporary paths miss the helpers; named paths work (false = 0, size = 5). -/
def result : Use → Outcome
  | .tempPath => .missing
  | .namedPath => .value 0
  | .fileSizeTemp => .missing
  | .fileSizeNamed => .value 5

/-- A temporary `temp_directory_path()` misses the helpers. -/
theorem temp_path_missing : result .tempPath = .missing := rfl

/-- A named path works. -/
theorem named_path_ok : result .namedPath = .value 0 := rfl

/-- `file_size` with an implicit path temporary misses them. -/
theorem file_size_temp_missing : result .fileSizeTemp = .missing := rfl

/-- `file_size` on a named path works. -/
theorem file_size_named_ok : result .fileSizeNamed = .value 5 := rfl

/-- The driver hands the temporary path expression to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "std::filesystem::temp_directory_path().empty()".toList =
      .act (.parseAndExecute "std::filesystem::temp_directory_path().empty()".toList) := by
  decide

end ClangRepl.FsPathTemp
