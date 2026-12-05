// A reduced, separately translated copy of clang-repl's driver loop
// (clang/tools/clang-repl/ClangRepl.cpp 375-423). The line editor and the interpreter are
// external; everything between them — trim, backslash continuation, the % commands, and the
// ParseAndExecute call — is the same control flow, on char buffers instead of std::string.
//
// It exists so the driver's action sequence can be proved by the kernel without reducing the
// whole translated main (whose term is far too large). Diff/Reduced.lean proves the three
// documented behaviors about this translation; Diff/Driver.lean still runs the full main as a
// cross-check.

extern "C" int rd_readline(char *out, int cap);
extern "C" void rd_log(const char *s);

static int rd_len(const char *s) {
  int n = 0;
  while (s[n] != 0)
    n++;
  return n;
}

static int rd_space(char c) {
  return c == ' ' || c == '\t' || c == '\n' || c == '\v' || c == '\f' || c == '\r';
}

static int rd_eq(const char *a, int an, const char *b) {
  int bn = rd_len(b);
  if (an != bn)
    return 0;
  for (int i = 0; i < an; i++)
    if (a[i] != b[i])
      return 0;
  return 1;
}

static int rd_starts(const char *a, int an, const char *b) {
  int bn = rd_len(b);
  if (an < bn)
    return 0;
  for (int i = 0; i < bn; i++)
    if (a[i] != b[i])
      return 0;
  return 1;
}

static void rd_append(char *dst, int &len, const char *src, int n) {
  for (int i = 0; i < n; i++)
    dst[len + i] = src[i];
  len += n;
  dst[len] = 0;
}

// One line of the loop: 0 means %quit, 1 means continue.
static int rd_step(char *Input, int &InputLen, const char *line) {
  int n = rd_len(line);
  int b = 0;
  while (b < n && rd_space(line[b]))
    b++;
  int e = n;
  while (e > b && rd_space(line[e - 1]))
    e--;
  const char *L = line + b;
  int LL = e - b;

  if (LL > 0 && L[LL - 1] == '\\') {
    rd_append(Input, InputLen, L, LL - 1);
    if (LL > 0 && L[0] == '#')
      rd_append(Input, InputLen, "\n", 1);
    return 1;
  }

  rd_append(Input, InputLen, L, LL);

  if (rd_eq(Input, InputLen, "%quit"))
    return 0;
  if (rd_eq(Input, InputLen, "%undo")) {
    rd_log("undo");
  } else if (rd_eq(Input, InputLen, "%help")) {
    rd_log("help");
  } else if (rd_eq(Input, InputLen, "%lib")) {
    rd_log("lib-noarg");
  } else if (rd_starts(Input, InputLen, "%lib ")) {
    rd_log("lib");
  } else if (InputLen > 0 && Input[0] == '%') {
    rd_log("bad");
  } else {
    char msg[640];
    int ml = 0;
    rd_append(msg, ml, "run:", 4);
    rd_append(msg, ml, Input, InputLen);
    rd_log(msg);
  }
  InputLen = 0;
  return 1;
}

int main() {
  char Input[512];
  Input[0] = 0;
  int InputLen = 0;
  char line[512];
  while (rd_readline(line, 512)) {
    if (rd_step(Input, InputLen, line) == 0)
      break;
  }
  return 0;
}
