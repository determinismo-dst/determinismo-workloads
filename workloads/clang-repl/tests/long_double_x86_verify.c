/* Verifies the C5 long-double formatFloating root on an x86_64 80-bit target.
 *
 * The branches mirror clang/lib/Interpreter/InterpreterValuePrinter.cpp:240-251:
 * integral values use "%.1f", extreme values use "%#.6g", and the normal long double branch
 * uses "%#.12Lg". Only the first two omit the L modifier; the caller then appends the type
 * suffix. Compile with `clang -arch x86_64` and run under Rosetta on arm64 macOS.
 */
#include <math.h>
#include <stdio.h>
#include <string.h>

static void formatFloating(long double v, char *out, size_t n) {
  if (isnan(v) || isinf(v))
    snprintf(out, n, "%g", v);
  else if (v == (long double)(long long)v)
    snprintf(out, n, "%.1f", v);
  else if (fabsl(v) < 1e-4L || fabsl(v) > 1e6L)
    snprintf(out, n, "%#.6g", v);
  else
    snprintf(out, n, "%#.12Lg", v);
  strncat(out, "L", n - strlen(out) - 1);
}

int main(void) {
  char one[64] = {0};
  char tau[64] = {0};

  formatFloating(1.0L, one, sizeof one);
  formatFloating(6.2831853L, tau, sizeof tau);

  printf("sizeof=%zu mant=%d one=%s tau=%s\n", sizeof(long double),
         __LDBL_MANT_DIG__, one, tau);
  return 0;
}
