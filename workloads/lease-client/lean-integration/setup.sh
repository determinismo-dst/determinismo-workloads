#!/usr/bin/env bash
# Build the joint Lean project: the lease-client Aeneas LockCore model,
# determinismo's Lean SDK and the Lean Elle replica, all at Lean 4.35.0.
#
#   LEASE_CLIENT=/path/to/lease-client ELLE_LEAN=/path/to/elle/lean ./setup.sh
#
# The determinismo SDK and the Elle source are vendored into the integration
# directory and their lean-toolchain is pinned to 4.35.0: the git dependency's
# own lean-toolchain is 4.36.0, and Lake would otherwise update the project.
set -euo pipefail

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
LEASE_CLIENT=${LEASE_CLIENT:-$HOME/dev/determinismo/lease-client}
ELLE_LEAN=${ELLE_LEAN:-$HOME/dev/determinismo/determinismo-workloads/workloads/elle/lean}
DETERMINISMO_REPO=${DETERMINISMO_REPO:-$HOME/dev/determinismo}
DETERMINISMO_REV=b8f9cc91cdf838295ae32348e78bcf8c8cc77238

test -d "$LEASE_CLIENT/verification/aeneas" || {
  echo "no lease-client checkout at $LEASE_CLIENT (set LEASE_CLIENT)" >&2
  exit 1
}
test -d "$ELLE_LEAN" || {
  echo "no Elle Lean project at $ELLE_LEAN (set ELLE_LEAN)" >&2
  exit 1
}
test -d "$DETERMINISMO_REPO/.git" || {
  echo "no determinismo checkout at $DETERMINISMO_REPO (set DETERMINISMO_REPO)" >&2
  exit 1
}

git -C "$DETERMINISMO_REPO" cat-file -e "$DETERMINISMO_REV^{commit}" 2>/dev/null || {
  echo "the determinismo checkout has no $DETERMINISMO_REV" >&2
  exit 1
}

DEST="$LEASE_CLIENT/verification/integration"
mkdir -p "$DEST"
cp "$HERE/lakefile.toml" "$HERE/lean-toolchain" "$HERE/LeaseClientIntegration.lean" "$DEST/"
rm -rf "$DEST/elle" "$DEST/determinismo"
rm -f "$DEST/lake-manifest.json" "$DEST/elle/lake-manifest.json"

# determinismo b8f9cc9, sdk/lean, pinned to the Aeneas/Veil Lean.
mkdir -p "$DEST/determinismo"
git -C "$DETERMINISMO_REPO" archive "$DETERMINISMO_REV" sdk/lean \
  | tar -x -C "$DEST/determinismo" --strip-components=2
printf 'leanprover/lean4:v4.35.0\n' > "$DEST/determinismo/lean-toolchain"

# This repository's Elle source, without its build and test artifacts.
mkdir -p "$DEST/elle"
rsync -a --exclude .lake --exclude results --exclude runner --exclude evidence \
  "$ELLE_LEAN"/ "$DEST/elle/"
printf 'leanprover/lean4:v4.35.0\n' > "$DEST/elle/lean-toolchain"

# The Elle copy's determinismo requirement points at the vendored copy.
python3 - "$DEST" <<'PY'
import sys
from pathlib import Path
dest = Path(sys.argv[1])
p = dest / "elle/lakefile.toml"
s = p.read_text()
start = s.index('[[require]]\nname = "determinismo"')
end = s.index("\n\n", start)
p.write_text(s[:start] + '[[require]]\nname = "determinismo"\npath = "../determinismo"' + s[end:])
for manifest in (dest / "elle/lake-manifest.json", dest / "lake-manifest.json"):
    manifest.unlink(missing_ok=True)
PY

cd "$DEST"
PATH="$HOME/.elan/bin:$PATH" lake build
