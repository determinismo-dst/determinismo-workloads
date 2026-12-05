#!/bin/sh
# Build java2lean's front end (javac AST -> JSON).
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$here/classes"
javac -d "$here/classes" "$here/JavaIr.java"
