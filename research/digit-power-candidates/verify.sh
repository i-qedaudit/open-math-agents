#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root"/research/digit-power-candidates/*.lean "$work/"
cd "$root/.oma/formal-conjectures"
lake build 'FormalConjectures.OEIS.«113010»'
lake env bash -c '
  set -euo pipefail
  work=$1
  shift
  export LEAN_PATH="$work:$LEAN_PATH"
  for module; do
    lean -j2 -DautoImplicit=false --root="$work" -o "$work/$module.olean" "$work/$module.lean"
  done
' _ "$work" A113010Candidates A113010Intervals A113010Counting A113010Curvature \
  A113010Transfer A113010Digits A113010Audit
