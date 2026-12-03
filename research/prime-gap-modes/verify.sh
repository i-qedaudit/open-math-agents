#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root/reductions/OeisA182126.conjecture1.R1.lean" "$work/A182126Native.lean"
cp "$root"/research/prime-gap-modes/*.lean "$work/"
cd "$root/.oma/formal-conjectures"
lake build 'FormalConjectures.OEIS.«182126»'
lake env bash -c '
  set -euo pipefail
  work=$1
  shift
  export LEAN_PATH="$work:$LEAN_PATH"
  for module; do
    lean -j2 -DautoImplicit=false --root="$work" -o "$work/$module.olean" "$work/$module.lean"
  done
' _ "$work" A182126Native A182126Wraps A182126Histogram A182126Score120 \
  A182126Checkpoints A182126Density A182126Audit
