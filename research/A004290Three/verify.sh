#!/usr/bin/env bash
# Run in the pinned formal-conjectures checkout with its Mathlib cache.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
project=$(pwd -P)
revision=9097e2f90e66d2f6244209cb1c07f7120d17ec53
upstream=FormalConjectures/OEIS/4290.lean
[[ $(git rev-parse HEAD) == "$revision" ]]
git show "$revision:$upstream" | cmp - "$upstream"
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
mkdir -p "$build_dir/FormalConjectures/OEIS"
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" "$project" "$upstream" <<'BUILD'
src=$1
build=$2
project=$3
upstream=$4
export LEAN_PATH="$build:$LEAN_PATH"
# The catalogue statement carries the upstream conjecture as a placeholder.
# The axiom output below checks every new theorem independently of that declaration.
lean -j 2 -R "$project" -o "$build/FormalConjectures/OEIS/4290.olean" "$upstream" > "$build/upstream.log" || { cat "$build/upstream.log" >&2; exit 1; }
for module in DecimalColumns DecimalCarry DecimalThree A004290Three A004290Record; do
  cp "$src/$module.lean" "$build/$module.lean"
  lean -j 2 -DwarningAsError=true -R "$build" -o "$build/$module.olean" "$build/$module.lean"
done
cat > "$build/Audit.lean" <<'AUDIT'
import A004290Record

/-! Axiom audit for the five modules in this result. -/

#print axioms DecimalColumns.word_of_binary
#print axioms DecimalColumns.binary_of_word
#print axioms DecimalColumns.small_digit
#print axioms DecimalColumns.combine
#print axioms DecimalColumns.split
#print axioms DecimalColumns.of_rows
#print axioms DecimalColumns.represent
#print axioms DecimalColumns.row_word
#print axioms DecimalColumns.value_binary
#print axioms DecimalCarry.permits_cons
#print axioms DecimalCarry.closed
#print axioms DecimalCarry.terminal
#print axioms DecimalCarry.initial
#print axioms DecimalCarry.decode
#print axioms DecimalCarry.folded_rows
#print axioms DecimalThree.nine_rep
#print axioms DecimalThree.row_bound
#print axioms DecimalThree.pure_eq
#print axioms DecimalThree.row_replicate
#print axioms DecimalThree.candidate
#print axioms DecimalThree.factor
#print axioms DecimalThree.fold_dvd
#print axioms DecimalThree.quotient_bounds
#print axioms DecimalThree.unique_word
#print axioms A004290Three.ten_le
#print axioms A004290Three.only_multiple
#print axioms A004290Three.value_lt
#print axioms A004290Three.witness_properties
#print axioms A004290Three.least_of_divisibility
#print axioms A004290Three.common_minimum
#print axioms A004290Three.explicit_formula
#print axioms A004290Record.spaced_congruence
#print axioms A004290Record.spaced_word
#print axioms A004290Record.endpoint_exists
#print axioms A004290Record.endpoint_lower
#print axioms A004290Record.relative_record
AUDIT
lean -j 2 -DwarningAsError=true -R "$build" "$build/Audit.lean" > "$build/axioms.log" || { cat "$build/axioms.log" >&2; exit 1; }
python3 - "$build/Audit.lean" "$build/axioms.log" <<'CHECK'
import re
import sys
from pathlib import Path

source, output = map(Path, sys.argv[1:])
names = re.findall(r'^#print axioms (\S+)', source.read_text(), re.MULTILINE)
lines = output.read_text().splitlines()
if len(names) != len(lines) or len(names) != len(set(names)):
    raise SystemExit('Incomplete axiom report')
for name, line in zip(names, lines, strict=True):
    if line == f"'{name}' does not depend on any axioms":
        continue
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
    if not m or m[1] != name or set(m[2].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(line)
print(output.read_text(), end='')
CHECK
BUILD
