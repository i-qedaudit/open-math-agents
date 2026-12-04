#!/usr/bin/env bash
# Run from the pinned formal-conjectures checkout (9097e2f90e66, Lean 4.33.1) with its Mathlib cache.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" <<'BUILD'
source_dir=$1
build_dir=$2
export LEAN_PATH="$build_dir:$LEAN_PATH"
compile() {
    lean -R "$1" -o "$build_dir/$2.olean" "$1/$2.lean"
}
compile "$source_dir/.." KaprekarDigits
for m in KaprekarWidth KaprekarTwo KaprekarNatural; do
    compile "$source_dir/../KaprekarZero" "$m"
done
modules=(LiftCore LiftBags LiftLayers LiftRuns LiftFamily LiftTail LiftEntry LiftDyadic LiftCycle LiftOrbit LiftRegular)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBasePeriods" "$m"
done
for m in FixedTransport FixedSubgroup; do
    compile "$source_dir/../PrimitiveFixedPoints" "$m"
done
compile "$source_dir/../BaseNineFixedPoints" NineFixedCore
modules=(OddFixedPairs OddFixedCenter OddFixedStructure OddFixedNatural OddFixedBands OddFixedMass OddFixedDecompose OddFixedFrame OddFixedOrbits OddFixedClassification OddFixedConsequences)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBaseFixedOrbits" "$m"
done
modules=(OddCutRows DyadicFixedRank DyadicFixedBands DyadicFixedTree DyadicFixedCounts DyadicFixedNatural DyadicFixedClassification DyadicFixedPrimitive)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import DyadicFixedPrimitive
#print axioms OddCutRows.core_step
#print axioms DyadicFixedRank.rank_iff
#print axioms DyadicFixedRank.ordered_sums
#print axioms DyadicFixedRank.lower
#print axioms DyadicFixedRank.upper
#print axioms DyadicFixedRank.count_at
#print axioms DyadicFixedBands.odd_bound
#print axioms DyadicFixedBands.even_band
#print axioms DyadicFixedBands.even_cap
#print axioms DyadicFixedTree.divisor_of_over
#print axioms DyadicFixedTree.uniform
#print axioms DyadicFixedTree.subgroup
#print axioms DyadicFixedCounts.reflected
#print axioms DyadicFixedCounts.rules
#print axioms DyadicFixedNatural.rules
#print axioms DyadicFixedNatural.excessive_digit
#print axioms DyadicFixedNatural.subgroup_digit
#print axioms DyadicFixedNatural.dyadic_digit
#print axioms DyadicFixedClassification.member
#print axioms DyadicFixedClassification.indexed
#print axioms DyadicFixedClassification.classify
#print axioms DyadicFixedClassification.unique
#print axioms DyadicFixedClassification.width
#print axioms DyadicFixedPrimitive.primitive_iff
#print axioms DyadicFixedPrimitive.dyadic_unique
#print axioms DyadicFixedPrimitive.mixed_infinite
#print axioms DyadicFixedPrimitive.dichotomy
AUDIT
lean "$build_dir/Audit.lean" > "$build_dir/axioms.txt"
python3 - "$build_dir/Audit.lean" "$build_dir/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", Path(sys.argv[1]).read_text(), re.M)
lines = Path(sys.argv[2]).read_text().splitlines()
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(lines) != len(expected):
    raise SystemExit("Incomplete axiom report")
for theorem, line in zip(expected, lines):
    empty = f"'{theorem}' does not depend on any axioms"
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    if line != empty:
        if not match or match[1] != theorem or set(match[2].split(", ")) - allowed:
            raise SystemExit("Unexpected axiom report: " + line)
    print(line)
PY
BUILD
