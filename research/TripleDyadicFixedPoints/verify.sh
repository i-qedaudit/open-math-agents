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
modules=(OddCutRows DyadicFixedRank DyadicFixedBands DyadicFixedTree DyadicFixedCounts DyadicFixedNatural DyadicFixedClassification)
for m in "${modules[@]}"; do
    compile "$source_dir/../DyadicFixedPoints" "$m"
done
modules=(TripleFixedBand TripleFixedView TripleFixedChamber TripleFixedCoverage TripleFixedFamily TripleFixedPrimitive TripleFixedWidths)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import TripleFixedWidths
#print axioms TripleFixedWidths.coprime_widths
#print axioms TripleFixedWidths.spectrum
#print axioms TripleFixedPrimitive.framed
#print axioms TripleFixedPrimitive.bounded_core
#print axioms TripleFixedPrimitive.core_count
#print axioms TripleFixedPrimitive.core_proper
#print axioms TripleFixedPrimitive.primitive_value
#print axioms TripleFixedPrimitive.primitive_points
#print axioms TripleFixedCoverage.grid
#print axioms TripleFixedCoverage.anchored
#print axioms TripleFixedCoverage.covered
#print axioms TripleFixedCoverage.chamber
#print axioms TripleFixedChamber.neighbors
#print axioms TripleFixedChamber.odd_test
#print axioms TripleFixedView.core
#print axioms TripleFixedView.rows
#print axioms TripleFixedView.symmetric
#print axioms TripleFixedFamily.membership
#print axioms TripleFixedFamily.normalized
#print axioms TripleFixedFamily.allowed_weight
#print axioms TripleFixedFamily.weight_card
#print axioms TripleFixedFamily.member
#print axioms TripleFixedFamily.digit
#print axioms TripleFixedFamily.injective
#print axioms TripleFixedFamily.classification
#print axioms TripleFixedFamily.all_fixed
#print axioms TripleFixedFamily.width
#print axioms TripleFixedBand.row_band
#print axioms TripleFixedBand.odd_band
#print axioms TripleFixedBand.saturated_iff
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
