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
modules=(TripleFixedBand TripleFixedView TripleFixedChamber)
for m in "${modules[@]}"; do
    compile "$source_dir/../TripleDyadicFixedPoints" "$m"
done
modules=(OddFixedEdges ElevenFixedShape ElevenAlignedRows OddFixedUnitGap ElevenFixedCore ElevenFixedInteger ElevenFixedPrimitive ElevenWidthArithmetic ElevenFixedWidths)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import ElevenFixedWidths
#print axioms OddFixedEdges.edges
#print axioms OddFixedEdges.first_digit
#print axioms ElevenFixedShape.lower_shape
#print axioms ElevenAlignedRows.add_rows
#print axioms ElevenAlignedRows.sorted
#print axioms ElevenAlignedRows.asc_word
#print axioms ElevenAlignedRows.large_rows
#print axioms ElevenAlignedRows.short_rows
#print axioms OddFixedUnitGap.pairing
#print axioms OddFixedUnitGap.unit_sum
#print axioms OddFixedUnitGap.one
#print axioms OddFixedUnitGap.bounded_halves
#print axioms ElevenFixedCore.small
#print axioms ElevenFixedCore.closed
#print axioms ElevenFixedCore.prepared
#print axioms ElevenFixedCore.realize
#print axioms ElevenFixedCore.core_digit
#print axioms ElevenFixedCore.core_positive
#print axioms ElevenFixedInteger.digit
#print axioms ElevenFixedInteger.member
#print axioms ElevenFixedInteger.interior
#print axioms ElevenFixedInteger.representation
#print axioms ElevenFixedInteger.classification
#print axioms ElevenFixedInteger.all_fixed
#print axioms ElevenFixedInteger.width
#print axioms ElevenFixedPrimitive.core_iff
#print axioms ElevenFixedPrimitive.primitive_iff
#print axioms ElevenFixedPrimitive.regular_of_primitive
#print axioms ElevenFixedPrimitive.primitive_points
#print axioms ElevenWidthArithmetic.eventual
#print axioms ElevenWidthArithmetic.test_correct
#print axioms ElevenWidthArithmetic.complement
#print axioms ElevenWidthArithmetic.conductor
#print axioms ElevenFixedWidths.regular_widths
#print axioms ElevenFixedWidths.primitive_linear
#print axioms ElevenFixedWidths.primitive_complement
#print axioms ElevenFixedWidths.last_missing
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
