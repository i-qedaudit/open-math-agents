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
modules=(TripleFixedBand TripleFixedView TripleFixedChamber TripleFixedCoverage)
for m in "${modules[@]}"; do
    compile "$source_dir/../TripleDyadicFixedPoints" "$m"
done
modules=(OddFixedEdges ElevenFixedShape ElevenAlignedRows OddFixedUnitGap ElevenFixedCore ElevenFixedInteger ElevenFixedPrimitive)
for m in "${modules[@]}"; do
    compile "$source_dir/../BaseElevenFixedPoints" "$m"
done
modules=(OddAdjacentRows OddAdjacentLevels OddAdjacentFixed FiveAdjacent TwentyOneFixedShape TwentyOneFixedCore TwentyOneFixedInteger TwentyOneFixedInequality TwentyOneFixedPrimitive TwentyOneWidthArithmetic TwentyOneFixedWidths)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import TwentyOneFixedWidths
import TwentyOneFixedInequality
import FiveAdjacent
#print axioms OddAdjacentRows.even_short
#print axioms OddAdjacentRows.even_exact
#print axioms OddAdjacentLevels.pad_inner
#print axioms OddAdjacentLevels.even_level
#print axioms OddAdjacentLevels.odd_level
#print axioms OddAdjacentLevels.levels
#print axioms OddAdjacentFixed.sum_bounds
#print axioms OddAdjacentFixed.core_iff
#print axioms FiveAdjacent.cover
#print axioms FiveAdjacent.local_counts
#print axioms TwentyOneFixedShape.lower_shape
#print axioms TwentyOneFixedCore.small
#print axioms TwentyOneFixedCore.lower_digit
#print axioms TwentyOneFixedCore.core_digit
#print axioms TwentyOneFixedCore.core_positive
#print axioms TwentyOneFixedCore.cover
#print axioms TwentyOneFixedCore.closed
#print axioms TwentyOneFixedCore.prepared
#print axioms TwentyOneFixedCore.realize
#print axioms TwentyOneFixedInteger.digit
#print axioms TwentyOneFixedInteger.member
#print axioms TwentyOneFixedInteger.interior
#print axioms TwentyOneFixedInteger.representation
#print axioms TwentyOneFixedInteger.classification
#print axioms TwentyOneFixedInteger.all_fixed
#print axioms TwentyOneFixedInteger.width
#print axioms TwentyOneFixedInequality.strict_counts
#print axioms TwentyOneFixedInequality.split_fails
#print axioms TwentyOneFixedInequality.fixed_iff
#print axioms TwentyOneFixedPrimitive.core_iff
#print axioms TwentyOneFixedPrimitive.primitive_iff
#print axioms TwentyOneFixedPrimitive.primitive_points
#print axioms TwentyOneFixedPrimitive.single_four
#print axioms TwentyOneWidthArithmetic.avoiding
#print axioms TwentyOneWidthArithmetic.eventual
#print axioms TwentyOneWidthArithmetic.test_correct
#print axioms TwentyOneWidthArithmetic.conductor
#print axioms TwentyOneWidthArithmetic.complement
#print axioms TwentyOneWidthArithmetic.positive_missing
#print axioms TwentyOneFixedWidths.regular_widths
#print axioms TwentyOneFixedWidths.primitive_linear
#print axioms TwentyOneFixedWidths.primitive_complement
#print axioms TwentyOneFixedWidths.last_missing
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
