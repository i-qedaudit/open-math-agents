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
compile "$source_dir/../DyadicFixedPoints" DyadicFixedTree
compile "$source_dir/.." KaprekarDigits
modules=(KaprekarWidth KaprekarTwo KaprekarNatural)
for m in "${modules[@]}"; do
    compile "$source_dir/../KaprekarZero" "$m"
done
modules=(LiftCore LiftBags)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBasePeriods" "$m"
done
compile "$source_dir/../DyadicFixedPoints" DyadicFixedRank
modules=(LiftRuns LiftFamily LiftTail LiftEntry LiftDyadic LiftCycle LiftLayers LiftOrbit LiftRegular)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBasePeriods" "$m"
done
compile "$source_dir/../BaseNineFixedPoints" NineFixedCore
modules=(OddFixedPairs OddFixedCenter OddFixedStructure)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBaseFixedOrbits" "$m"
done
modules=(OddCutRows DyadicFixedBands DyadicFixedCounts)
for m in "${modules[@]}"; do
    compile "$source_dir/../DyadicFixedPoints" "$m"
done
compile "$source_dir/../PrimitiveFixedPoints" FixedTransport
compile "$source_dir/../OddBaseFixedOrbits" OddFixedFrame
compile "$source_dir/../PrimitiveFixedPoints" FixedSubgroup
modules=(OddFixedMass OddFixedBands OddFixedDecompose OddFixedOrbits OddFixedNatural OddFixedClassification OddFixedConsequences)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBaseFixedOrbits" "$m"
done
compile "$source_dir/../DyadicFixedPoints" DyadicFixedNatural
modules=(TripleFixedBand TripleFixedView TripleFixedChamber)
for m in "${modules[@]}"; do
    compile "$source_dir/../TripleDyadicFixedPoints" "$m"
done
compile "$source_dir/../BaseTwentyOneFixedPoints" OddAdjacentRows
compile "$source_dir/../BaseElevenFixedPoints" OddFixedEdges
modules=(OddAdjacentLevels OddAdjacentFixed)
for m in "${modules[@]}"; do
    compile "$source_dir/../BaseTwentyOneFixedPoints" "$m"
done
compile "$source_dir/../BaseElevenFixedPoints" OddFixedUnitGap
compile "$source_dir/../BaseTwentyOneFixedPoints" TwentyOneFixedCore
compile "$source_dir/../DyadicFixedPoints" DyadicFixedClassification
compile "$source_dir/../TripleDyadicFixedPoints" TripleFixedCoverage
modules=(TwentyOneFixedShape TwentyOneFixedInteger TwentyOneFixedInequality)
for m in "${modules[@]}"; do
    compile "$source_dir/../BaseTwentyOneFixedPoints" "$m"
done
compile "$source_dir" OddFixedPrefix
compile "$source_dir/../BaseTwentyOneFixedPoints" FiveAdjacent
modules=(OddPartInequality FiveOddCounts OddOrbitInequality OddOrbitTies OddInequalityShift OddFixedInequalityBases TwentySevenInequality TwentySevenFixedRegion TwentySevenFixedInteger TwentySevenPrimitive)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import FiveOddCounts
import OddOrbitTies
import OddInequalityShift
import OddFixedInequalityBases
import TwentySevenPrimitive
#print axioms OddFixedPrefix.mono
#print axioms OddFixedPrefix.reverse_mass
#print axioms OddFixedPrefix.tie
#print axioms OddFixedPrefix.no_ties
#print axioms OddFixedPrefix.tie_iff
#print axioms OddFixedPrefix.lower_iff
#print axioms OddFixedPrefix.single_tie
#print axioms OddFixedPrefix.fixed_lower
#print axioms OddFixedPrefix.adjacent
#print axioms OddFixedPrefix.strict_pairs
#print axioms OddPartInequality.five_tall
#print axioms OddPartInequality.five
#print axioms OddPartInequality.tall_iff
#print axioms OddPartInequality.tall_all
#print axioms OddPartInequality.unit_excess
#print axioms FiveOddCounts.cap
#print axioms FiveOddCounts.odd_formula
#print axioms FiveOddCounts.odd_lower
#print axioms FiveOddCounts.odd_digits
#print axioms OddOrbitInequality.criteria
#print axioms OddOrbitInequality.digit
#print axioms OddOrbitInequality.tie_parameter
#print axioms OddOrbitInequality.inequality_iff
#print axioms OddOrbitTies.slots
#print axioms OddOrbitTies.ties
#print axioms OddOrbitTies.slots_mem
#print axioms OddOrbitTies.slots_nodup
#print axioms OddOrbitTies.all_ties
#print axioms OddOrbitTies.distinct
#print axioms OddOrbitTies.zero_count
#print axioms OddInequalityShift.add_allowed
#print axioms OddInequalityShift.parameterEquiv
#print axioms OddInequalityShift.shifted_parameters
#print axioms OddInequalityShift.shifted_width
#print axioms OddInequalityShift.minimum
#print axioms OddInequalityShift.minimum_unit
#print axioms OddFixedInequalityBases.dyadic
#print axioms OddFixedInequalityBases.odd_factor
#print axioms OddFixedInequalityBases.primitive_counter
#print axioms OddFixedInequalityBases.criterion
#print axioms OddFixedInequalityBases.all_odd_bases
#print axioms TwentySevenInequality.copies
#print axioms TwentySevenInequality.lower
#print axioms TwentySevenInequality.core
#print axioms TwentySevenInequality.number27
#print axioms TwentySevenInequality.small
#print axioms TwentySevenInequality.lower_digit
#print axioms TwentySevenInequality.core_digit
#print axioms TwentySevenInequality.cover
#print axioms TwentySevenInequality.closed
#print axioms TwentySevenInequality.prepared
#print axioms TwentySevenInequality.realize
#print axioms TwentySevenInequality.digit
#print axioms TwentySevenInequality.member
#print axioms TwentySevenInequality.passing
#print axioms TwentySevenInequality.width
#print axioms TwentySevenFixedRegion.region
#print axioms TwentySevenFixedRegion.lower_shape
#print axioms TwentySevenFixedRegion.member_region
#print axioms TwentySevenFixedInteger.fixed_determined
#print axioms TwentySevenFixedInteger.parameters
#print axioms TwentySevenFixedInteger.representation
#print axioms TwentySevenFixedInteger.classification
#print axioms TwentySevenFixedInteger.linear_width
#print axioms TwentySevenFixedInteger.least_passing
#print axioms TwentySevenPrimitive.core_iff
#print axioms TwentySevenPrimitive.primitive_iff
#print axioms TwentySevenPrimitive.infinite_family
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
