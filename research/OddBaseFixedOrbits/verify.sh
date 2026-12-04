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
modules=(OddFixedPairs OddFixedCenter OddFixedStructure OddFixedNatural OddFixedBands OddFixedMass OddFixedDecompose OddFixedFrame OddFixedOrbits OddFixedClassification OddFixedBijection OddFixedConsequences)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import OddFixedBijection
import OddFixedConsequences
#print axioms OddFixedPairs.maximum
#print axioms OddFixedCenter.center
#print axioms OddFixedStructure.halves_of_fixed
#print axioms OddFixedNatural.middle
#print axioms OddFixedBands.blocks
#print axioms OddFixedBands.transition
#print axioms OddFixedMass.surplus
#print axioms OddFixedMass.deficit
#print axioms OddFixedMass.support
#print axioms OddFixedDecompose.recovered
#print axioms OddFixedDecompose.affine_iff
#print axioms OddFixedDecompose.core_iff
#print axioms OddFixedFrame.extract
#print axioms OddFixedFrame.realize
#print axioms OddFixedOrbits.preserves_iff
#print axioms OddFixedOrbits.weights_allowed
#print axioms OddFixedClassification.realize_parameter
#print axioms OddFixedClassification.classification
#print axioms OddFixedClassification.orbit_classification
#print axioms OddFixedClassification.interior_count
#print axioms OddFixedClassification.width
#print axioms OddFixedBijection.bijection
#print axioms OddFixedBijection.width_assignment
#print axioms OddFixedConsequences.unit_primitive
#print axioms OddFixedConsequences.minimum_width
#print axioms OddFixedConsequences.dyadic_unique
#print axioms OddFixedConsequences.every_odd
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
