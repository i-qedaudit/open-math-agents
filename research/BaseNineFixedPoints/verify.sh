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
for m in NinePairs NineTable; do
    compile "$source_dir/../BaseNineCycles" "$m"
done
modules=(NineFixedCore NineFixedShape NineFixedRuns NineFixedNumbers NineFixedModel NineFixedClassification NineFixedEnumeration)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import NineFixedEnumeration
#print axioms NineFixedCore.necessary
#print axioms NineFixedShape.symmetry
#print axioms NineFixedShape.center_bound
#print axioms NineFixedRuns.classify_runs
#print axioms NineFixedNumbers.split_regular
#print axioms NineFixedNumbers.core_count
#print axioms NineFixedNumbers.core_fixed
#print axioms NineFixedNumbers.realize
#print axioms NineFixedModel.full_count
#print axioms NineFixedModel.parameters
#print axioms NineFixedModel.regular_full
#print axioms NineFixedModel.width
#print axioms NineFixedModel.representative
#print axioms NineFixedModel.expansion
#print axioms NineFixedModel.identifies
#print axioms NineFixedModel.point17
#print axioms NineFixedClassification.classify_core
#print axioms NineFixedClassification.classification
#print axioms NineFixedClassification.injective
#print axioms NineFixedClassification.primitive_iff
#print axioms NineFixedEnumeration.widthEquiv
#print axioms NineFixedEnumeration.count_width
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
