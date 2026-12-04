#!/usr/bin/env bash
# Run from a Lake project using the pinned Mathlib release. Requires Python 3.10+.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
project=$(pwd -P)
mathlib=0df444a360eaa60ab8c11dca51a86af692955474
if [[ -d "$project/.lake/packages/mathlib/Mathlib" ]]; then
  mathlib_dir="$project/.lake/packages/mathlib"
else
  mathlib_dir="$project"
fi
[[ $(git -C "$mathlib_dir" rev-parse HEAD) == "$mathlib" ]] || { echo 'Mathlib revision mismatch' >&2; exit 1; }
[[ $(lake env lean --version) == 'Lean (version 4.33.1,'* ]] || { echo 'Lean version mismatch' >&2; exit 1; }
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
lake env bash -euo pipefail -s -- "$src" "$build" <<'LEAN'
src=$1
build=$2
export LEAN_PATH="$build:$LEAN_PATH"
for module in ContourAlgebra PoleCircle SchurCount RationalBox GreenBounds PoleIntervals GreenDerivative PoleWitness CoefficientBound; do
  cp "$src/$module.lean" "$build/$module.lean"
  lean -j 2 -DwarningAsError=true -R "$build" -o "$build/$module.olean" "$build/$module.lean"
done
cat > "$build/Audit.lean" <<'AUDIT'
import SchurCount
import PoleWitness
import CoefficientBound

#print axioms ContourAlgebra.ev_add
#print axioms ContourAlgebra.ev_scale
#print axioms ContourAlgebra.ev_mul
#print axioms ContourAlgebra.real_eval
#print axioms ContourAlgebra.ev_clean
#print axioms ContourAlgebra.reduce_spec
#print axioms ContourAlgebra.norm_spec
#print axioms ContourAlgebra.transform_spec
#print axioms ContourAlgebra.ev_nonneg
#print axioms ContourAlgebra.ev_pos
#print axioms ContourAlgebra.interval_pos
#print axioms PoleCircle.qThree_spec
#print axioms PoleCircle.qFour_spec
#print axioms PoleCircle.angular_identity
#print axioms PoleCircle.first_interval
#print axioms PoleCircle.second_interval
#print axioms PoleCircle.third_interval
#print axioms PoleCircle.fourth_interval
#print axioms PoleCircle.gap_positive
#print axioms PoleCircle.angular_on_circle
#print axioms PoleCircle.circle_margin
#print axioms PoleCircle.circle_bound
#print axioms PoleCircle.four_lower
#print axioms SchurCount.two_interior
#print axioms SchurCount.tail_gap
#print axioms RationalBox.rounded_spec
#print axioms RationalBox.point_spec
#print axioms RationalBox.plus_spec
#print axioms RationalBox.neg_spec
#print axioms RationalBox.minus_spec
#print axioms RationalBox.segment
#print axioms RationalBox.times_spec
#print axioms RationalBox.power_spec
#print axioms RationalBox.reciprocal_spec
#print axioms GreenBounds.nat_spec
#print axioms GreenBounds.den_spec
#print axioms GreenBounds.dslope_spec
#print axioms GreenBounds.outer_spec
#print axioms GreenBounds.douter_spec
#print axioms GreenBounds.jet_spec
#print axioms GreenBounds.real_outer_spec
#print axioms GreenBounds.rate_spec
#print axioms GreenBounds.amp_spec
#print axioms PoleIntervals.inside_spec
#print axioms PoleIntervals.signs_spec
#print axioms PoleIntervals.parameters_spec
#print axioms PoleIntervals.first_signs
#print axioms PoleIntervals.second_signs
#print axioms PoleIntervals.first_parameters
#print axioms PoleIntervals.second_parameters
#print axioms GreenDerivative.diag_hasDerivAt
#print axioms GreenDerivative.tail_hasDerivAt
#print axioms GreenDerivative.outer_hasDerivAt
#print axioms GreenDerivative.value_indep
#print axioms GreenDerivative.jet_hasDerivAt
#print axioms GreenDerivative.denominator_hasDerivAt
#print axioms GreenDerivative.change_coordinate
#print axioms PoleWitness.denominator_value
#print axioms PoleWitness.unique_zero
#print axioms PoleWitness.both_intervals
#print axioms CoefficientBound.geometric
#print axioms CoefficientBound.coefficient_estimate
#print axioms CoefficientBound.two_pole_estimate
AUDIT
lean -j 2 -DwarningAsError=true -R "$build" "$build/Audit.lean" > "$build/axioms.log" || { cat "$build/axioms.log" >&2; exit 1; }
LEAN
python3 - "$build/Audit.lean" "$build/axioms.log" <<'PY'
from pathlib import Path
import re
import sys

source, report = map(Path, sys.argv[1:])
names = re.findall(r'^#print axioms (\S+)', source.read_text(), re.M)
lines = report.read_text().splitlines()
assert len(names) == len(set(names)) == len(lines)
for name, line in zip(names, lines, strict=True):
    if line == f"'{name}' does not depend on any axioms":
        continue
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
    if not match or match[1] != name or set(match[2].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(line)
print(report.read_text(), end='')
print(f'Audited {len(names)} theorems in nine modules.')
PY
export PYTHONDONTWRITEBYTECODE=1
python3 "$src/Circle.py"
python3 "$src/Bounds.py"
python3 "$src/Count.py"
