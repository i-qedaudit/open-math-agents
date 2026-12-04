#!/usr/bin/env bash
# Run from formal-conjectures at 9097e2f90e66 with the pinned mathlib cache.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" <<'BUILD'
source_dir=$1
build_dir=$2
export LEAN_PATH="$build_dir:$LEAN_PATH"
modules=(
  PoleJacobiDiagonal
  PoleCountingBlocks
  PoleDirichletWaves
  PoleDirichletSpectrum
  PoleInertiaBounds
  PoleBlockInertia
  PoleBlockQuantile
  PoleBlockSum
  PoleJacobiBracketing
  PoleTailEnergy
  PoleParameterChange
  PoleLogarithmicSymbol
  PolePhaseMesh
  PolePhaseIntegral
  PoleLogMean
  PoleClippingEstimate
)
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import PoleJacobiDiagonal
import PoleCountingBlocks
import PoleDirichletWaves
import PoleDirichletSpectrum
import PoleInertiaBounds
import PoleBlockInertia
import PoleBlockQuantile
import PoleBlockSum
import PoleJacobiBracketing
import PoleTailEnergy
import PoleParameterChange
import PoleLogarithmicSymbol
import PolePhaseMesh
import PolePhaseIntegral
import PoleLogMean
import PoleClippingEstimate

#print axioms PoleJacobiDiagonal.factor_pos
#print axioms PoleJacobiDiagonal.factor_mono
#print axioms PoleJacobiDiagonal.offset
#print axioms PoleJacobiDiagonal.first_scaled
#print axioms PoleJacobiDiagonal.interior_scaled
#print axioms PoleJacobiDiagonal.first_decreases
#print axioms PoleJacobiDiagonal.interior_decreases
#print axioms PoleCountingBlocks.lattice_exact
#print axioms PoleCountingBlocks.lattice_error
#print axioms PoleCountingBlocks.spread
#print axioms PoleCountingBlocks.enclose
#print axioms PoleCountingBlocks.freeze
#print axioms PoleDirichletWaves.angle_bounds
#print axioms PoleDirichletWaves.extended
#print axioms PoleDirichletWaves.eigenfunction
#print axioms PoleDirichletWaves.nonzero
#print axioms PoleDirichletWaves.strict
#print axioms PoleDirichletSpectrum.is_eigenvector
#print axioms PoleDirichletSpectrum.eigenvalues_injective
#print axioms PoleDirichletSpectrum.independent
#print axioms PoleDirichletSpectrum.basis_apply
#print axioms PoleInertiaBounds.monotone
#print axioms PoleInertiaBounds.cut
#print axioms PoleInertiaBounds.cut_reverse
#print axioms PoleBlockInertia.symmetric
#print axioms PoleBlockInertia.action
#print axioms PoleBlockInertia.form_value
#print axioms PoleBlockInertia.order
#print axioms PoleBlockInertia.inertia
#print axioms PoleBlockQuantile.band
#print axioms PoleBlockQuantile.descending
#print axioms PoleBlockQuantile.sign_iff
#print axioms PoleBlockQuantile.count
#print axioms PoleBlockQuantile.error
#print axioms PoleBlockSum.apart_apply
#print axioms PoleBlockSum.index
#print axioms PoleJacobiBracketing.cut_error
#print axioms PoleJacobiBracketing.approximation
#print axioms PoleTailEnergy.decompose
#print axioms PoleTailEnergy.lower
#print axioms PoleParameterChange.distance
#print axioms PoleParameterChange.strict
#print axioms PoleParameterChange.range
#print axioms PoleParameterChange.logarithmic_step
#print axioms PoleParameterChange.log_kappa
#print axioms PoleLogarithmicSymbol.unit_value
#print axioms PoleLogarithmicSymbol.log_average
#print axioms PolePhaseMesh.increasing
#print axioms PolePhaseMesh.bounds
#print axioms PolePhaseIntegral.cell_integral
#print axioms PolePhaseIntegral.quadrature
#print axioms PolePhaseIntegral.chain_volume
#print axioms PoleLogMean.gap
#print axioms PoleLogMean.shape
#print axioms PoleLogMean.bottom_pos
#print axioms PoleLogMean.integral_log
#print axioms PoleLogMean.raw_cont
#print axioms PoleLogMean.integral_raw
#print axioms PoleLogMean.mean_rewrite
#print axioms PoleClippingEstimate.sqrt_kappa
#print axioms PoleClippingEstimate.width
#print axioms PoleClippingEstimate.clipping
#print axioms PoleClippingEstimate.finite_count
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
