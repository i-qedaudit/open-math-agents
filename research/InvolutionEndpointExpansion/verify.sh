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
  EndpointNetwork
  EndpointTaylor
  EndpointVariational
  EndpointLaplace
  EndpointMesh
  EndpointAdmittance
  EndpointProfile
  EndpointGreen
  EndpointJacobi
  EndpointBessel
  EndpointConjugation
  EndpointDecay
  EndpointMoments
  EndpointParameters
  EndpointMidpoint
  EndpointExpansion
  EndpointDiscrete
  EndpointFlux
  EndpointConsistency
  EndpointSampling
  EndpointQuadrature
  EndpointTheorem
  EdgeConvolution
  EdgeDivision
  EdgeForms
  EdgeWronskian
  EdgeRemainder
  EdgeStencil
  EdgeLimits
  EdgeInverse
  EdgeTaylor
  EdgeHyperbolic
  EdgeParity
  EdgeEvaluation
  EdgeCorrectors
  EdgeGrid
  EdgeTraces
  EdgeCapacity
  EdgeScalarData
  EdgeSeries
  EdgeBridge
  EdgeCoefficients
  EdgeTheorem
)
for module in "${modules[@]}"; do
  case "$module" in
    Endpoint*) source_path="$source_dir/../InvolutionNegativeEndpoint/$module.lean" ;;
    *) source_path="$source_dir/$module.lean" ;;
  esac
  cp -- "$source_path" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import EdgeConvolution
import EdgeDivision
import EdgeForms
import EdgeWronskian
import EdgeRemainder
import EdgeStencil
import EdgeLimits
import EdgeInverse
import EdgeTaylor
import EdgeHyperbolic
import EdgeParity
import EdgeEvaluation
import EdgeCorrectors
import EdgeGrid
import EdgeTraces
import EdgeCapacity
import EdgeScalarData
import EdgeSeries
import EdgeBridge
import EdgeCoefficients
import EdgeTheorem

#print axioms EdgeConvolution.triangle
#print axioms EdgeConvolution.accumulate
#print axioms EdgeDivision.convolution
#print axioms EdgeDivision.weight_value
#print axioms EdgeDivision.weight_diag
#print axioms EdgeDivision.kernel_diag
#print axioms EdgeDivision.next_slope
#print axioms EdgeDivision.recurrence
#print axioms EdgeDivision.first
#print axioms EdgeDivision.balance
#print axioms EdgeDivision.affine_bound
#print axioms EdgeDivision.affine_product
#print axioms EdgeDivision.shape
#print axioms EdgeForms.val_zero
#print axioms EdgeForms.val_sub
#print axioms EdgeForms.val_sum
#print axioms EdgeForms.derivative
#print axioms EdgeForms.regular
#print axioms EdgeForms.rapid
#print axioms EdgeForms.at_boundary
#print axioms EdgeWronskian.ground_range
#print axioms EdgeWronskian.currents
#print axioms EdgeWronskian.harmonic
#print axioms EdgeWronskian.summation
#print axioms EdgeWronskian.current_error
#print axioms EdgeRemainder.positive
#print axioms EdgeRemainder.unit_mesh
#print axioms EdgeRemainder.zero_small
#print axioms EdgeRemainder.bounded_of_limit
#print axioms EdgeRemainder.Small.add
#print axioms EdgeRemainder.Small.neg
#print axioms EdgeRemainder.Small.multiply
#print axioms EdgeRemainder.Small.bounded
#print axioms EdgeRemainder.Small.congr
#print axioms EdgeRemainder.poly_bounded
#print axioms EdgeRemainder.poly_small
#print axioms EdgeRemainder.exact_trunc
#print axioms EdgeRemainder.eval_sum
#print axioms EdgeRemainder.fits_constant
#print axioms EdgeRemainder.Fits.bounded
#print axioms EdgeRemainder.Fits.add
#print axioms EdgeRemainder.Fits.neg
#print axioms EdgeRemainder.Fits.multiply
#print axioms EdgeRemainder.Fits.pow
#print axioms EdgeRemainder.Fits.finsetSum
#print axioms EdgeRemainder.Fits.same
#print axioms EdgeStencil.origin_derivative
#print axioms EdgeStencil.shift_twice
#print axioms EdgeStencil.even_origin
#print axioms EdgeStencil.lower_value
#print axioms EdgeStencil.divisible
#print axioms EdgeStencil.coefficient_value
#print axioms EdgeStencil.leading
#print axioms EdgeLimits.mesh_limit
#print axioms EdgeLimits.limit_zero
#print axioms EdgeLimits.trunc_limit
#print axioms EdgeLimits.fits_limit
#print axioms EdgeLimits.cancel
#print axioms EdgeLimits.fits_of_product
#print axioms EdgeInverse.differential_value
#print axioms EdgeInverse.basis_right
#print axioms EdgeInverse.right_inverse
#print axioms EdgeTaylor.jump_step
#print axioms EdgeTaylor.bulk_step
#print axioms EdgeTaylor.jump_bound
#print axioms EdgeTaylor.bulk_bound
#print axioms EdgeTaylor.taylor
#print axioms EdgeHyperbolic.coefficient_cast
#print axioms EdgeHyperbolic.cosine_fit
#print axioms EdgeHyperbolic.sine_fit
#print axioms EdgeHyperbolic.explicit_fits
#print axioms EdgeHyperbolic.cosine_zero
#print axioms EdgeHyperbolic.unit_product
#print axioms EdgeHyperbolic.coordinate_fit
#print axioms EdgeParity.symmetric
#print axioms EdgeParity.antisymmetric
#print axioms EdgeParity.boundary_value
#print axioms EdgeParity.stencil_expansion
#print axioms EdgeParity.current_expansion
#print axioms EdgeEvaluation.eval_affine
#print axioms EdgeEvaluation.lane_coeff
#print axioms EdgeEvaluation.lane_mul
#print axioms EdgeEvaluation.lane_add
#print axioms EdgeEvaluation.matching
#print axioms EdgeCorrectors.cancellation
#print axioms EdgeCorrectors.trial_residual
#print axioms EdgeCorrectors.trial_current
#print axioms EdgeGrid.weights
#print axioms EdgeGrid.mode_stencil
#print axioms EdgeGrid.mode_current
#print axioms EdgeGrid.trial_stencil
#print axioms EdgeGrid.trial_boundary
#print axioms EdgeGrid.mass_identity
#print axioms EdgeGrid.grid_residual
#print axioms EdgeGrid.boundary_identity
#print axioms EdgeGrid.sample_small
#print axioms EdgeTraces.evaluation
#print axioms EdgeTraces.order_zero
#print axioms EdgeTraces.order_one
#print axioms EdgeTraces.order_two
#print axioms EdgeCapacity.estimate
#print axioms EdgeScalarData.coordinate_coefficients
#print axioms EdgeScalarData.factor_coordinate
#print axioms EdgeScalarData.first_rows
#print axioms EdgeSeries.physical_coordinate
#print axioms EdgeBridge.profile_trace
#print axioms EdgeBridge.numerator_fits
#print axioms EdgeBridge.denominator_fits
#print axioms EdgeBridge.denominator_limit
#print axioms EdgeBridge.fraction_bounded
#print axioms EdgeBridge.residual
#print axioms EdgeCoefficients.zeroth
#print axioms EdgeCoefficients.linear
#print axioms EdgeCoefficients.quadratic
#print axioms EdgeTheorem.polynomial_shape
#print axioms EdgeTheorem.partial_fits
#print axioms EdgeTheorem.mesh_estimate
#print axioms EdgeTheorem.all_orders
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
