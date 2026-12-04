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
)
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import EndpointNetwork
import EndpointTaylor
import EndpointVariational
import EndpointLaplace
import EndpointMesh
import EndpointAdmittance
import EndpointProfile
import EndpointGreen
import EndpointJacobi
import EndpointBessel
import EndpointConjugation
import EndpointDecay
import EndpointMoments
import EndpointParameters
import EndpointMidpoint
import EndpointExpansion
import EndpointDiscrete
import EndpointFlux
import EndpointConsistency
import EndpointSampling
import EndpointQuadrature
import EndpointTheorem

#print axioms EndpointNetwork.split
#print axioms EndpointNetwork.positive
#print axioms EndpointNetwork.bounded
#print axioms EndpointNetwork.difference
#print axioms EndpointNetwork.monotone
#print axioms EndpointNetwork.nonexpanding
#print axioms EndpointNetwork.shunt_pos
#print axioms EndpointNetwork.shunt_bounds
#print axioms EndpointNetwork.compose
#print axioms EndpointNetwork.lower
#print axioms EndpointTaylor.central
#print axioms EndpointVariational.sub
#print axioms EndpointVariational.shift
#print axioms EndpointVariational.vanishes
#print axioms EndpointVariational.cell_summable
#print axioms EndpointVariational.parts
#print axioms EndpointVariational.finite_defect
#print axioms EndpointVariational.stability
#print axioms EndpointLaplace.density_pos
#print axioms EndpointLaplace.bound
#print axioms EndpointLaplace.measurable
#print axioms EndpointLaplace.integrable
#print axioms EndpointLaplace.moment_pos
#print axioms EndpointLaplace.partial_derivative
#print axioms EndpointLaplace.derivative
#print axioms EndpointLaplace.reciprocal
#print axioms EndpointMesh.bounded_const
#print axioms EndpointMesh.bounded_add
#print axioms EndpointMesh.bounded_mul
#print axioms EndpointMesh.bounded_mesh
#print axioms EndpointMesh.bounded_weight
#print axioms EndpointMesh.exact_model
#print axioms EndpointMesh.mesh_model
#print axioms EndpointMesh.from_error
#print axioms EndpointMesh.Model.add
#print axioms EndpointMesh.Model.multiply
#print axioms EndpointMesh.compare
#print axioms EndpointAdmittance.monotone
#print axioms EndpointAdmittance.enclose
#print axioms EndpointAdmittance.error
#print axioms EndpointAdmittance.converges
#print axioms EndpointAdmittance.recursion
#print axioms EndpointProfile.tail_bound
#print axioms EndpointProfile.normalization_pos
#print axioms EndpointProfile.at_zero
#print axioms EndpointProfile.constant_bounds
#print axioms EndpointProfile.slope
#print axioms EndpointProfile.ode
#print axioms EndpointProfile.third
#print axioms EndpointProfile.smooth
#print axioms EndpointProfile.decay
#print axioms EndpointGreen.factorization
#print axioms EndpointGreen.ground_summable
#print axioms EndpointGreen.minimum_eq
#print axioms EndpointJacobi.diagonals
#print axioms EndpointJacobi.gauge_square
#print axioms EndpointJacobi.gauge_edge
#print axioms EndpointJacobi.energy
#print axioms EndpointJacobi.mass_pos
#print axioms EndpointJacobi.boundary_pos
#print axioms EndpointJacobi.edge_pos
#print axioms EndpointJacobi.coercive
#print axioms EndpointJacobi.decay
#print axioms EndpointJacobi.regular
#print axioms EndpointJacobi.exact_tail
#print axioms EndpointBessel.integral_one
#print axioms EndpointBessel.integral_zero
#print axioms EndpointBessel.ratio
#print axioms EndpointConjugation.derivatives
#print axioms EndpointConjugation.iterates
#print axioms EndpointConjugation.regularity
#print axioms EndpointConjugation.envelope_identity
#print axioms EndpointConjugation.weighted
#print axioms EndpointConjugation.uniform_fourth
#print axioms EndpointDecay.derivative
#print axioms EndpointDecay.regular
#print axioms EndpointDecay.iterated
#print axioms EndpointDecay.rapid
#print axioms EndpointDecay.vanishes
#print axioms EndpointMoments.limits
#print axioms EndpointMoments.total_action
#print axioms EndpointMoments.unweighted
#print axioms EndpointMoments.cross_term
#print axioms EndpointMoments.total_correction
#print axioms EndpointMoments.boundary_derivatives
#print axioms EndpointMoments.coefficient
#print axioms EndpointParameters.physical
#print axioms EndpointParameters.edge_normalized
#print axioms EndpointParameters.normalization
#print axioms EndpointParameters.sinc_error
#print axioms EndpointParameters.sinc_pos
#print axioms EndpointParameters.uniform_bounds
#print axioms EndpointParameters.mass_error
#print axioms EndpointParameters.sigma_correction
#print axioms EndpointParameters.chord_bounds
#print axioms EndpointMidpoint.taylor
#print axioms EndpointMidpoint.bounded_component
#print axioms EndpointMidpoint.difference_model
#print axioms EndpointMidpoint.average_model
#print axioms EndpointExpansion.value_bessel
#print axioms EndpointExpansion.linear_in_value
#print axioms EndpointExpansion.identities
#print axioms EndpointExpansion.endpoint_bound
#print axioms EndpointDiscrete.shunt_scale
#print axioms EndpointDiscrete.lead_scale
#print axioms EndpointDiscrete.mesh_parameters
#print axioms EndpointDiscrete.coefficients
#print axioms EndpointDiscrete.weight_bounds
#print axioms EndpointDiscrete.capacity_eq
#print axioms EndpointDiscrete.capacity_pos
#print axioms EndpointDiscrete.fraction_eq
#print axioms EndpointDiscrete.normalized_bound
#print axioms EndpointFlux.boundary
#print axioms EndpointFlux.identities
#print axioms EndpointFlux.cell_error
#print axioms EndpointConsistency.residual_eq
#print axioms EndpointConsistency.conjugate
#print axioms EndpointConsistency.defect
#print axioms EndpointSampling.summable_sample
#print axioms EndpointSampling.mesh_mass
#print axioms EndpointSampling.sampling_error
#print axioms EndpointQuadrature.sampled_expansion
#print axioms EndpointQuadrature.capacity_expansion
#print axioms EndpointQuadrature.endpoint_expansion
#print axioms EndpointTheorem.parameter_at
#print axioms EndpointTheorem.parameter_continuous
#print axioms EndpointTheorem.coordinates
#print axioms EndpointTheorem.quadratic_remainder
#print axioms EndpointTheorem.right_derivative
#print axioms EndpointTheorem.endpoint_value
#print axioms EndpointTheorem.right_limit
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
