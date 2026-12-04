#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" <<'BUILD'
source_dir=$1
build_dir=$2
export LEAN_PATH="$build_dir:$LEAN_PATH"
lean -R "$source_dir/.." -o "$build_dir/KaprekarDigits.olean" "$source_dir/../KaprekarDigits.lean"
for module in KaprekarWidth KaprekarTwo KaprekarNatural; do
    lean -R "$source_dir/../KaprekarZero" -o "$build_dir/$module.olean" "$source_dir/../KaprekarZero/$module.lean"
done
modules=(
    LiftCore LiftBags LiftLayers LiftRuns LiftFamily LiftTail
    LiftEntry LiftDyadic LiftCycle LiftOrbit LiftRegular LiftResults
)
for module in "${modules[@]}"; do
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import LiftResults
#print axioms LiftCore.subtraction
#print axioms LiftLayers.diffs_layers
#print axioms LiftLayers.rep_block
#print axioms LiftLayers.reduced_layers
#print axioms LiftOrbit.raised_period
#print axioms LiftOrbit.numeral_step
#print axioms LiftOrbit.numeral_period
#print axioms LiftRuns.pair_reps
#print axioms LiftFamily.dominant
#print axioms LiftTail.tail_rule
#print axioms LiftEntry.packed_step
#print axioms LiftDyadic.hit
#print axioms LiftCycle.cycle
#print axioms LiftRegular.cycle_proper
#print axioms LiftRegular.raised_proper
#print axioms LiftRegular.numeral_proper
#print axioms LiftResults.exact_period
#print axioms LiftResults.cofinite
#print axioms LiftResults.myers
AUDIT
lean "$build_dir/Audit.lean"
BUILD
