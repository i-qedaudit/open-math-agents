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
previous="$source_dir/../OddBasePeriods"
previous_modules=(
    LiftCore LiftBags LiftLayers LiftRuns LiftFamily LiftTail
    LiftEntry LiftDyadic LiftCycle LiftOrbit LiftRegular
)
for module in "${previous_modules[@]}"; do
    lean -R "$previous" -o "$build_dir/$module.olean" "$previous/$module.lean"
done
for module in FixedCounter FixedTransport FixedSubgroup FixedResults; do
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import FixedResults
#print axioms FixedCounter.digits13
#print axioms FixedCounter.fixed13
#print axioms FixedCounter.primitive13
#print axioms FixedCounter.collision13
#print axioms FixedCounter.counterexample
#print axioms FixedTransport.transition
#print axioms FixedTransport.balance
#print axioms FixedTransport.trades
#print axioms FixedTransport.realization
#print axioms FixedSubgroup.invariants
#print axioms FixedResults.family
#print axioms FixedResults.infinitely_many
#print axioms FixedResults.collision
#print axioms FixedResults.short
#print axioms FixedResults.widths_twelve
#print axioms FixedResults.refutes
AUDIT
lean "$build_dir/Audit.lean"
BUILD
