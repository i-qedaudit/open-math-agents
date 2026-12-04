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
lean -R "$source_dir/../PrimitiveFixedPoints" -o "$build_dir/FixedCounter.olean" "$source_dir/../PrimitiveFixedPoints/FixedCounter.lean"
for module in NinePairs NineTable NineOrbit NineLift NineLiteral NineResults; do
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import NineResults
#print axioms NinePairs.transition
#print axioms NineTable.first_next
#print axioms NineTable.second_next
#print axioms NineTable.scale_next
#print axioms NineTable.scale_last
#print axioms NineTable.fourth_next
#print axioms NineTable.fifth_next
#print axioms NineOrbit.cycle
#print axioms NineLift.cuts
#print axioms NineLift.collision
#print axioms NineLiteral.expansion
#print axioms NineLiteral.identifies
#print axioms NineResults.family
#print axioms NineResults.every_period
#print axioms NineResults.explicit35
AUDIT
lean "$build_dir/Audit.lean"
BUILD
