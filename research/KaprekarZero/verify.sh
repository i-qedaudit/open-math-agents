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
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import KaprekarNatural
#print axioms KaprekarWidth.near_iff
#print axioms KaprekarWidth.ternary_three
#print axioms KaprekarWidth.binary_cycle
#print axioms KaprekarWidth.ternary_cycle
#print axioms KaprekarWidth.no_leading_cycle
#print axioms KaprekarTwo.return_times
#print axioms KaprekarTwo.periodic_iff_even
#print axioms KaprekarNatural.natural_step
#print axioms KaprekarNatural.natural_two_zero_basin
#print axioms KaprekarNatural.natural_zero_basin
#print axioms KaprekarNatural.cycle_word
#print axioms KaprekarNatural.classify_leading_cycles
AUDIT
lean "$build_dir/Audit.lean"
BUILD
