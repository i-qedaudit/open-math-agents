#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" <<'BUILD'
source_dir=$1
build_dir=$2
export LEAN_PATH="$build_dir:$LEAN_PATH"
for module in KaprekarDigits KaprekarCycles; do
    lean -R "$source_dir/.." -o "$build_dir/$module.olean" "$source_dir/../$module.lean"
done
for module in DecimalWindows DecimalPadding; do
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import DecimalWindows
import DecimalPadding
#print axioms DecimalWindows.complete
#print axioms DecimalWindows.all_attained
#print axioms DecimalPadding.digit_multiplicity
#print axioms DecimalPadding.near_constant_width
#print axioms DecimalPadding.width_two
#print axioms DecimalPadding.width_three
#print axioms DecimalPadding.width_four
AUDIT
lean "$build_dir/Audit.lean"
BUILD
