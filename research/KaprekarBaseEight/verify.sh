#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" <<'BUILD'
source_dir=$1
build_dir=$2
export LEAN_PATH="$build_dir:$LEAN_PATH"
for module in OctalDescent OctalWords OctalHistogram OctalFamilies; do
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import OctalDescent
import OctalFamilies
import OctalWords
#print axioms OctalDescent.complete
#print axioms OctalHistogram.checked_step
#print axioms OctalFamilies.ray8_step11
#print axioms OctalFamilies.arbitrarily_long_drift
#print axioms OctalWords.actual_ordinary_periods
AUDIT
lean "$build_dir/Audit.lean"
BUILD
