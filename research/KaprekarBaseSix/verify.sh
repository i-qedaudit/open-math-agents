#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" <<'LEAN_BUILD'
source_dir=$1
build_dir=$2
export LEAN_PATH="$build_dir:$LEAN_PATH"
compile_module() {
    local module=$1
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
}
compile_module SixCertificate
compile_module SixDynamics
compile_module SixRules
compile_module SixOrbits
for src in "$source_dir"/SixCase[0-9][0-9].lean "$source_dir"/SixLocal[0-9].lean; do
    module=$(basename "$src" .lean)
    compile_module "$module"
done
compile_module SixCatalogue
compile_module SixSpectrum
cat > "$build_dir/Audit.lean" <<'AUDIT'
import SixSpectrum
#print axioms SixDynamics.complete_catalogue
#print axioms SixDynamics.cycle_period_spectrum
#print axioms SixDynamics.all_five_attained
AUDIT
lean "$build_dir/Audit.lean"
LEAN_BUILD
