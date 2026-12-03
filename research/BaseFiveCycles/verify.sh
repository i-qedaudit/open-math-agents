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
for module in FiveIndex FiveWords FiveArcs FivePeriods FiveResults; do
    lean -R "$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import FiveResults
#print axioms FiveIndex.forward
#print axioms FiveIndex.inverse
#print axioms FiveIndex.previous_next
#print axioms FiveIndex.periodic
#print axioms FiveWords.word_step
#print axioms FiveWords.numeral_digits
#print axioms FiveWords.numeral_step
#print axioms FiveWords.numeral_period
#print axioms FiveWords.primitive_membership
#print axioms FiveWords.unique_primitive_member
#print axioms FiveArcs.period_dvd
#print axioms FivePeriods.family
#print axioms FiveResults.every_period
#print axioms FiveResults.explicit_width
#print axioms FiveResults.divides_return
AUDIT
lean "$build_dir/Audit.lean"
BUILD
