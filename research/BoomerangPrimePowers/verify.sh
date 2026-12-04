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
  BoomerangWalk
  BoomerangGrowth
  BoomerangIntegers
  BoomerangMatrix
  BoomerangEuclid
  BoomerangResidues
  BoomerangNormal
  BoomerangMinimum
  BoomerangPrimePowers
  BoomerangCensus
  BoomerangRange
)
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import BoomerangWalk
import BoomerangGrowth
import BoomerangIntegers
import BoomerangMatrix
import BoomerangEuclid
import BoomerangResidues
import BoomerangNormal
import BoomerangMinimum
import BoomerangPrimePowers
import BoomerangCensus
import BoomerangRange

#print axioms BoomerangWalk.state_ge_one
#print axioms BoomerangWalk.value_cons
#print axioms BoomerangWalk.run_append
#print axioms BoomerangWalk.normalize
#print axioms BoomerangWalk.lower_word
#print axioms BoomerangWalk.repeated_add
#print axioms BoomerangWalk.word_value
#print axioms BoomerangWalk.word_length
#print axioms BoomerangWalk.word_head
#print axioms BoomerangWalk.upper_word
#print axioms BoomerangGrowth.radius_sq
#print axioms BoomerangGrowth.radius_nonneg
#print axioms BoomerangGrowth.radius_pos
#print axioms BoomerangGrowth.shear
#print axioms BoomerangGrowth.factor_bounds
#print axioms BoomerangGrowth.radius_block
#print axioms BoomerangGrowth.radius_path
#print axioms BoomerangGrowth.bernoulli
#print axioms BoomerangGrowth.diagonal
#print axioms BoomerangGrowth.scale_lt
#print axioms BoomerangIntegers.positive_tail
#print axioms BoomerangIntegers.whole_bounds
#print axioms BoomerangIntegers.lengths_pos
#print axioms BoomerangIntegers.lengths_sum
#print axioms BoomerangIntegers.whole_state
#print axioms BoomerangIntegers.quotient
#print axioms BoomerangIntegers.decode_whole
#print axioms BoomerangMatrix.det_step
#print axioms BoomerangMatrix.determinant
#print axioms BoomerangMatrix.scalar_formula
#print axioms BoomerangMatrix.row_dvd
#print axioms BoomerangMatrix.grows
#print axioms BoomerangMatrix.scale_power
#print axioms BoomerangMatrix.scale_cases
#print axioms BoomerangEuclid.decode_for
#print axioms BoomerangEuclid.at_prime
#print axioms BoomerangEuclid.final_cost
#print axioms BoomerangEuclid.returnWord_spec
#print axioms BoomerangEuclid.canonical_word
#print axioms BoomerangEuclid.word_reciprocals
#print axioms BoomerangEuclid.returnWord_reciprocals
#print axioms BoomerangEuclid.make_return
#print axioms BoomerangResidues.normalized
#print axioms BoomerangResidues.project
#print axioms BoomerangResidues.start_block
#print axioms BoomerangResidues.extend_block
#print axioms BoomerangResidues.block_first
#print axioms BoomerangResidues.nonintegral_first
#print axioms BoomerangNormal.classifies
#print axioms BoomerangNormal.safe_from_bounds
#print axioms BoomerangNormal.integral_prefix
#print axioms BoomerangMinimum.sum_lt_cost
#print axioms BoomerangMinimum.scale_one
#print axioms BoomerangMinimum.price_of_scale
#print axioms BoomerangMinimum.minimum
#print axioms BoomerangMinimum.across_exponents
#print axioms BoomerangPrimePowers.restricted_minimum
#print axioms BoomerangPrimePowers.affine
#print axioms BoomerangPrimePowers.powers_two
#print axioms BoomerangPrimePowers.powers_three
#print axioms BoomerangPrimePowers.powers_five
#print axioms BoomerangPrimePowers.powers_seven
#print axioms BoomerangPrimePowers.powers_eleven
#print axioms BoomerangPrimePowers.powers_thirteen
#print axioms BoomerangPrimePowers.powers_seventeen
#print axioms BoomerangPrimePowers.realizes
#print axioms BoomerangPrimePowers.seven_words
#print axioms BoomerangCensus.depth_le
#print axioms BoomerangCensus.affordable
#print axioms BoomerangCensus.tally_whole
#print axioms BoomerangCensus.trial_sound
#print axioms BoomerangCensus.passes_sound
#print axioms BoomerangCensus.sweep_hit
#print axioms BoomerangCensus.restricted_of_pass
#print axioms BoomerangRange.verified
#print axioms BoomerangRange.restricted
#print axioms BoomerangRange.exact_minimum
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
