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
  CrosswordLines
  CrosswordCapacity
  CrosswordGrid
  CrosswordPaths
  CrosswordStripes
  CrosswordUpper
  CrosswordPattern
  CrosswordEquality
  CrosswordConnected
  FourLetterCrosswords
)
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import CrosswordLines
import CrosswordCapacity
import CrosswordGrid
import CrosswordPaths
import CrosswordStripes
import CrosswordUpper
import CrosswordPattern
import CrosswordEquality
import CrosswordConnected
import FourLetterCrosswords

#print axioms CrosswordLines.mem_starts
#print axioms CrosswordLines.periodic_sum
#print axioms CrosswordLines.middle_card
#print axioms CrosswordLines.ends_card
#print axioms CrosswordLines.ends_sub
#print axioms CrosswordLines.trimmed_card
#print axioms CrosswordLines.spaced
#print axioms CrosswordLines.positions
#print axioms CrosswordLines.count_le
#print axioms CrosswordLines.maximal_middle
#print axioms CrosswordLines.maximal_gap
#print axioms CrosswordCapacity.mem_trim
#print axioms CrosswordCapacity.two_marks
#print axioms CrosswordCapacity.white_marks
#print axioms CrosswordCapacity.black_allowance
#print axioms CrosswordCapacity.black_capacity
#print axioms CrosswordPaths.swap_link
#print axioms CrosswordPaths.straight_right
#print axioms CrosswordPaths.straight
#print axioms CrosswordPaths.isolated_transpose
#print axioms CrosswordPaths.vertical_edge
#print axioms CrosswordPaths.detour_right
#print axioms CrosswordPaths.detour
#print axioms CrosswordStripes.left_clip
#print axioms CrosswordStripes.center_clip
#print axioms CrosswordStripes.right_clip
#print axioms CrosswordStripes.reflected_clip
#print axioms CrosswordStripes.start_iff
#print axioms CrosswordStripes.stripe_four
#print axioms CrosswordStripes.transition_count
#print axioms CrosswordStripes.stripe_count
#print axioms CrosswordStripes.clip_sum
#print axioms CrosswordUpper.trim_loss
#print axioms CrosswordUpper.pair_cover
#print axioms CrosswordUpper.pair_capacity
#print axioms CrosswordUpper.pair_sum
#print axioms CrosswordUpper.disjoint_pairs
#print axioms CrosswordUpper.pair_charge
#print axioms CrosswordUpper.charged
#print axioms CrosswordUpper.missing
#print axioms CrosswordUpper.partition_cost
#print axioms CrosswordUpper.upper
#print axioms CrosswordPattern.inverse_iff
#print axioms CrosswordPattern.row_eq
#print axioms CrosswordPattern.column_eq
#print axioms CrosswordPattern.valid_lengths
#print axioms CrosswordPattern.half_turn
#print axioms CrosswordPattern.row_count
#print axioms CrosswordPattern.column_count
#print axioms CrosswordPattern.one_direction
#print axioms CrosswordPattern.grid_score
#print axioms CrosswordEquality.equality_budget
#print axioms CrosswordEquality.middle_profile
#print axioms CrosswordEquality.middle_deficit
#print axioms CrosswordEquality.pair_profile
#print axioms CrosswordEquality.outer_profile
#print axioms CrosswordEquality.maximal_columns
#print axioms CrosswordConnected.clear_neighbors
#print axioms CrosswordConnected.common_column
#print axioms CrosswordConnected.core_connected
#print axioms CrosswordConnected.embed_link
#print axioms CrosswordConnected.fiber
#print axioms CrosswordConnected.to_core
#print axioms CrosswordConnected.connected
#print axioms CrosswordConnected.admissible
#print axioms FourLetterCrosswords.maximum
#print axioms FourLetterCrosswords.relaxed_maximum
#print axioms FourLetterCrosswords.thirty_five
#print axioms FourLetterCrosswords.conjecture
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
