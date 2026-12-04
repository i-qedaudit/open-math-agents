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
  WeakLines
  WeakCapacity
  WeakGrid
  WeakStripes
  WeakBoundary
  WeakSurplus
  WeakConstruction
  WeakCharges
  WeakCritical
  WeakUpper
  WeakCrosswordMaximum
)
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import WeakLines
import WeakCapacity
import WeakGrid
import WeakStripes
import WeakBoundary
import WeakSurplus
import WeakConstruction
import WeakCharges
import WeakCritical
import WeakUpper
import WeakCrosswordMaximum

#print axioms WeakLines.mem_starts
#print axioms WeakLines.periodic_sum
#print axioms WeakLines.mem_special
#print axioms WeakLines.mem_ordinary
#print axioms WeakLines.special_card
#print axioms WeakLines.ordinary_card
#print axioms WeakLines.color_partition
#print axioms WeakLines.spaced
#print axioms WeakLines.positions
#print axioms WeakLines.count_le
#print axioms WeakLines.maximal_color
#print axioms WeakCapacity.triple_card
#print axioms WeakCapacity.mark_card
#print axioms WeakCapacity.three_marks
#print axioms WeakCapacity.triples_disjoint
#print axioms WeakCapacity.triples_white
#print axioms WeakCapacity.triples_size
#print axioms WeakCapacity.white_capacity
#print axioms WeakCapacity.clue_bound
#print axioms WeakCapacity.sum_marks
#print axioms WeakCapacity.exterior_capacity
#print axioms WeakCapacity.tight_phase
#print axioms WeakGrid.mem_maxima
#print axioms WeakGrid.legal_transpose
#print axioms WeakGrid.totalCost_transpose
#print axioms WeakGrid.score_cost
#print axioms WeakGrid.positive_deficit
#print axioms WeakGrid.max_entry
#print axioms WeakGrid.same_residue
#print axioms WeakGrid.alignment
#print axioms WeakStripes.left_clip
#print axioms WeakStripes.center_clip
#print axioms WeakStripes.right_clip
#print axioms WeakStripes.reflected_clip
#print axioms WeakStripes.start_iff
#print axioms WeakStripes.stripe_three
#print axioms WeakStripes.transition_count
#print axioms WeakStripes.stripe_count
#print axioms WeakStripes.clip_sum
#print axioms WeakBoundary.exterior_room
#print axioms WeakBoundary.tight_blacks
#print axioms WeakBoundary.near_ordinary
#print axioms WeakBoundary.white_ends
#print axioms WeakBoundary.boundary_pattern
#print axioms WeakSurplus.picked_card
#print axioms WeakSurplus.picked_special
#print axioms WeakSurplus.fits_zero
#print axioms WeakSurplus.fits_from_special
#print axioms WeakSurplus.balance
#print axioms WeakSurplus.ordinary_base
#print axioms WeakSurplus.two_extras
#print axioms WeakConstruction.phase_lt
#print axioms WeakConstruction.phase_comm
#print axioms WeakConstruction.transpose_grid
#print axioms WeakConstruction.row_eq
#print axioms WeakConstruction.grid_legal
#print axioms WeakConstruction.row_count
#print axioms WeakConstruction.row_total
#print axioms WeakConstruction.grid_score
#print axioms WeakCharges.fee_bound
#print axioms WeakCharges.fee_at
#print axioms WeakCharges.special_nonmax
#print axioms WeakCharges.forced_black
#print axioms WeakCharges.forced_subset
#print axioms WeakCharges.exterior_fits
#print axioms WeakCharges.empty_rows
#print axioms WeakCharges.special_only
#print axioms WeakCritical.faulty_count
#print axioms WeakCritical.clean_exists
#print axioms WeakCritical.boundary_excess
#print axioms WeakCritical.critical
#print axioms WeakUpper.exterior_cost
#print axioms WeakUpper.total_deficit
#print axioms WeakUpper.upper
#print axioms WeakCrosswordMaximum.attaining
#print axioms WeakCrosswordMaximum.greatest
#print axioms WeakCrosswordMaximum.ferland_pratt_7_3
#print axioms WeakCrosswordMaximum.first_beyond_table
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
