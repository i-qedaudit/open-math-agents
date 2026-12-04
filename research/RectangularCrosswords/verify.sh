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
  RectResidues
  WeakGrid
  WeakCapacity
  RectLines
  RectPeriods
  RectGrid
  RectStripes
  RectCapacity
  RectSurplus
  RectStripeCount
  RectBoundary
  RectConstruction
  RectCharges
  RectCritical
  RectUpper
  RectangularCrosswords
)
for module in "${modules[@]}"; do
  case "$module" in
    Weak*) source_path="$source_dir/../WeakCrosswordMaximum/$module.lean" ;;
    *) source_path="$source_dir/$module.lean" ;;
  esac
  cp -- "$source_path" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import WeakLines
import RectResidues
import WeakGrid
import WeakCapacity
import RectLines
import RectPeriods
import RectGrid
import RectStripes
import RectCapacity
import RectSurplus
import RectStripeCount
import RectBoundary
import RectConstruction
import RectCharges
import RectCritical
import RectUpper
import RectangularCrosswords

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
#print axioms RectResidues.block_residue
#print axioms RectResidues.split_index
#print axioms RectResidues.quotient_le
#print axioms RectResidues.mem_separators
#print axioms RectResidues.mem_ordinary
#print axioms RectResidues.separator_image
#print axioms RectResidues.separator_card
#print axioms RectResidues.separator_subset
#print axioms RectResidues.ordinary_card
#print axioms RectResidues.same_separated
#print axioms RectResidues.near_ordinary
#print axioms WeakGrid.mem_maxima
#print axioms WeakGrid.legal_transpose
#print axioms WeakGrid.totalCost_transpose
#print axioms WeakGrid.score_cost
#print axioms WeakGrid.positive_deficit
#print axioms WeakGrid.max_entry
#print axioms WeakGrid.same_residue
#print axioms WeakGrid.alignment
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
#print axioms RectLines.spaced
#print axioms RectLines.ordered
#print axioms RectLines.count_bound
#print axioms RectLines.maximal_color
#print axioms RectLines.white_ends
#print axioms RectPeriods.periodic_sum
#print axioms RectPeriods.residue_count
#print axioms RectGrid.eligible_three
#print axioms RectGrid.mem_maxima
#print axioms RectGrid.legal_transpose
#print axioms RectGrid.cost_transpose
#print axioms RectGrid.score_cost
#print axioms RectGrid.loss_pos
#print axioms RectGrid.max_entry
#print axioms RectGrid.same_residue
#print axioms RectGrid.alignment
#print axioms RectStripes.dimension
#print axioms RectStripes.left_clip
#print axioms RectStripes.middle_clip
#print axioms RectStripes.right_clip
#print axioms RectStripes.start_iff
#print axioms RectStripes.stripe_minimum
#print axioms RectCapacity.window_card
#print axioms RectCapacity.marks_lower
#print axioms RectCapacity.aligned_marks
#print axioms RectCapacity.windows_disjoint
#print axioms RectCapacity.windows_white
#print axioms RectCapacity.windows_size
#print axioms RectCapacity.white_capacity
#print axioms RectCapacity.sum_marks
#print axioms RectCapacity.exterior_capacity
#print axioms RectCapacity.no_aligned_start
#print axioms RectCapacity.exterior_room
#print axioms RectCapacity.tight_blacks
#print axioms RectSurplus.fits_zero
#print axioms RectSurplus.fits_separators
#print axioms RectSurplus.balance
#print axioms RectSurplus.ordinary_base
#print axioms RectSurplus.add_extras
#print axioms RectStripeCount.stripe_count
#print axioms RectStripeCount.clip_sum
#print axioms RectStripeCount.zero_indices
#print axioms RectBoundary.previous_mul
#print axioms RectBoundary.end_intervals
#print axioms RectBoundary.boundary_pattern
#print axioms RectConstruction.phase_lt
#print axioms RectConstruction.phase_comm
#print axioms RectConstruction.phase_one
#print axioms RectConstruction.transpose_grid
#print axioms RectConstruction.row_eq
#print axioms RectConstruction.grid_legal
#print axioms RectConstruction.row_count
#print axioms RectConstruction.row_total
#print axioms RectConstruction.grid_score
#print axioms RectCharges.span_sum
#print axioms RectCharges.special_nonmax
#print axioms RectCharges.forced_black
#print axioms RectCharges.forced_subset
#print axioms RectCharges.min_separator
#print axioms RectCharges.exterior_charge
#print axioms RectCharges.empty_rows
#print axioms RectCharges.special_only
#print axioms RectCritical.faulty_count
#print axioms RectCritical.clean_exists
#print axioms RectCritical.boundary_excess
#print axioms RectCritical.enough_boundary
#print axioms RectCritical.critical
#print axioms RectUpper.outside_cost
#print axioms RectUpper.total_deficit
#print axioms RectUpper.upper
#print axioms RectangularCrosswords.attained
#print axioms RectangularCrosswords.greatest
#print axioms RectangularCrosswords.side_formula
#print axioms RectangularCrosswords.exact_rectangle
#print axioms RectangularCrosswords.two_letter_example
#print axioms RectangularCrosswords.four_letter_example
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
