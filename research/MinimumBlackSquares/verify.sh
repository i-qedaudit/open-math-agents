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
  RectLines
  WeakGrid
  RectGrid
  FerlandWalks
  FerlandBounds
  BlackBands
  BlackLower
  RectPeriods
  FerlandPeriodic
  FerlandExpansion
  FerlandTile
  FerlandTiling
  FerlandThick
  FerlandHoles
  FerlandMarks
  FerlandColumns
  FerlandThin
  FerlandRectangles
  BlackWitness
  MinimumBlackSquares
)
for module in "${modules[@]}"; do
  case "$module" in
    Ferland*) source_path="$source_dir/../FerlandRectangles/$module.lean" ;;
    Rect*) source_path="$source_dir/../RectangularCrosswords/$module.lean" ;;
    Weak*) source_path="$source_dir/../WeakCrosswordMaximum/$module.lean" ;;
    *) source_path="$source_dir/$module.lean" ;;
  esac
  cp -- "$source_path" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import WeakLines
import RectResidues
import RectLines
import WeakGrid
import RectGrid
import FerlandWalks
import FerlandBounds
import BlackBands
import BlackLower
import RectPeriods
import FerlandPeriodic
import FerlandExpansion
import FerlandTile
import FerlandTiling
import FerlandThick
import FerlandHoles
import FerlandMarks
import FerlandColumns
import FerlandThin
import FerlandRectangles
import BlackWitness
import MinimumBlackSquares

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
#print axioms RectLines.spaced
#print axioms RectLines.ordered
#print axioms RectLines.count_bound
#print axioms RectLines.maximal_color
#print axioms RectLines.white_ends
#print axioms WeakGrid.mem_maxima
#print axioms WeakGrid.legal_transpose
#print axioms WeakGrid.totalCost_transpose
#print axioms WeakGrid.score_cost
#print axioms WeakGrid.positive_deficit
#print axioms WeakGrid.max_entry
#print axioms WeakGrid.same_residue
#print axioms WeakGrid.alignment
#print axioms RectGrid.eligible_three
#print axioms RectGrid.mem_maxima
#print axioms RectGrid.legal_transpose
#print axioms RectGrid.cost_transpose
#print axioms RectGrid.score_cost
#print axioms RectGrid.loss_pos
#print axioms RectGrid.max_entry
#print axioms RectGrid.same_residue
#print axioms RectGrid.alignment
#print axioms FerlandWalks.adjacent_symm
#print axioms FerlandWalks.adjacent_swap
#print axioms FerlandWalks.Walk.finish
#print axioms FerlandWalks.Walk.append
#print axioms FerlandWalks.Walk.reverse
#print axioms FerlandWalks.Walk.map
#print axioms FerlandWalks.connected_of_anchor
#print axioms FerlandWalks.segment
#print axioms FerlandWalks.horizontal
#print axioms FerlandWalks.vertical
#print axioms FerlandBounds.rules_transpose
#print axioms FerlandBounds.line_bound
#print axioms FerlandBounds.upper
#print axioms FerlandBounds.attains
#print axioms BlackBands.dim_side
#print axioms BlackBands.edge_bound
#print axioms BlackBands.index_bound
#print axioms BlackBands.inner_sum
#print axioms BlackBands.edge_sum
#print axioms BlackBands.partition
#print axioms BlackBands.has_black
#print axioms BlackBands.band_lower
#print axioms BlackBands.inside_lower
#print axioms BlackLower.minimum_symmetric
#print axioms BlackLower.cells_transpose
#print axioms BlackLower.count_le
#print axioms BlackLower.row_le
#print axioms BlackLower.saturated
#print axioms BlackLower.split_cells
#print axioms BlackLower.lower
#print axioms RectPeriods.periodic_sum
#print axioms RectPeriods.residue_count
#print axioms FerlandPeriodic.stripe_start
#print axioms FerlandPeriodic.stripe_minimum
#print axioms FerlandPeriodic.stripe_count
#print axioms FerlandExpansion.middle
#print axioms FerlandExpansion.clip_bound
#print axioms FerlandExpansion.fiber
#print axioms FerlandExpansion.mirror
#print axioms FerlandExpansion.expand_symmetric
#print axioms FerlandExpansion.expand_connected
#print axioms FerlandTile.phase_bound
#print axioms FerlandTile.inverse_bound
#print axioms FerlandTile.inverse_color
#print axioms FerlandTile.color_period
#print axioms FerlandTile.core_turn
#print axioms FerlandTile.tile_descent
#print axioms FerlandTile.tile_walk
#print axioms FerlandTiling.translated
#print axioms FerlandTiling.anchors
#print axioms FerlandTiling.core_connected
#print axioms FerlandThick.dimension
#print axioms FerlandThick.core_size
#print axioms FerlandThick.row_eq
#print axioms FerlandThick.col_eq
#print axioms FerlandThick.thick_rules
#print axioms FerlandThick.thick_score
#print axioms FerlandHoles.starts_eq
#print axioms FerlandHoles.profile
#print axioms FerlandMarks.mark_mono
#print axioms FerlandMarks.mark_inj
#print axioms FerlandMarks.mark_room
#print axioms FerlandMarks.mark_reflect
#print axioms FerlandMarks.different_rows
#print axioms FerlandMarks.mem_marks
#print axioms FerlandMarks.reflected_mem
#print axioms FerlandMarks.apart
#print axioms FerlandMarks.row_profile
#print axioms FerlandColumns.band_profile
#print axioms FerlandColumns.column_chain
#print axioms FerlandThin.row_eq
#print axioms FerlandThin.col_eq
#print axioms FerlandThin.col_live
#print axioms FerlandThin.legal
#print axioms FerlandThin.reflect_color
#print axioms FerlandThin.turn
#print axioms FerlandThin.col_interval
#print axioms FerlandThin.bridge
#print axioms FerlandThin.connected
#print axioms FerlandThin.thin_rules
#print axioms FerlandThin.thin_score
#print axioms FerlandRectangles.transpose_clues
#print axioms FerlandRectangles.construction
#print axioms FerlandRectangles.greatest
#print axioms FerlandRectangles.target_formula
#print axioms FerlandRectangles.exact_rectangle
#print axioms FerlandRectangles.six_by_ten
#print axioms FerlandRectangles.ten_by_fourteen
#print axioms FerlandRectangles.fourteen_by_twenty_two
#print axioms BlackWitness.clip_index
#print axioms BlackWitness.clip_edge
#print axioms BlackWitness.stripe_band
#print axioms BlackWitness.white_corner
#print axioms BlackWitness.thick_count
#print axioms BlackWitness.thin_row
#print axioms BlackWitness.thin_count
#print axioms MinimumBlackSquares.witness
#print axioms MinimumBlackSquares.least
#print axioms MinimumBlackSquares.area
#print axioms MinimumBlackSquares.exact_rectangle
#print axioms MinimumBlackSquares.exact_square
#print axioms MinimumBlackSquares.ten_by_ten
#print axioms MinimumBlackSquares.eighteen_by_eighteen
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
