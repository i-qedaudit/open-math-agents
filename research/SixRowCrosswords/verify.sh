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
  SixColumnShape
  SixCrossings
  SixPairs
  SixSaturated
  SixReversal
  SixTotals
  SixInterior
  SixTight
  SixUpper
  FerlandHoles
  SixMarks
  FerlandColumns
  SixConnected
  SixConstruction
  SixFinite
  SixExceptions
  SixRowCrosswords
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
import SixColumnShape
import SixCrossings
import SixPairs
import SixSaturated
import SixReversal
import SixTotals
import SixInterior
import SixTight
import SixUpper
import FerlandHoles
import SixMarks
import FerlandColumns
import SixConnected
import SixConstruction
import SixFinite
import SixExceptions
import SixRowCrosswords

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
#print axioms SixColumnShape.covering
#print axioms SixColumnShape.convex
#print axioms SixColumnShape.bottom_triple
#print axioms SixColumnShape.top_triple
#print axioms SixCrossings.walk_crosses
#print axioms SixCrossings.board_crosses
#print axioms SixPairs.central_pair
#print axioms SixSaturated.line_cap
#print axioms SixSaturated.positions
#print axioms SixSaturated.ordinary_white
#print axioms SixSaturated.pair_black
#print axioms SixSaturated.clue_interior
#print axioms SixReversal.adjacent_card
#print axioms SixReversal.ends_card
#print axioms SixReversal.rev_count
#print axioms SixReversal.count_congr
#print axioms SixReversal.paired
#print axioms SixTotals.rows
#print axioms SixTotals.down
#print axioms SixTotals.row_cap
#print axioms SixTotals.plain_upper
#print axioms SixTotals.away
#print axioms SixTotals.white_line
#print axioms SixInterior.sum_ink
#print axioms SixInterior.block_bound
#print axioms SixInterior.central_runs
#print axioms SixTight.tight_color
#print axioms SixTight.separator_live
#print axioms SixTight.central_white
#print axioms SixTight.inner_not_sat
#print axioms SixTight.tight_upper
#print axioms SixUpper.four_upper
#print axioms SixUpper.upper
#print axioms FerlandHoles.starts_eq
#print axioms FerlandHoles.profile
#print axioms SixMarks.monotone_gap
#print axioms SixMarks.mark_mono
#print axioms SixMarks.mark_inj
#print axioms SixMarks.mark_room
#print axioms SixMarks.reflected
#print axioms SixMarks.separation
#print axioms SixMarks.mem_marks
#print axioms SixMarks.reflected_mem
#print axioms SixMarks.apart
#print axioms SixMarks.profile
#print axioms FerlandColumns.band_profile
#print axioms FerlandColumns.column_chain
#print axioms SixConnected.by_columns
#print axioms SixConstruction.row_eq
#print axioms SixConstruction.column
#print axioms SixConstruction.reflect_color
#print axioms SixConstruction.symmetric
#print axioms SixConstruction.bridge
#print axioms SixConstruction.rules
#print axioms SixConstruction.score
#print axioms SixConstruction.baseline
#print axioms SixFinite.line_ok
#print axioms SixFinite.certify
#print axioms SixExceptions.width_3
#print axioms SixExceptions.width_4
#print axioms SixExceptions.width_7
#print axioms SixExceptions.width_8
#print axioms SixExceptions.width_12
#print axioms SixExceptions.width_16
#print axioms SixExceptions.width_20
#print axioms SixRowCrosswords.attained
#print axioms SixRowCrosswords.exact_six_rows
#print axioms SixRowCrosswords.transpose_scores
#print axioms SixRowCrosswords.exact_six_columns
#print axioms SixRowCrosswords.from_twenty_one
#print axioms SixRowCrosswords.six_by_twenty
#print axioms SixRowCrosswords.six_by_twenty_one
#print axioms SixRowCrosswords.six_by_fifty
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
