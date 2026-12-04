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
  RigidityBands
  SixColumnShape
  RigidityProfile
  BlackLower
  RigidityProjection
  RigidityDesign
  RigidityFill
  RigidityRup
  RigidityCorners
  RigidityClauses
  RigidityLineClauses
  RigidityKernel1010
  RigidityKernel1014
  RigidityKernel1410
  RigidityKernel1414
  RigidityFinite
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
  RigidityOnly
  RigidityDistinct
  RigidityRuns
  RigidityWords
  RigidityWindows
  RigidityPatch
  RigidityConnected
  RigidityCounts
  RigidityCheaters
  CrosswordRigidity
)
for module in "${modules[@]}"; do
  case "$module" in
    Black*) source_path="$source_dir/../MinimumBlackSquares/$module.lean" ;;
    Six*) source_path="$source_dir/../SixRowCrosswords/$module.lean" ;;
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
import RigidityBands
import SixColumnShape
import RigidityProfile
import BlackLower
import RigidityProjection
import RigidityDesign
import RigidityFill
import RigidityRup
import RigidityCorners
import RigidityClauses
import RigidityLineClauses
import RigidityKernel1010
import RigidityKernel1014
import RigidityKernel1410
import RigidityKernel1414
import RigidityFinite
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
import RigidityOnly
import RigidityDistinct
import RigidityRuns
import RigidityWords
import RigidityWindows
import RigidityPatch
import RigidityConnected
import RigidityCounts
import RigidityCheaters
import CrosswordRigidity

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
#print axioms RigidityBands.ordered_offsets
#print axioms RigidityBands.fixed_between
#print axioms SixColumnShape.covering
#print axioms SixColumnShape.convex
#print axioms SixColumnShape.bottom_triple
#print axioms SixColumnShape.top_triple
#print axioms RigidityProfile.Profile.ordered
#print axioms RigidityProfile.exists_profile
#print axioms BlackLower.minimum_symmetric
#print axioms BlackLower.cells_transpose
#print axioms BlackLower.count_le
#print axioms BlackLower.row_le
#print axioms BlackLower.saturated
#print axioms BlackLower.split_cells
#print axioms BlackLower.lower
#print axioms RigidityProjection.embed_one
#print axioms RigidityProjection.embed_bound
#print axioms RigidityProjection.embed_mirror
#print axioms RigidityProjection.restrict_turn
#print axioms RigidityProjection.shorten_reads
#print axioms RigidityProjection.profile_of_projection
#print axioms RigidityProjection.optimum_projection
#print axioms RigidityDesign.tag_lt
#print axioms RigidityDesign.tag_mirror
#print axioms RigidityDesign.color_turn_table
#print axioms RigidityDesign.grid_turn
#print axioms RigidityFill.front_tag
#print axioms RigidityFill.back_tag
#print axioms RigidityFill.middle_tag
#print axioms RigidityFill.embed_tag
#print axioms RigidityFill.horizontal_table
#print axioms RigidityFill.vertical_table
#print axioms RigidityFill.anchor_of_table
#print axioms RigidityFill.line_eq
#print axioms RigidityRup.subset_bit
#print axioms RigidityRup.start
#print axioms RigidityRup.forced
#print axioms RigidityRup.forced_neg
#print axioms RigidityRup.add_known
#print axioms RigidityRup.add_false
#print axioms RigidityRup.contradiction_of
#print axioms RigidityRup.chain_sound
#print axioms RigidityRup.verify_sound
#print axioms RigidityCorners.column_bound
#print axioms RigidityCorners.column_back
#print axioms RigidityCorners.column_adj
#print axioms RigidityCorners.boundary
#print axioms RigidityCorners.rim_bound
#print axioms RigidityCorners.clear_of_rules
#print axioms RigidityCorners.dim_ten
#print axioms RigidityCorners.embed_corner
#print axioms RigidityCorners.clear_projected
#print axioms RigidityClauses.encode_bits
#print axioms RigidityClauses.encode_iff
#print axioms RigidityClauses.eval_iff
#print axioms RigidityClauses.rename_valid
#print axioms RigidityLineClauses.short_table
#print axioms RigidityLineClauses.long_table
#print axioms RigidityLineClauses.fits_short
#print axioms RigidityLineClauses.fits_long
#print axioms RigidityLineClauses.clause_bound
#print axioms RigidityLineClauses.transfer
#print axioms RigidityLineClauses.clauses_of_profile
#print axioms RigidityKernel1010.conflict
#print axioms RigidityKernel1014.conflict
#print axioms RigidityKernel1410.conflict
#print axioms RigidityKernel1414.conflict
#print axioms RigidityFinite.input₁
#print axioms RigidityFinite.input₂
#print axioms RigidityFinite.input₃
#print axioms RigidityFinite.input₄
#print axioms RigidityFinite.conflict
#print axioms RigidityFinite.row_major
#print axioms RigidityFinite.coordinate_eq
#print axioms RigidityFinite.mem_borders
#print axioms RigidityFinite.boundary_valid
#print axioms RigidityFinite.projection_matches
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
#print axioms RigidityOnly.only_designs
#print axioms RigidityOnly.optimal_is_design
#print axioms RigidityDistinct.place_lt
#print axioms RigidityDistinct.place_tag
#print axioms RigidityDistinct.different_table
#print axioms RigidityDistinct.distinct
#print axioms RigidityRuns.realize
#print axioms RigidityWords.sorted_table
#print axioms RigidityWords.sample_table
#print axioms RigidityWords.row_shapes
#print axioms RigidityWords.col_shapes
#print axioms RigidityWords.repr_bound
#print axioms RigidityWords.repr_tag
#print axioms RigidityWords.repr_paint
#print axioms RigidityWords.paints
#print axioms RigidityWords.reads_paint
#print axioms RigidityWords.legal_line
#print axioms RigidityWindows.kind_lt
#print axioms RigidityWindows.size_lo
#print axioms RigidityWindows.size_hi
#print axioms RigidityWindows.in_bounds
#print axioms RigidityWindows.tag_local
#print axioms RigidityWindows.cover
#print axioms RigidityWindows.overlap
#print axioms RigidityPatch.root_white
#print axioms RigidityPatch.descent_table
#print axioms RigidityPatch.walk
#print axioms RigidityConnected.shift_edge
#print axioms RigidityConnected.local_color
#print axioms RigidityConnected.anchor_white
#print axioms RigidityConnected.through_window
#print axioms RigidityConnected.connected
#print axioms RigidityCounts.whole_cycles
#print axioms RigidityCounts.axis_split
#print axioms RigidityCounts.sum_tags
#print axioms RigidityCounts.frame_linear
#print axioms RigidityCounts.cycle_linear
#print axioms RigidityCounts.coefficients
#print axioms RigidityCounts.black_count
#print axioms RigidityCounts.multiplicities
#print axioms RigidityCheaters.change_table
#print axioms RigidityCheaters.minimal_table
#print axioms RigidityCheaters.reflection_table
#print axioms RigidityCheaters.reflection
#print axioms RigidityCheaters.normalization
#print axioms CrosswordRigidity.models_optimal
#print axioms CrosswordRigidity.classification
#print axioms CrosswordRigidity.injective
#print axioms CrosswordRigidity.cardinality
#print axioms CrosswordRigidity.exactly_thirty_two
#print axioms CrosswordRigidity.square_normal_form
#print axioms CrosswordRigidity.picture_count
#print axioms CrosswordRigidity.spectrum
#print axioms CrosswordRigidity.black_multiplicity
#print axioms CrosswordRigidity.thirty_four_square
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
