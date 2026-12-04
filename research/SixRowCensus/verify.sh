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
python3 - "$source_dir" "$build_dir" <<'COMPILE'
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading

source, build = map(Path, sys.argv[1:])
paths = '''
../WeakCrosswordMaximum/WeakLines.lean
../RectangularCrosswords/RectResidues.lean
../RectangularCrosswords/RectLines.lean
../WeakCrosswordMaximum/WeakGrid.lean
../RectangularCrosswords/RectGrid.lean
../FerlandRectangles/FerlandWalks.lean
../FerlandRectangles/FerlandBounds.lean
../MinimumBlackSquares/BlackBands.lean
../MinimumBlackSquares/BlackLower.lean
../SixRowCrosswords/SixColumnShape.lean
../SixRowCrosswords/SixCrossings.lean
../SixRowCrosswords/SixReversal.lean
../SixRowBlackSpectrum/SixBlackUpper.lean
../FerlandRectangles/FerlandColumns.lean
../SixRowCrosswords/SixConnected.lean
../SixRowBlackSpectrum/SixWhiteColumns.lean
SixRowIntervals.lean
SixRowConnectivity.lean
../SixRowCrosswords/SixPairs.lean
../SixRowCrosswords/SixSaturated.lean
../SixRowCrosswords/SixTotals.lean
../SixRowCrosswords/SixInterior.lean
../SixRowCrosswords/SixTight.lean
../SixRowCrosswords/SixUpper.lean
../FerlandRectangles/FerlandHoles.lean
../SixRowCrosswords/SixMarks.lean
../SixRowCrosswords/SixConstruction.lean
../SixRowCrosswords/SixFinite.lean
../SixRowCrosswords/SixExceptions.lean
../SixRowCrosswords/SixRowCrosswords.lean
SixRowTriples.lean
SixFoldLines.lean
SixFoldRead.lean
SixFoldStats.lean
SixFoldLayers.lean
SixFoldTable.lean
SixFoldColumns.lean
SixFoldWords.lean
SixFoldLineScore.lean
SixFoldState.lean
SixFoldCensus.lean
SixFoldArcs.lean
SixFoldPaths.lean
SixFoldSymmetry.lean
SixFoldSteps.lean
SixFoldConnections.lean
SixFoldBridge.lean
SixFoldTotals.lean
SixFoldCenterCases.lean
SixFoldCenter.lean
SixFoldAcross.lean
SixFoldRules.lean
SixFoldWeights.lean
../CrosswordRigidity/RigidityBands.lean
../CrosswordRigidity/RigidityProfile.lean
../CrosswordRigidity/RigidityProjection.lean
../CrosswordRigidity/RigidityDesign.lean
../CrosswordRigidity/RigidityFill.lean
../CrosswordRigidity/RigidityRup.lean
../CrosswordRigidity/RigidityCorners.lean
../CrosswordRigidity/RigidityClauses.lean
../CrosswordRigidity/RigidityLineClauses.lean
../CrosswordRigidity/RigidityKernel1010.lean
../CrosswordRigidity/RigidityKernel1014.lean
../CrosswordRigidity/RigidityKernel1410.lean
../CrosswordRigidity/RigidityKernel1414.lean
../CrosswordRigidity/RigidityFinite.lean
../RectangularCrosswords/RectPeriods.lean
../FerlandRectangles/FerlandPeriodic.lean
../FerlandRectangles/FerlandExpansion.lean
../FerlandRectangles/FerlandTile.lean
../FerlandRectangles/FerlandTiling.lean
../FerlandRectangles/FerlandThick.lean
../FerlandRectangles/FerlandMarks.lean
../FerlandRectangles/FerlandThin.lean
../FerlandRectangles/FerlandRectangles.lean
../CrosswordRigidity/RigidityOnly.lean
../CrosswordRigidity/RigidityDistinct.lean
../CrosswordRigidity/RigidityRuns.lean
../CrosswordRigidity/RigidityWords.lean
../CrosswordRigidity/RigidityWindows.lean
../CrosswordRigidity/RigidityPatch.lean
../CrosswordRigidity/RigidityConnected.lean
../CrosswordRigidity/RigidityCounts.lean
../CrosswordRigidity/RigidityCheaters.lean
../CrosswordRigidity/CrosswordRigidity.lean
SixFoldRealization.lean
SixFoldPictures.lean
SixFoldBuckets.lean
SixFoldTrends.lean
SixFoldDistribution.lean
SixFoldOddLayers.lean
SixFoldOddSeed.lean
SixFoldEvenLayers.lean
SixFoldEvenSeed.lean
SixFoldSteady.lean
SixFoldOddLaw.lean
SixFoldEvenLaw.lean
SixRowCensus.lean
'''.split()
modules = {}
for path in paths:
    dest = build / Path(path).name
    shutil.copyfile(source / path, dest)
    modules[dest.stem] = re.findall(r"^import (\w+)", dest.read_text(), re.M)
order = TopologicalSorter({m: [d for d in deps if d in modules] for m, deps in modules.items()})
order.prepare()
large_kernel_check = threading.Lock()
def compile_one(module):
    args = ["lean", "-j", "2", "-DwarningAsError=true", "-R", str(build),
            "-o", str(build / (module + ".olean")), str(build / (module + ".lean"))]
    if module in {"SixFoldOddLayers", "SixFoldEvenLayers", "SixFoldCenterCases", "RigidityPatch"}:
        with large_kernel_check:
            subprocess.run(args, check=True)
    else:
        subprocess.run(args, check=True)
with ThreadPoolExecutor(max_workers=2) as pool:
    pending = {}
    while order.is_active():
        for module in order.get_ready():
            pending[pool.submit(compile_one, module)] = module
        done, _ = wait(pending, return_when=FIRST_COMPLETED)
        for future in done:
            future.result()
            order.done(pending.pop(future))
COMPILE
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
import SixColumnShape
import SixCrossings
import SixReversal
import SixBlackUpper
import FerlandColumns
import SixConnected
import SixWhiteColumns
import SixRowIntervals
import SixRowConnectivity
import SixPairs
import SixSaturated
import SixTotals
import SixInterior
import SixTight
import SixUpper
import FerlandHoles
import SixMarks
import SixConstruction
import SixFinite
import SixExceptions
import SixRowCrosswords
import SixRowTriples
import SixFoldLines
import SixFoldRead
import SixFoldStats
import SixFoldLayers
import SixFoldTable
import SixFoldColumns
import SixFoldWords
import SixFoldLineScore
import SixFoldState
import SixFoldCensus
import SixFoldArcs
import SixFoldPaths
import SixFoldSymmetry
import SixFoldSteps
import SixFoldConnections
import SixFoldBridge
import SixFoldTotals
import SixFoldCenterCases
import SixFoldCenter
import SixFoldAcross
import SixFoldRules
import SixFoldWeights
import RigidityBands
import RigidityProfile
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
import FerlandMarks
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
import SixFoldRealization
import SixFoldPictures
import SixFoldBuckets
import SixFoldTrends
import SixFoldDistribution
import SixFoldOddLayers
import SixFoldOddSeed
import SixFoldEvenLayers
import SixFoldEvenSeed
import SixFoldSteady
import SixFoldOddLaw
import SixFoldEvenLaw
import SixRowCensus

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
#print axioms SixColumnShape.covering
#print axioms SixColumnShape.convex
#print axioms SixColumnShape.bottom_triple
#print axioms SixColumnShape.top_triple
#print axioms SixCrossings.walk_crosses
#print axioms SixCrossings.board_crosses
#print axioms SixReversal.adjacent_card
#print axioms SixReversal.ends_card
#print axioms SixReversal.rev_count
#print axioms SixReversal.count_congr
#print axioms SixReversal.paired
#print axioms SixBlackUpper.account
#print axioms SixBlackUpper.at_least_three
#print axioms SixBlackUpper.row_max
#print axioms SixBlackUpper.pair_black
#print axioms SixBlackUpper.bridge_bound
#print axioms SixBlackUpper.black_upper
#print axioms FerlandColumns.band_profile
#print axioms FerlandColumns.column_chain
#print axioms SixConnected.by_columns
#print axioms SixWhiteColumns.mask_table
#print axioms SixWhiteColumns.line_test
#print axioms SixWhiteColumns.one
#print axioms SixWhiteColumns.intersections
#print axioms SixRowIntervals.column_shape
#print axioms SixRowIntervals.occupied
#print axioms SixRowIntervals.join
#print axioms SixRowIntervals.minimum_iff
#print axioms SixRowIntervals.count_iff
#print axioms SixRowConnectivity.vertical_walk
#print axioms SixRowConnectivity.connection
#print axioms SixPairs.central_pair
#print axioms SixSaturated.line_cap
#print axioms SixSaturated.positions
#print axioms SixSaturated.ordinary_white
#print axioms SixSaturated.pair_black
#print axioms SixSaturated.clue_interior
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
#print axioms SixRowTriples.cover_iff
#print axioms SixRowTriples.min_reverse
#print axioms SixRowTriples.rotated
#print axioms SixRowTriples.columns_iff
#print axioms SixRowTriples.rules_iff
#print axioms SixRowTriples.reconstruction
#print axioms SixRowTriples.clue_count
#print axioms SixFoldLines.age_append
#print axioms SixFoldLines.passed_append
#print axioms SixFoldLines.legal_append
#print axioms SixFoldLines.reverse_seam
#print axioms SixFoldLines.even_seam
#print axioms SixFoldLines.odd_seam
#print axioms SixFoldLines.cap_long
#print axioms SixFoldLines.cap_both
#print axioms SixFoldLines.cap_center
#print axioms SixFoldLines.from_left
#print axioms SixFoldRead.cell_cons
#print axioms SixFoldRead.prior_cons
#print axioms SixFoldRead.needed
#print axioms SixFoldRead.inspect
#print axioms SixFoldRead.before
#print axioms SixFoldRead.in_range
#print axioms SixFoldRead.minimum
#print axioms SixFoldRead.sum_starts
#print axioms SixFoldRead.count
#print axioms SixFoldStats.coefficient_add
#print axioms SixFoldStats.coefficient_pad
#print axioms SixFoldStats.pad_comm
#print axioms SixFoldStats.travel_aligned
#print axioms SixFoldStats.merge_aligned
#print axioms SixFoldStats.certifies_sound
#print axioms SixFoldLayers.collect_agrees
#print axioms SixFoldLayers.advance_agrees
#print axioms SixFoldLayers.forever
#print axioms SixFoldLayers.checked_sound
#print axioms SixFoldColumns.dimensions
#print axioms SixFoldColumns.all_transitions
#print axioms SixFoldWords.encodes
#print axioms SixFoldWords.decodes
#print axioms SixFoldWords.rotate_small
#print axioms SixFoldWords.rotate_color
#print axioms SixFoldWords.rotate_twice
#print axioms SixFoldWords.in_palette
#print axioms SixFoldWords.read_cell
#print axioms SixFoldWords.encode_length
#print axioms SixFoldWords.get_encoded
#print axioms SixFoldWords.encode_color
#print axioms SixFoldWords.from_masks
#print axioms SixFoldWords.right_row
#print axioms SixFoldWords.folded_row
#print axioms SixFoldLineScore.toggle_comm
#print axioms SixFoldLineScore.changes_append
#print axioms SixFoldLineScore.last_append
#print axioms SixFoldLineScore.between_append
#print axioms SixFoldLineScore.reverse
#print axioms SixFoldLineScore.closed_pair
#print axioms SixFoldLineScore.closed_center
#print axioms SixFoldLineScore.up_down
#print axioms SixFoldLineScore.twice_count
#print axioms SixFoldState.append_scan
#print axioms SixFoldState.advance_small
#print axioms SixFoldState.digits
#print axioms SixFoldState.age_updated
#print axioms SixFoldState.age_suffix
#print axioms SixFoldState.last_white
#print axioms SixFoldState.state_small
#print axioms SixFoldState.state_empty
#print axioms SixFoldState.last_color
#print axioms SixFoldCensus.height_merge
#print axioms SixFoldCensus.contribution_merge
#print axioms SixFoldCensus.empty
#print axioms SixFoldCensus.append
#print axioms SixFoldCensus.single
#print axioms SixFoldCensus.shift
#print axioms SixFoldCensus.terminal_records
#print axioms SixFoldCensus.collect_records
#print axioms SixFoldCensus.statistics
#print axioms SixFoldArcs.table
#print axioms SixFoldArcs.legal_mask
#print axioms SixFoldArcs.possible_iff
#print axioms SixFoldArcs.distinct
#print axioms SixFoldArcs.centered_option
#print axioms SixFoldArcs.close_iff
#print axioms SixFoldArcs.close_distinct
#print axioms SixFoldPaths.recognize
#print axioms SixFoldPaths.prepend_injective
#print axioms SixFoldPaths.distinct_paths
#print axioms SixFoldSymmetry.folded_width
#print axioms SixFoldSymmetry.read_right
#print axioms SixFoldSymmetry.right_append
#print axioms SixFoldSymmetry.twice
#print axioms SixFoldSymmetry.middle_fixed
#print axioms SixFoldSymmetry.fixed
#print axioms SixFoldSymmetry.at_fixed
#print axioms SixFoldSymmetry.grid_turn
#print axioms SixFoldSymmetry.encode_turn
#print axioms SixFoldSymmetry.recover
#print axioms SixFoldSymmetry.take_left
#print axioms SixFoldSymmetry.mid_mask
#print axioms SixFoldSteps.small
#print axioms SixFoldSteps.row_member
#print axioms SixFoldSteps.overlap_iff
#print axioms SixFoldSteps.closed_iff
#print axioms SixFoldSteps.move
#print axioms SixFoldSteps.join_snoc
#print axioms SixFoldSteps.prefix_iff
#print axioms SixFoldConnections.midpoint
#print axioms SixFoldBridge.adjacent
#print axioms SixFoldBridge.left_read
#print axioms SixFoldBridge.next_read
#print axioms SixFoldBridge.last_read
#print axioms SixFoldBridge.left_links
#print axioms SixFoldBridge.col_eq
#print axioms SixFoldBridge.center_bridges
#print axioms SixFoldTotals.total_add
#print axioms SixFoldTotals.total_rev
#print axioms SixFoldTotals.total_congr
#print axioms SixFoldTotals.total_range
#print axioms SixFoldTotals.sum_word
#print axioms SixFoldTotals.countP_eq
#print axioms SixFoldTotals.change_weight
#print axioms SixFoldTotals.delta_add
#print axioms SixFoldTotals.route_append
#print axioms SixFoldTotals.prefix_score
#print axioms SixFoldTotals.full_score
#print axioms SixFoldCenterCases.center_cases
#print axioms SixFoldCenter.center_check
#print axioms SixFoldCenter.contact_iff
#print axioms SixFoldCenter.ending
#print axioms SixFoldCenter.row_rules
#print axioms SixFoldAcross.even_close
#print axioms SixFoldAcross.seam_even
#print axioms SixFoldAcross.twice_across
#print axioms SixFoldAcross.even_across
#print axioms SixFoldAcross.odd_across
#print axioms SixFoldRules.columns
#print axioms SixFoldRules.rot_allowed
#print axioms SixFoldRules.folded_allowed
#print axioms SixFoldRules.all_small
#print axioms SixFoldRules.equivalence
#print axioms SixFoldRules.center_name
#print axioms SixFoldWeights.ink_total
#print axioms SixFoldWeights.board_ink
#print axioms SixFoldWeights.reflected_sum
#print axioms SixFoldWeights.folded_sum
#print axioms SixFoldWeights.black_pairs
#print axioms SixFoldWeights.down_clues
#print axioms SixFoldWeights.folded_down
#print axioms RigidityBands.ordered_offsets
#print axioms RigidityBands.fixed_between
#print axioms RigidityProfile.Profile.ordered
#print axioms RigidityProfile.exists_profile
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
#print axioms FerlandMarks.mark_mono
#print axioms FerlandMarks.mark_inj
#print axioms FerlandMarks.mark_room
#print axioms FerlandMarks.mark_reflect
#print axioms FerlandMarks.different_rows
#print axioms FerlandMarks.mem_marks
#print axioms FerlandMarks.reflected_mem
#print axioms FerlandMarks.apart
#print axioms FerlandMarks.row_profile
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
#print axioms SixFoldRealization.start_code
#print axioms SixFoldRealization.accepted
#print axioms SixFoldRealization.small_left
#print axioms SixFoldRealization.board_score
#print axioms SixFoldRealization.sound
#print axioms SixFoldRealization.bounded_congr
#print axioms SixFoldPictures.all_encoded
#print axioms SixFoldPictures.complete
#print axioms SixFoldPictures.encode_congr
#print axioms SixFoldPictures.injective
#print axioms SixFoldBuckets.select_count
#print axioms SixFoldBuckets.black_count
#print axioms SixFoldBuckets.all_even
#print axioms SixFoldBuckets.partition
#print axioms SixFoldBuckets.total_as_sum
#print axioms SixFoldTrends.slide_comp
#print axioms SixFoldTrends.pointwise
#print axioms SixFoldTrends.forecast
#print axioms SixFoldTrends.explicit
#print axioms SixFoldTrends.explicit_score
#print axioms SixFoldDistribution.sum_coeff
#print axioms SixFoldDistribution.sum_slide
#print axioms SixFoldDistribution.from_weight
#print axioms SixFoldDistribution.from_literal
#print axioms SixFoldDistribution.support
#print axioms SixFoldOddLayers.check0
#print axioms SixFoldOddLayers.check1
#print axioms SixFoldOddLayers.check2
#print axioms SixFoldOddLayers.check3
#print axioms SixFoldOddLayers.check4
#print axioms SixFoldOddLayers.check5
#print axioms SixFoldOddLayers.check6
#print axioms SixFoldOddLayers.check7
#print axioms SixFoldOddLayers.check8
#print axioms SixFoldOddLayers.check9
#print axioms SixFoldOddLayers.check10
#print axioms SixFoldOddLayers.check11
#print axioms SixFoldOddLayers.check12
#print axioms SixFoldOddLayers.check13
#print axioms SixFoldOddLayers.check14
#print axioms SixFoldOddLayers.level0
#print axioms SixFoldOddLayers.level1
#print axioms SixFoldOddLayers.level2
#print axioms SixFoldOddLayers.level3
#print axioms SixFoldOddLayers.level4
#print axioms SixFoldOddLayers.level5
#print axioms SixFoldOddLayers.level6
#print axioms SixFoldOddLayers.level7
#print axioms SixFoldOddLayers.level8
#print axioms SixFoldOddLayers.level9
#print axioms SixFoldOddLayers.level10
#print axioms SixFoldOddLayers.level11
#print axioms SixFoldOddLayers.level12
#print axioms SixFoldOddLayers.level13
#print axioms SixFoldOddLayers.level14
#print axioms SixFoldOddSeed.seed
#print axioms SixFoldEvenLayers.check0
#print axioms SixFoldEvenLayers.check1
#print axioms SixFoldEvenLayers.check2
#print axioms SixFoldEvenLayers.check3
#print axioms SixFoldEvenLayers.check4
#print axioms SixFoldEvenLayers.check5
#print axioms SixFoldEvenLayers.check6
#print axioms SixFoldEvenLayers.check7
#print axioms SixFoldEvenLayers.check8
#print axioms SixFoldEvenLayers.check9
#print axioms SixFoldEvenLayers.check10
#print axioms SixFoldEvenLayers.check11
#print axioms SixFoldEvenLayers.check12
#print axioms SixFoldEvenLayers.check13
#print axioms SixFoldEvenLayers.check14
#print axioms SixFoldEvenLayers.check15
#print axioms SixFoldEvenLayers.check16
#print axioms SixFoldEvenLayers.check17
#print axioms SixFoldEvenLayers.check18
#print axioms SixFoldEvenLayers.check19
#print axioms SixFoldEvenLayers.level0
#print axioms SixFoldEvenLayers.level1
#print axioms SixFoldEvenLayers.level2
#print axioms SixFoldEvenLayers.level3
#print axioms SixFoldEvenLayers.level4
#print axioms SixFoldEvenLayers.level5
#print axioms SixFoldEvenLayers.level6
#print axioms SixFoldEvenLayers.level7
#print axioms SixFoldEvenLayers.level8
#print axioms SixFoldEvenLayers.level9
#print axioms SixFoldEvenLayers.level10
#print axioms SixFoldEvenLayers.level11
#print axioms SixFoldEvenLayers.level12
#print axioms SixFoldEvenLayers.level13
#print axioms SixFoldEvenLayers.level14
#print axioms SixFoldEvenLayers.level15
#print axioms SixFoldEvenLayers.level16
#print axioms SixFoldEvenLayers.level17
#print axioms SixFoldEvenLayers.level18
#print axioms SixFoldEvenLayers.level19
#print axioms SixFoldEvenSeed.seed
#print axioms SixFoldSteady.odd_family
#print axioms SixFoldSteady.even_family
#print axioms SixFoldOddLaw.progression
#print axioms SixFoldOddLaw.initial_grid
#print axioms SixFoldOddLaw.second_grid
#print axioms SixFoldOddLaw.histogram
#print axioms SixFoldOddLaw.score
#print axioms SixFoldOddLaw.totals
#print axioms SixFoldOddLaw.width3
#print axioms SixFoldOddLaw.width7
#print axioms SixFoldOddLaw.width11
#print axioms SixFoldOddLaw.width15
#print axioms SixFoldOddLaw.width19
#print axioms SixFoldEvenLaw.progression
#print axioms SixFoldEvenLaw.initial_grid
#print axioms SixFoldEvenLaw.second_grid
#print axioms SixFoldEvenLaw.histogram
#print axioms SixFoldEvenLaw.score
#print axioms SixFoldEvenLaw.totals
#print axioms SixFoldEvenLaw.width4
#print axioms SixFoldEvenLaw.width8
#print axioms SixFoldEvenLaw.width12
#print axioms SixFoldEvenLaw.width16
#print axioms SixFoldEvenLaw.width20
#print axioms SixFoldEvenLaw.width24
#print axioms SixFoldEvenLaw.width28
#print axioms SixRowCensus.odd_distribution
#print axioms SixRowCensus.odd_count
#print axioms SixRowCensus.odd_spectrum
#print axioms SixRowCensus.even_distribution
#print axioms SixRowCensus.even_count
#print axioms SixRowCensus.even_spectrum
#print axioms SixRowCensus.width3
#print axioms SixRowCensus.width4
#print axioms SixRowCensus.width7
#print axioms SixRowCensus.width8
#print axioms SixRowCensus.width11
#print axioms SixRowCensus.width12
#print axioms SixRowCensus.width15
#print axioms SixRowCensus.width16
#print axioms SixRowCensus.width19
#print axioms SixRowCensus.width20
#print axioms SixRowCensus.width24
#print axioms SixRowCensus.width28
#print axioms SixRowCensus.initial_values
#print axioms SixRowCensus.every_width
#print axioms SixRowCensus.profile_positive
#print axioms SixRowCensus.black_squares
#print axioms SixRowCensus.multiplicity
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
