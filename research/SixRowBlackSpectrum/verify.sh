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
SixBlackUpper.lean
../FerlandRectangles/FerlandColumns.lean
../SixRowCrosswords/SixConnected.lean
SixWhiteColumns.lean
SixStripData.lean
SixStripBits.lean
SixColumnCoding.lean
SixStripSeams.lean
SixStripEndpoints.lean
../CrosswordRigidity/RigidityBands.lean
../CrosswordRigidity/RigidityProfile.lean
../CrosswordRigidity/RigidityRuns.lean
SixBandProfile.lean
../RectangularCrosswords/RectPeriods.lean
../FerlandRectangles/FerlandPeriodic.lean
../FerlandRectangles/FerlandExpansion.lean
../FerlandRectangles/FerlandTile.lean
../FerlandRectangles/FerlandTiling.lean
../FerlandRectangles/FerlandThick.lean
../FerlandRectangles/FerlandHoles.lean
../FerlandRectangles/FerlandMarks.lean
../FerlandRectangles/FerlandThin.lean
../FerlandRectangles/FerlandRectangles.lean
SixStripBoard.lean
SixStripDrawing.lean
SixStripGeometry.lean
SixReadBands.lean
SixStripExtraction.lean
SixExtractChecks.lean
SixExtractSymmetry.lean
SixStripAdmissible.lean
SixStripUniqueness.lean
SixStripTransfer.lean
SixTransferSeeds.lean
SixZeroSeam.lean
SixStripReversal.lean
SixBandWords.lean
SixWordSearch.lean
SixWordCriteria.lean
SixWordLayout.lean
SixWordWeights.lean
SixStripInk.lean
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
../CrosswordRigidity/RigidityOnly.lean
../CrosswordRigidity/RigidityDistinct.lean
../CrosswordRigidity/RigidityWords.lean
../CrosswordRigidity/RigidityWindows.lean
../CrosswordRigidity/RigidityPatch.lean
../CrosswordRigidity/RigidityConnected.lean
../CrosswordRigidity/RigidityCounts.lean
../CrosswordRigidity/RigidityCheaters.lean
../CrosswordRigidity/CrosswordRigidity.lean
SixWordPictures.lean
SixRowBlackSpectrum.lean
'''.split()
modules = {}
for path in paths:
    dest = build / Path(path).name
    shutil.copyfile(source / path, dest)
    modules[dest.stem] = re.findall(r"^import (\w+)", dest.read_text(), re.M)
order = TopologicalSorter({m: [d for d in deps if d in modules] for m, deps in modules.items()})
order.prepare()
def compile_one(module):
    args = ["lean", "-j", "2", "-DwarningAsError=true", "-R", str(build),
            "-o", str(build / (module + ".olean")), str(build / (module + ".lean"))]
    subprocess.run(args, check=True)
with ThreadPoolExecutor(max_workers=3) as pool:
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
import SixStripData
import SixStripBits
import SixColumnCoding
import SixStripSeams
import SixStripEndpoints
import RigidityBands
import RigidityProfile
import RigidityRuns
import SixBandProfile
import RectPeriods
import FerlandPeriodic
import FerlandExpansion
import FerlandTile
import FerlandTiling
import FerlandThick
import FerlandHoles
import FerlandMarks
import FerlandThin
import FerlandRectangles
import SixStripBoard
import SixStripDrawing
import SixStripGeometry
import SixReadBands
import SixStripExtraction
import SixExtractChecks
import SixExtractSymmetry
import SixStripAdmissible
import SixStripUniqueness
import SixStripTransfer
import SixTransferSeeds
import SixZeroSeam
import SixStripReversal
import SixBandWords
import SixWordSearch
import SixWordCriteria
import SixWordLayout
import SixWordWeights
import SixStripInk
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
import RigidityOnly
import RigidityDistinct
import RigidityWords
import RigidityWindows
import RigidityPatch
import RigidityConnected
import RigidityCounts
import RigidityCheaters
import CrosswordRigidity
import SixWordPictures
import SixRowBlackSpectrum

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
#print axioms SixStripData.centers_exact
#print axioms SixStripData.frames_exact
#print axioms SixStripData.band_batches
#print axioms SixStripData.bands_exact
#print axioms SixStripBits.digit_lt
#print axioms SixStripBits.palette_table
#print axioms SixStripBits.palette
#print axioms SixStripBits.no_overlap_table
#print axioms SixStripBits.overlap_table
#print axioms SixStripBits.overlap_iff
#print axioms SixStripBits.bits_zero
#print axioms SixStripBits.complement_small
#print axioms SixStripBits.complement_bit
#print axioms SixStripBits.every_black
#print axioms SixStripBits.no_hole
#print axioms SixStripBits.four_cells
#print axioms SixStripBits.band_semantics
#print axioms SixColumnCoding.column_codes
#print axioms SixColumnCoding.decode_code
#print axioms SixColumnCoding.mask_injective
#print axioms SixColumnCoding.flip_small
#print axioms SixColumnCoding.flip_palette
#print axioms SixColumnCoding.flip_twice
#print axioms SixColumnCoding.frame_bound
#print axioms SixColumnCoding.band_bound
#print axioms SixColumnCoding.digits3
#print axioms SixColumnCoding.digits4
#print axioms SixColumnCoding.reconstruct3
#print axioms SixColumnCoding.reconstruct4
#print axioms SixColumnCoding.reflect_digit
#print axioms SixColumnCoding.reflect_bit
#print axioms SixColumnCoding.reflect_small
#print axioms SixStripSeams.or_small
#print axioms SixStripSeams.subset_table
#print axioms SixStripSeams.frame_semantics
#print axioms SixStripSeams.neg_true
#print axioms SixStripSeams.neg_false
#print axioms SixStripSeams.shared_black
#print axioms SixStripSeams.starts_semantics
#print axioms SixStripSeams.forward_test
#print axioms SixStripSeams.disjoint_two
#print axioms SixStripSeams.disjoint_three
#print axioms SixStripSeams.ordered_semantics
#print axioms SixStripEndpoints.prefix_iff
#print axioms SixStripEndpoints.width_le
#print axioms SixStripEndpoints.interval_iff
#print axioms SixStripEndpoints.next_iff
#print axioms SixStripEndpoints.first_iff
#print axioms SixStripEndpoints.reverse_lower
#print axioms SixStripEndpoints.opposite_lower
#print axioms SixStripEndpoints.margin
#print axioms RigidityBands.ordered_offsets
#print axioms RigidityBands.fixed_between
#print axioms RigidityProfile.Profile.ordered
#print axioms RigidityProfile.exists_profile
#print axioms RigidityRuns.realize
#print axioms SixBandProfile.front
#print axioms SixBandProfile.back
#print axioms SixBandProfile.interval
#print axioms SixBandProfile.from_reads
#print axioms SixBandProfile.ideal
#print axioms SixBandProfile.realize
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
#print axioms SixStripBoard.local_of_optimal
#print axioms SixStripBoard.optimal_of_local
#print axioms SixStripBoard.equivalence
#print axioms SixStripDrawing.front
#print axioms SixStripDrawing.inner
#print axioms SixStripDrawing.rear
#print axioms SixStripDrawing.reverse_twice
#print axioms SixStripDrawing.row_order
#print axioms SixStripDrawing.start_bound
#print axioms SixStripDrawing.last_bound
#print axioms SixStripDrawing.records
#print axioms SixStripGeometry.positions
#print axioms SixStripGeometry.reflect_pos
#print axioms SixStripGeometry.rotation
#print axioms SixStripGeometry.all_columns
#print axioms SixReadBands.unique_prefix
#print axioms SixReadBands.unique_interval
#print axioms SixReadBands.unique_suffix
#print axioms SixReadBands.read_front
#print axioms SixReadBands.read_interval
#print axioms SixReadBands.read_suffix
#print axioms SixStripExtraction.named_paints
#print axioms SixStripExtraction.frame_code
#print axioms SixStripExtraction.band_code
#print axioms SixStripExtraction.recovered
#print axioms SixExtractChecks.frame_word
#print axioms SixExtractChecks.band_word
#print axioms SixExtractChecks.frame_ok
#print axioms SixExtractChecks.band_ok
#print axioms SixExtractChecks.initial_ok
#print axioms SixExtractChecks.join_ok
#print axioms SixExtractSymmetry.equal_strips
#print axioms SixExtractSymmetry.extracted_bound
#print axioms SixExtractSymmetry.extracted_turn
#print axioms SixExtractSymmetry.extracted_thin
#print axioms SixExtractSymmetry.consistent
#print axioms SixStripAdmissible.boundary_bridge
#print axioms SixStripAdmissible.reverse_bridge
#print axioms SixStripAdmissible.all_bridges
#print axioms SixStripAdmissible.admissible
#print axioms SixStripUniqueness.equal_frames
#print axioms SixStripUniqueness.unique
#print axioms SixStripUniqueness.extracted_bounded
#print axioms SixStripUniqueness.actual_layout
#print axioms SixStripTransfer.check0
#print axioms SixStripTransfer.check1
#print axioms SixStripTransfer.check2
#print axioms SixStripTransfer.check3
#print axioms SixStripTransfer.check4
#print axioms SixStripTransfer.check5
#print axioms SixStripTransfer.check6
#print axioms SixStripTransfer.check7
#print axioms SixStripTransfer.check8
#print axioms SixStripTransfer.check9
#print axioms SixStripTransfer.check10
#print axioms SixStripTransfer.check11
#print axioms SixStripTransfer.check12
#print axioms SixStripTransfer.check13
#print axioms SixStripTransfer.check14
#print axioms SixStripTransfer.check15
#print axioms SixStripTransfer.check16
#print axioms SixStripTransfer.check17
#print axioms SixStripTransfer.check18
#print axioms SixStripTransfer.transitions
#print axioms SixStripTransfer.advance_congr
#print axioms SixStripTransfer.fixed
#print axioms SixStripTransfer.read_congr
#print axioms SixStripTransfer.stable_read
#print axioms SixStripTransfer.short_even
#print axioms SixStripTransfer.short_odd
#print axioms SixStripTransfer.long_read
#print axioms SixTransferSeeds.zero_read
#print axioms SixTransferSeeds.one_read
#print axioms SixTransferSeeds.width_two
#print axioms SixTransferSeeds.eventual
#print axioms SixTransferSeeds.six_total
#print axioms SixTransferSeeds.ten_total
#print axioms SixTransferSeeds.fourteen_total
#print axioms SixTransferSeeds.long_total
#print axioms SixZeroSeam.middle
#print axioms SixZeroSeam.valid_zero
#print axioms SixZeroSeam.recovered_central
#print axioms SixStripReversal.frames_nodup
#print axioms SixStripReversal.bands_nodup
#print axioms SixStripReversal.centers_nodup
#print axioms SixStripReversal.frame_mem
#print axioms SixStripReversal.band_small
#print axioms SixStripReversal.band_mem
#print axioms SixStripReversal.center_mem
#print axioms SixStripReversal.band_reflection
#print axioms SixStripReversal.center_even
#print axioms SixStripReversal.zero_test
#print axioms SixStripReversal.opposite_order
#print axioms SixBandWords.wrap_injective
#print axioms SixBandWords.mirror_ends
#print axioms SixBandWords.split_word
#print axioms SixBandWords.ends_match
#print axioms SixBandWords.letters_wrap
#print axioms SixBandWords.mirror_wrap
#print axioms SixBandWords.outer_chain
#print axioms SixBandWords.middle_wrap
#print axioms SixBandWords.middle_nil
#print axioms SixBandWords.middle_one
#print axioms SixWordSearch.branch_mem
#print axioms SixWordSearch.branch_nodup
#print axioms SixWordSearch.tails_spec
#print axioms SixWordSearch.tails_nodup
#print axioms SixWordSearch.words_nodup
#print axioms SixWordSearch.codes_nodup
#print axioms SixWordSearch.codes_mem
#print axioms SixWordCriteria.retained_half
#print axioms SixWordCriteria.fits_wrap
#print axioms SixWordCriteria.words_spec
#print axioms SixWordLayout.value_eq
#print axioms SixWordLayout.letter_positions
#print axioms SixWordLayout.path_positions
#print axioms SixWordLayout.mirror_position
#print axioms SixWordLayout.symmetry_positions
#print axioms SixWordLayout.first_position
#print axioms SixWordLayout.encoded_value
#print axioms SixWordLayout.mem_spec
#print axioms SixWordLayout.decode_valid
#print axioms SixWordLayout.encode_valid
#print axioms SixWordLayout.equal_drawings
#print axioms SixWordWeights.energy_wrap
#print axioms SixWordWeights.half_wrap
#print axioms SixWordWeights.tails_even
#print axioms SixWordWeights.words_even
#print axioms SixWordWeights.insert_perm
#print axioms SixWordWeights.normalize_perm
#print axioms SixWordWeights.tails_weights
#print axioms SixWordWeights.optional_map
#print axioms SixWordWeights.distribution
#print axioms SixStripInk.palette_ink
#print axioms SixStripInk.front_ink
#print axioms SixStripInk.rear_ink
#print axioms SixStripInk.inside_ink
#print axioms SixStripInk.outside_ink
#print axioms SixStripInk.band_ink
#print axioms SixStripInk.total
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
#print axioms RigidityOnly.only_designs
#print axioms RigidityOnly.optimal_is_design
#print axioms RigidityDistinct.place_lt
#print axioms RigidityDistinct.place_tag
#print axioms RigidityDistinct.different_table
#print axioms RigidityDistinct.distinct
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
#print axioms SixWordPictures.winner
#print axioms SixWordPictures.represented
#print axioms SixWordPictures.distinguishes
#print axioms SixWordPictures.position_sum
#print axioms SixWordPictures.black_count
#print axioms SixRowBlackSpectrum.expanded
#print axioms SixRowBlackSpectrum.finite_tables
#print axioms SixRowBlackSpectrum.lookup
#print axioms SixRowBlackSpectrum.support
#print axioms SixRowBlackSpectrum.coefficient
#print axioms SixRowBlackSpectrum.count_filtered
#print axioms SixRowBlackSpectrum.cardinality
#print axioms SixRowBlackSpectrum.total_grids
#print axioms SixRowBlackSpectrum.black_multiplicity
#print axioms SixRowBlackSpectrum.black_spectrum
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
