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
  OddFiveKernel
  OddGridArithmetic
  OddGridLines
  OddDiagrams
  OddBorders
  OddGridGeometry
  OddMarkedPaths
  OddAxisBands
  OddGridEncoding
  OddPairWords
  OddGridWalks
  OddBaseCount
  OddGridProfiles
  OddCenterCount
  OddGridTrims
  OddGridFamilies
  OddStrata
  OddCrosswordCounts
)
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import OddFiveKernel
import OddGridArithmetic
import OddGridLines
import OddDiagrams
import OddBorders
import OddGridGeometry
import OddMarkedPaths
import OddAxisBands
import OddGridEncoding
import OddPairWords
import OddGridWalks
import OddBaseCount
import OddGridProfiles
import OddCenterCount
import OddGridTrims
import OddGridFamilies
import OddStrata
import OddCrosswordCounts

#print axioms OddFiveKernel.five_by_five
#print axioms OddFiveKernel.corner_counts
#print axioms OddFiveKernel.two_missing
#print axioms OddGridArithmetic.paths_swap
#print axioms OddGridArithmetic.row_sum
#print axioms OddGridArithmetic.rectangle
#print axioms OddGridArithmetic.weighted_rectangle
#print axioms OddGridArithmetic.base_from_rectangles
#print axioms OddGridArithmetic.edge_sum
#print axioms OddGridArithmetic.corner_sum
#print axioms OddGridArithmetic.closed_form
#print axioms OddGridLines.window_bounds
#print axioms OddGridLines.towards_center
#print axioms OddGridLines.black_half
#print axioms OddGridLines.peak_le
#print axioms OddGridLines.peak_spec
#print axioms OddGridLines.endpoints
#print axioms OddGridLines.section_bounded
#print axioms OddGridLines.white_center_iff
#print axioms OddGridLines.black_center_iff
#print axioms OddDiagrams.ext
#print axioms OddDiagrams.crop_frame
#print axioms OddDiagrams.width_le
#print axioms OddDiagrams.height_le
#print axioms OddDiagrams.mem_width
#print axioms OddDiagrams.mem_height
#print axioms OddDiagrams.card
#print axioms OddBorders.width_eq
#print axioms OddBorders.height_eq
#print axioms OddBorders.width_full
#print axioms OddBorders.height_full
#print axioms OddBorders.full_of_corner
#print axioms OddBorders.proper_edges
#print axioms OddBorders.fit
#print axioms OddBorders.frame_edges
#print axioms OddBorders.fiber_card
#print axioms OddGridGeometry.crosses
#print axioms OddGridGeometry.row_nonempty
#print axioms OddGridGeometry.col_nonempty
#print axioms OddGridGeometry.row_bounded
#print axioms OddGridGeometry.col_bounded
#print axioms OddGridGeometry.loc_neg
#print axioms OddGridGeometry.nearer
#print axioms OddGridGeometry.opposite
#print axioms OddGridGeometry.black_arms
#print axioms OddGridGeometry.middle_arms
#print axioms OddMarkedPaths.length_counts
#print axioms OddMarkedPaths.monochrome
#print axioms OddMarkedPaths.word_card
#print axioms OddMarkedPaths.split_card
#print axioms OddAxisBands.strip_band
#print axioms OddAxisBands.fits_row
#print axioms OddAxisBands.fits_col
#print axioms OddAxisBands.full_rowBand
#print axioms OddAxisBands.full_colBand
#print axioms OddAxisBands.band_strip
#print axioms OddAxisBands.band_both
#print axioms OddAxisBands.two_band_card
#print axioms OddAxisBands.height_strip
#print axioms OddAxisBands.canonical_strip
#print axioms OddAxisBands.one_band_card
#print axioms OddGridEncoding.index_loc
#print axioms OddGridEncoding.loc_nonzero
#print axioms OddGridEncoding.loc_sign
#print axioms OddGridEncoding.loc_index
#print axioms OddGridEncoding.at_corner
#print axioms OddGridEncoding.at_row_axis
#print axioms OddGridEncoding.at_col_axis
#print axioms OddGridEncoding.at_center
#print axioms OddGridEncoding.coordinates
#print axioms OddGridEncoding.axial_peak
#print axioms OddGridEncoding.recover
#print axioms OddGridEncoding.data_injective
#print axioms OddPairWords.letters_encode
#print axioms OddGridWalks.adj_sym
#print axioms OddGridWalks.join
#print axioms OddGridWalks.end_white
#print axioms OddGridWalks.rev
#print axioms OddGridWalks.neighbor
#print axioms OddGridWalks.unit
#print axioms OddGridWalks.along_row
#print axioms OddGridWalks.along_col
#print axioms OddGridWalks.inside_quadrant
#print axioms OddGridWalks.near_white
#print axioms OddGridWalks.links
#print axioms OddGridWalks.cones
#print axioms OddGridWalks.separated
#print axioms OddGridWalks.black_needs_quadrants
#print axioms OddBaseCount.full_left
#print axioms OddBaseCount.full_right
#print axioms OddBaseCount.pair_word_sum
#print axioms OddBaseCount.white_axes
#print axioms OddGridProfiles.line_swap
#print axioms OddGridProfiles.segment_rule
#print axioms OddGridProfiles.segment_middle
#print axioms OddGridProfiles.segment_side
#print axioms OddGridProfiles.describe_row
#print axioms OddGridProfiles.describe_col
#print axioms OddGridProfiles.middle_row
#print axioms OddGridProfiles.middle_col
#print axioms OddGridProfiles.axis_rule
#print axioms OddGridProfiles.radial_row
#print axioms OddGridProfiles.radial_col
#print axioms OddGridProfiles.box
#print axioms OddGridProfiles.rotate
#print axioms OddGridProfiles.good_rows
#print axioms OddGridProfiles.good_cols
#print axioms OddGridProfiles.rules_iff
#print axioms OddCenterCount.blank_width
#print axioms OddCenterCount.blank_height
#print axioms OddCenterCount.near_width
#print axioms OddCenterCount.near_height
#print axioms OddCenterCount.blank_compatible
#print axioms OddCenterCount.compat_swap
#print axioms OddCenterCount.black_axes
#print axioms OddGridTrims.width_antitone
#print axioms OddGridTrims.full_width_at
#print axioms OddGridTrims.unchanged
#print axioms OddGridTrims.band_width
#print axioms OddGridTrims.trimmed
#print axioms OddGridTrims.flip_full_iff
#print axioms OddGridTrims.full_axes_iff
#print axioms OddGridFamilies.black_local
#print axioms OddGridFamilies.white_local
#print axioms OddGridFamilies.radius_inj
#print axioms OddGridFamilies.combine_inj
#print axioms OddGridFamilies.combine_surj
#print axioms OddStrata.with_full
#print axioms OddStrata.no_trim_count
#print axioms OddStrata.row_trim_count
#print axioms OddStrata.col_trim_count
#print axioms OddStrata.double_trim_count
#print axioms OddCrosswordCounts.finite
#print axioms OddCrosswordCounts.partition
#print axioms OddCrosswordCounts.split_square
#print axioms OddCrosswordCounts.reverse_range
#print axioms OddCrosswordCounts.odd_sum
#print axioms OddCrosswordCounts.single_terms
#print axioms OddCrosswordCounts.column_terms
#print axioms OddCrosswordCounts.double_terms
#print axioms OddCrosswordCounts.exact_count
#print axioms OddCrosswordCounts.counting_identity
#print axioms OddCrosswordCounts.five_by_five
#print axioms OddCrosswordCounts.nine_by_nine
#print axioms OddCrosswordCounts.agrees_with_bit_count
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
