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
  XorFlags
  XorDyadic
  XorWalk
  XorGrayBits
  XorPlanes
  XorReturns
  XorCopies
  XorDominance
  XorLengths
  XorGray
  XorPrefixCount
  XorVisits
  XorThresholds
  XorFirst
  XorLabels
  XorMaximum
  XorLambert
  XorRecordSeries
  XorReturnTimes
)
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import XorFlags
import XorDyadic
import XorWalk
import XorGrayBits
import XorPlanes
import XorReturns
import XorCopies
import XorDominance
import XorLengths
import XorGray
import XorPrefixCount
import XorVisits
import XorThresholds
import XorFirst
import XorLabels
import XorMaximum
import XorLambert
import XorRecordSeries
import XorReturnTimes

#print axioms XorFlags.cancel
#print axioms XorFlags.swap
#print axioms XorFlags.right_cancel
#print axioms XorFlags.left_cancel
#print axioms XorFlags.mem_grow
#print axioms XorFlags.grow_invariant
#print axioms XorFlags.increasing
#print axioms XorFlags.zero_flag
#print axioms XorFlags.mem_labels
#print axioms XorFlags.closed_down
#print axioms XorFlags.lt_cap
#print axioms XorFlags.cap_le
#print axioms XorFlags.cap_zero
#print axioms XorFlags.edge_reverse
#print axioms XorFlags.cap_in_flag
#print axioms XorFlags.parent
#print axioms XorFlags.range_labels
#print axioms XorDyadic.closed_grow
#print axioms XorDyadic.closed_flag
#print axioms XorDyadic.closed_range
#print axioms XorDyadic.generated
#print axioms XorDyadic.generated_label
#print axioms XorDyadic.flag_bounded
#print axioms XorDyadic.flag_full
#print axioms XorDyadic.reflect
#print axioms XorDyadic.high_xor
#print axioms XorDyadic.band_iff
#print axioms XorDyadic.flag_band
#print axioms XorWalk.next
#print axioms XorWalk.count_succ
#print axioms XorWalk.prior_visits
#print axioms XorWalk.count_mono
#print axioms XorWalk.mem_used
#print axioms XorWalk.changed
#print axioms XorWalk.used_step
#print axioms XorWalk.used_subset
#print axioms XorWalk.visit_exists
#print axioms XorWalk.visit_unique
#print axioms XorGrayBits.gray_linear
#print axioms XorGrayBits.gray_injective
#print axioms XorGrayBits.carry_mask
#print axioms XorGrayBits.gray_mask
#print axioms XorGrayBits.gray_change
#print axioms XorGrayBits.axis_of_odd
#print axioms XorGrayBits.adjacent
#print axioms XorPlanes.mem_plane
#print axioms XorPlanes.support_bit
#print axioms XorPlanes.plane_card
#print axioms XorPlanes.plane_empty
#print axioms XorPlanes.plane_closed
#print axioms XorPlanes.plane_insert
#print axioms XorPlanes.translate_mem
#print axioms XorPlanes.change_generator
#print axioms XorPlanes.commute
#print axioms XorPlanes.coset_card
#print axioms XorReturns.good_zero
#print axioms XorReturns.full_root
#print axioms XorReturns.fill_all
#print axioms XorReturns.current_free
#print axioms XorReturns.advance
#print axioms XorReturns.good
#print axioms XorReturns.terminal
#print axioms XorReturns.return_visit
#print axioms XorReturns.rank_sum
#print axioms XorCopies.inside
#print axioms XorCopies.copy
#print axioms XorCopies.translated_visit
#print axioms XorDominance.count_at_origin
#print axioms XorDominance.strict_first
#print axioms XorDominance.record
#print axioms XorDominance.telescope
#print axioms XorDominance.label_intervals
#print axioms XorLengths.fit
#print axioms XorLengths.band_card
#print axioms XorLengths.band_fills
#print axioms XorLengths.quarter
#print axioms XorLengths.half
#print axioms XorLengths.shared
#print axioms XorLengths.prefix_all
#print axioms XorLengths.prefix_tail
#print axioms XorLengths.doubling
#print axioms XorLengths.closed_time
#print axioms XorLengths.capacity_floor
#print axioms XorLengths.capacity_attained
#print axioms XorGray.axes_interval
#print axioms XorGray.image_grow
#print axioms XorGray.image_closed
#print axioms XorGray.coordinates
#print axioms XorGray.gray_rank
#print axioms XorGray.gray_return
#print axioms XorGray.gray_membership
#print axioms XorPrefixCount.frozen
#print axioms XorPrefixCount.four_pow
#print axioms XorPrefixCount.square_profile
#print axioms XorPrefixCount.sharp
#print axioms XorPrefixCount.three_quarters
#print axioms XorVisits.positive_cap
#print axioms XorVisits.occurs
#print axioms XorVisits.at_time
#print axioms XorVisits.identified
#print axioms XorVisits.before_return
#print axioms XorVisits.shift_time
#print axioms XorVisits.shift_delay
#print axioms XorVisits.delay_mod
#print axioms XorVisits.periodic_delay
#print axioms XorVisits.any_period
#print axioms XorThresholds.mem_indices
#print axioms XorThresholds.occurs_after
#print axioms XorThresholds.axis_iff
#print axioms XorThresholds.last_explicit
#print axioms XorThresholds.lt_width
#print axioms XorThresholds.width_bound
#print axioms XorThresholds.width_axes
#print axioms XorThresholds.cap_threshold
#print axioms XorThresholds.return_counts
#print axioms XorFirst.shift_zero
#print axioms XorFirst.shift_scaled
#print axioms XorFirst.first_zero
#print axioms XorFirst.first_digits
#print axioms XorFirst.block_score
#print axioms XorFirst.score_single
#print axioms XorFirst.score_mask
#print axioms XorFirst.spent_succ
#print axioms XorFirst.carry
#print axioms XorFirst.grows
#print axioms XorFirst.spent_le
#print axioms XorFirst.differences
#print axioms XorFirst.increasing_gaps
#print axioms XorFirst.spent_scaled
#print axioms XorFirst.gap_zero
#print axioms XorFirst.gap_scaled
#print axioms XorLabels.repeated_label
#print axioms XorLabels.after_two_blocks
#print axioms XorLabels.second_delay
#print axioms XorMaximum.below_peak
#print axioms XorMaximum.peak_mono
#print axioms XorMaximum.peak_bound
#print axioms XorMaximum.peak_copy
#print axioms XorMaximum.lift_and
#print axioms XorMaximum.before_stamp
#print axioms XorMaximum.long_enough
#print axioms XorMaximum.and_maximum
#print axioms XorLambert.dyadic_divisors
#print axioms XorLambert.telescope
#print axioms XorLambert.corrected_gap
#print axioms XorLambert.position_step
#print axioms XorLambert.multiple_term
#print axioms XorLambert.locally_finite
#print axioms XorLambert.lambert_coefficient
#print axioms XorLambert.first_lambert
#print axioms XorLambert.first_series
#print axioms XorRecordSeries.coefficient_law
#print axioms XorRecordSeries.recurrence
#print axioms XorRecordSeries.initial
#print axioms XorRecordSeries.record_series
#print axioms XorReturnTimes.weight_shift
#print axioms XorReturnTimes.zero_position
#print axioms XorReturnTimes.first_position
#print axioms XorReturnTimes.kth_delay_period
#print axioms XorReturnTimes.difference_axis
#print axioms XorReturnTimes.axis_power
#print axioms XorReturnTimes.first_with_axis
#print axioms XorReturnTimes.record_iff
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
