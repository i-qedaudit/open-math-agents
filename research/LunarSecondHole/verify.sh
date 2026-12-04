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
  LunarRenewal
  LunarSupports
  LunarProfile
  LunarTracking
  LunarGaps
  LunarIntervals
  LunarScales
  LunarLocalLimit
  LunarRules
  LunarSeparation
  LunarDyadic
  LunarFinite
  LunarKernels
  LunarWords
  LunarRational
  LunarScan
  LunarFamilies
  LunarTokens
  LunarShortRows
  LunarAlphabet
  LunarTheorem
  LunarEnumeration
  LunarCatalog
  LunarEntries
  LunarActualCounts
  LunarSmallSupports
  LunarDivisorLimit
)
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import LunarRenewal
import LunarSupports
import LunarProfile
import LunarTracking
import LunarGaps
import LunarIntervals
import LunarScales
import LunarLocalLimit
import LunarRules
import LunarSeparation
import LunarDyadic
import LunarFinite
import LunarKernels
import LunarWords
import LunarRational
import LunarScan
import LunarFamilies
import LunarTokens
import LunarShortRows
import LunarAlphabet
import LunarTheorem
import LunarEnumeration
import LunarCatalog
import LunarEntries
import LunarActualCounts
import LunarSmallSupports
import LunarDivisorLimit

#print axioms LunarRenewal.identity
#print axioms LunarRenewal.coeff_product
#print axioms LunarRenewal.renewal
#print axioms LunarRenewal.partial_eval
#print axioms LunarRenewal.geometric
#print axioms LunarRenewal.polynomial_bound
#print axioms LunarSupports.mem_sumset
#print axioms LunarSupports.mem_target
#print axioms LunarSupports.mem_canonical
#print axioms LunarSupports.divisor_endpoints
#print axioms LunarSupports.maximal_cofactor
#print axioms LunarSupports.head_bound
#print axioms LunarSupports.second_cofactor
#print axioms LunarSupports.mem_offsets
#print axioms LunarProfile.term_nonneg
#print axioms LunarProfile.term_le
#print axioms LunarProfile.decay
#print axioms LunarProfile.small_bound
#print axioms LunarProfile.large_bound
#print axioms LunarProfile.summable_left
#print axioms LunarProfile.summable_right
#print axioms LunarProfile.left_tail
#print axioms LunarProfile.right_tail
#print axioms LunarProfile.positive
#print axioms LunarProfile.double
#print axioms LunarProfile.shift
#print axioms LunarProfile.window
#print axioms LunarTracking.walk
#print axioms LunarTracking.stability
#print axioms LunarTracking.power_loss
#print axioms LunarTracking.tracking
#print axioms LunarGaps.hit_iff
#print axioms LunarGaps.gaps_iff
#print axioms LunarGaps.initial
#print axioms LunarGaps.divisor_gaps
#print axioms LunarIntervals.down_le
#print axioms LunarIntervals.le_up
#print axioms LunarIntervals.valid
#print axioms LunarIntervals.enclosure
#print axioms LunarScales.integer_sides
#print axioms LunarScales.summable_atom
#print axioms LunarScales.sum_atom
#print axioms LunarScales.finite_shift
#print axioms LunarLocalLimit.delta_pos
#print axioms LunarLocalLimit.delta_le
#print axioms LunarLocalLimit.delta_limit
#print axioms LunarLocalLimit.scaled_degree
#print axioms LunarLocalLimit.shifted_degree
#print axioms LunarLocalLimit.decay_base
#print axioms LunarLocalLimit.uniform
#print axioms LunarLocalLimit.row_limit
#print axioms LunarRules.local_rule
#print axioms LunarRules.characterization
#print axioms LunarSeparation.certificates
#print axioms LunarSeparation.separation
#print axioms LunarSeparation.no_limit
#print axioms LunarDyadic.shift_sum
#print axioms LunarDyadic.scale_id
#print axioms LunarDyadic.cap_degree
#print axioms LunarDyadic.shifted_limit
#print axioms LunarDyadic.dominating
#print axioms LunarDyadic.summed_limit
#print axioms LunarFinite.finite_vanish
#print axioms LunarFinite.zero_geometric
#print axioms LunarFinite.delta_geometric
#print axioms LunarFinite.add
#print axioms LunarFinite.contractive
#print axioms LunarFinite.absolute_kernel
#print axioms LunarFinite.fixed_kernel
#print axioms LunarFinite.positive_mass
#print axioms LunarKernels.algebra
#print axioms LunarKernels.eval_extra
#print axioms LunarKernels.eval_entry
#print axioms LunarKernels.eval_steps
#print axioms LunarKernels.zval
#print axioms LunarKernels.zero_coeff
#print axioms LunarKernels.positive_coeff
#print axioms LunarKernels.low_value
#print axioms LunarKernels.tilted
#print axioms LunarKernels.q_degree
#print axioms LunarKernels.p_degree
#print axioms LunarWords.pos_cons
#print axioms LunarWords.zero_mem
#print axioms LunarWords.member
#print axioms LunarWords.shifted
#print axioms LunarWords.first_mem
#print axioms LunarWords.first_le
#print axioms LunarWords.last_mem
#print axioms LunarWords.bounded
#print axioms LunarWords.unique
#print axioms LunarWords.represent
#print axioms LunarWords.one_iff
#print axioms LunarWords.two_iff
#print axioms LunarRational.equation
#print axioms LunarRational.coeff_equation
#print axioms LunarRational.initial
#print axioms LunarRational.coefficients
#print axioms LunarRational.recurrence
#print axioms LunarRational.mass_value
#print axioms LunarRational.constants
#print axioms LunarScan.adj_first
#print axioms LunarScan.adj_shift
#print axioms LunarScan.adjacent_cons
#print axioms LunarScan.rule_start
#print axioms LunarScan.rule_shift
#print axioms LunarScan.all_edges
#print axioms LunarScan.support_test
#print axioms LunarFamilies.identification
#print axioms LunarFamilies.tail_limit
#print axioms LunarTokens.edge_short
#print axioms LunarTokens.edge_long
#print axioms LunarTokens.drop
#print axioms LunarTokens.positive_drop
#print axioms LunarTokens.code_cons
#print axioms LunarTokens.encode
#print axioms LunarTokens.prefix_small
#print axioms LunarTokens.push
#print axioms LunarTokens.decode
#print axioms LunarTokens.divisor_language
#print axioms LunarShortRows.bits_coeff
#print axioms LunarShortRows.mask_geo
#print axioms LunarShortRows.regular_geo
#print axioms LunarShortRows.small_masks
#print axioms LunarShortRows.early_geo
#print axioms LunarAlphabet.nonempty_token
#print axioms LunarAlphabet.split_token
#print axioms LunarAlphabet.unique_parse
#print axioms LunarAlphabet.alphabet_iff
#print axioms LunarAlphabet.weight_formula
#print axioms LunarTheorem.shift_large
#print axioms LunarTheorem.split_total
#print axioms LunarTheorem.normalize
#print axioms LunarTheorem.shortSum_vanish
#print axioms LunarTheorem.length_tendsto
#print axioms LunarTheorem.coefficient_limit
#print axioms LunarTheorem.ratio_limits
#print axioms LunarTheorem.both_diverge
#print axioms LunarEnumeration.mem_join
#print axioms LunarEnumeration.mem_bounded
#print axioms LunarEnumeration.weight_prefix
#print axioms LunarEnumeration.weight_join
#print axioms LunarEnumeration.weight_count
#print axioms LunarEnumeration.complement
#print axioms LunarEnumeration.high
#print axioms LunarEnumeration.bounded_count
#print axioms LunarCatalog.token_pos
#print axioms LunarCatalog.length_bound
#print axioms LunarCatalog.free_iff
#print axioms LunarCatalog.alphabet_nodup
#print axioms LunarCatalog.join_nodup
#print axioms LunarCatalog.nil_outside
#print axioms LunarCatalog.bounded_nodup
#print axioms LunarCatalog.start_split
#print axioms LunarCatalog.rest_iff
#print axioms LunarEntries.small_token
#print axioms LunarEntries.avoid_token
#print axioms LunarEntries.front_iff
#print axioms LunarEntries.code_one
#print axioms LunarEntries.object_iff
#print axioms LunarActualCounts.object_pos
#print axioms LunarActualCounts.object_nodup
#print axioms LunarActualCounts.supports
#print axioms LunarActualCounts.listing_nodup
#print axioms LunarActualCounts.object_coefficient
#print axioms LunarActualCounts.count_divisors
#print axioms LunarSmallSupports.bucket_spec
#print axioms LunarSmallSupports.gap_cap
#print axioms LunarSmallSupports.gaps_in_word
#print axioms LunarSmallSupports.digit_mem
#print axioms LunarSmallSupports.digit_weight
#print axioms LunarSmallSupports.bounded_words
#print axioms LunarSmallSupports.small_bound
#print axioms LunarSmallSupports.small_geo
#print axioms LunarDivisorLimit.mem_classes
#print axioms LunarDivisorLimit.class_card
#print axioms LunarDivisorLimit.partition
#print axioms LunarDivisorLimit.large_value
#print axioms LunarDivisorLimit.class_limit
#print axioms LunarDivisorLimit.dyadic_divisors
#print axioms LunarDivisorLimit.absolute_certificates
#print axioms LunarDivisorLimit.normalized_divisors_diverge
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
