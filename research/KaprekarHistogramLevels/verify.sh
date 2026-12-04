#!/usr/bin/env bash
# Run from the pinned formal-conjectures checkout (9097e2f90e66, Lean 4.33.1).
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" <<'BUILD'
source_dir=$1
build_dir=$2
export LEAN_PATH="$build_dir:$LEAN_PATH"
sources=(
  KaprekarHistogramMoments/KaprekarMomentTerms.lean
  KaprekarImageCounts/KaprekarSlotCounts.lean
  KaprekarHistogramMoments/KaprekarMomentBasis.lean
  KaprekarHistogramFibers/MultisetMapFibers.lean
  KaprekarDigits.lean
  KaprekarHistogramFibers/BalancedDigitProducts.lean
  KaprekarHistogramMoments/KaprekarMomentConvolution.lean
  KaprekarZero/KaprekarWidth.lean
  KaprekarHistogramMoments/KaprekarMomentCapped.lean
  KaprekarZero/KaprekarTwo.lean
  KaprekarHistogramMoments/KaprekarMomentBags.lean
  KaprekarHistogramMoments/KaprekarMomentPolynomial.lean
  KaprekarZero/KaprekarNatural.lean
  KaprekarHistogramLevels/KaprekarMultiplicityKernels.lean
  KaprekarPeriodWidths/KaprekarHistograms.lean
  KaprekarHistogramLevels/KaprekarMultiplicityRecurrence.lean
  KaprekarPeriodWidths/KaprekarIntervalWords.lean
  KaprekarHistogramLevels/KaprekarLevelSlots.lean
  KaprekarPeriodWidths/KaprekarIntervalWeights.lean
  KaprekarHistogramLevels/KaprekarLevelBags.lean
  KaprekarImageCounts/KaprekarImageWords.lean
  KaprekarImageCounts/KaprekarImageGaps.lean
  KaprekarImageCounts/KaprekarImageCodes.lean
  KaprekarHistogramFibers/KaprekarRawGaps.lean
  KaprekarImageCounts/KaprekarImageSignature.lean
  KaprekarImageCounts/KaprekarImageReadout.lean
  KaprekarHistogramFibers/KaprekarFiberWords.lean
  KaprekarImageCounts/KaprekarImageUniqueness.lean
  KaprekarHistogramFibers/KaprekarFiberReadback.lean
  KaprekarImageCounts/KaprekarImageCounts.lean
  KaprekarHistogramFibers/KaprekarFiberHistogram.lean
  KaprekarImageCounts/KaprekarImageFormula.lean
  KaprekarHistogramFibers/KaprekarFiberSizes.lean
  KaprekarHistogramFibers/KaprekarFiberFactors.lean
  KaprekarHistogramFibers/KaprekarFiberIntegers.lean
  KaprekarHistogramFibers/KaprekarFiberEndpoints.lean
  KaprekarHistogramMoments/KaprekarMomentWindows.lean
  KaprekarHistogramFibers/KaprekarFiberUpper.lean
  KaprekarHistogramMoments/KaprekarMomentGeometry.lean
  KaprekarHistogramFibers/KaprekarFiberSharp.lean
  KaprekarHistogramLevels/KaprekarLevelGeometry.lean
  KaprekarHistogramFibers/KaprekarFiberTotals.lean
  KaprekarHistogramLevels/KaprekarLevelWindows.lean
  KaprekarHistogramMoments/KaprekarMomentImages.lean
  KaprekarHistogramFibers/KaprekarFiberLarge.lean
  KaprekarHistogramMoments/KaprekarMomentFormula.lean
  KaprekarHistogramFibers/KaprekarFiberSpectrum.lean
  KaprekarHistogramMoments/KaprekarMomentLeading.lean
  KaprekarHistogramMoments/KaprekarMomentPairs.lean
  KaprekarHistogramLevels/KaprekarLevelFormula.lean
  KaprekarHistogramMoments/KaprekarMomentLimits.lean
  KaprekarHistogramMoments/KaprekarMomentExamples.lean
  KaprekarHistogramLevels/KaprekarLevelExamples.lean
  KaprekarHistogramLevels/KaprekarLevelPolynomial.lean
  KaprekarHistogramMoments/KaprekarMomentSampling.lean
  KaprekarHistogramLevels/KaprekarLevelCoefficients.lean
  KaprekarHistogramMoments/KaprekarMomentDistribution.lean
  KaprekarHistogramLevels/KaprekarLevelLeading.lean
  KaprekarHistogramLevels/KaprekarLevelLimits.lean
  KaprekarHistogramLevels/KaprekarLevelCutoff.lean
)
for source in "${sources[@]}"; do
  file="$source_dir/../$source"
  name=$(basename "$source" .lean)
  lean -DwarningAsError=true -R "$(dirname "$file")" -o "$build_dir/$name.olean" "$file"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import KaprekarMomentDistribution
import KaprekarLevelCutoff
import KaprekarLevelExamples
#print axioms KaprekarMomentTerms.mixed_bounds
#print axioms KaprekarMomentTerms.expanded
#print axioms KaprekarMomentTerms.commute
#print axioms KaprekarMomentBasis.top_coefficient
#print axioms KaprekarMomentBasis.outside
#print axioms KaprekarMomentBasis.expansion
#print axioms KaprekarMomentBasis.occupancy_convolution
#print axioms KaprekarMomentBasis.addBin_kernel
#print axioms KaprekarMomentBasis.total_sum
#print axioms KaprekarMomentBasis.total_kernel
#print axioms KaprekarMomentBasis.capped_moment
#print axioms KaprekarMomentBags.split_last
#print axioms KaprekarMomentBags.occupancy_sum
#print axioms KaprekarMomentPolynomial.choose_eval
#print axioms KaprekarMomentPolynomial.choose_degree
#print axioms KaprekarMomentPolynomial.choose_top
#print axioms KaprekarMomentPolynomial.poly_eval
#print axioms KaprekarMomentPolynomial.degree_bound
#print axioms KaprekarMomentPolynomial.top_coefficient
#print axioms KaprekarMultiplicityKernels.mem_tuples
#print axioms KaprekarMultiplicityKernels.excess_bound
#print axioms KaprekarMultiplicityKernels.polynomial_count
#print axioms KaprekarMultiplicityKernels.kernel_degree
#print axioms KaprekarMultiplicityRecurrence.split_factor
#print axioms KaprekarMultiplicityRecurrence.no_factors
#print axioms KaprekarMultiplicityRecurrence.endpoint_shifts
#print axioms KaprekarLevelSlots.free_slot
#print axioms KaprekarLevelSlots.product_slot
#print axioms KaprekarLevelBags.bag_count
#print axioms KaprekarMomentWindows.selected_choices
#print axioms KaprekarMomentWindows.sum_monomial
#print axioms KaprekarMomentGeometry.order_eq
#print axioms KaprekarMomentGeometry.numerator_eq
#print axioms KaprekarMomentGeometry.unique_top
#print axioms KaprekarMomentGeometry.other_order
#print axioms KaprekarMomentGeometry.mixed_order
#print axioms KaprekarLevelGeometry.axes_eq
#print axioms KaprekarLevelGeometry.broad_dims
#print axioms KaprekarLevelGeometry.broad_singleton
#print axioms KaprekarLevelGeometry.broad_multiple
#print axioms KaprekarLevelGeometry.low_free
#print axioms KaprekarLevelGeometry.high_dims
#print axioms KaprekarLevelGeometry.high_critical
#print axioms KaprekarLevelGeometry.high_exists
#print axioms KaprekarLevelGeometry.intersection_empty
#print axioms KaprekarLevelWindows.window_sum
#print axioms KaprekarLevelWindows.combine_sum
#print axioms KaprekarLevelWindows.point
#print axioms KaprekarMomentImages.integer_moment
#print axioms KaprekarMomentImages.sum_by_codes
#print axioms KaprekarMomentImages.by_codes
#print axioms KaprekarMomentFormula.exact_moment
#print axioms KaprekarMomentFormula.polynomial_value
#print axioms KaprekarMomentFormula.actual_polynomial
#print axioms KaprekarMomentLeading.leading_term
#print axioms KaprekarMomentLeading.count_leading
#print axioms KaprekarMomentPairs.mem_values
#print axioms KaprekarMomentPairs.ordered_pairs
#print axioms KaprekarMomentPairs.distinct_pairs
#print axioms KaprekarLevelFormula.level_stat
#print axioms KaprekarLevelFormula.exact_level
#print axioms KaprekarLevelFormula.exact_integers
#print axioms KaprekarMomentLimits.normalize
#print axioms KaprekarMomentLimits.moment_limit
#print axioms KaprekarMomentLimits.histogram_limit
#print axioms KaprekarMomentLimits.scaled_moments
#print axioms KaprekarMomentLimits.first_moment
#print axioms KaprekarMomentLimits.collision_limit
#print axioms KaprekarMomentExamples.binary
#print axioms KaprekarMomentExamples.ternary
#print axioms KaprekarMomentExamples.decimal_eight
#print axioms KaprekarLevelExamples.binary
#print axioms KaprekarLevelExamples.ternary
#print axioms KaprekarLevelExamples.decimal_table
#print axioms KaprekarLevelExamples.decimal_tail
#print axioms KaprekarLevelPolynomial.window_eval
#print axioms KaprekarLevelPolynomial.polynomial_value
#print axioms KaprekarLevelPolynomial.actual_polynomial
#print axioms KaprekarMomentSampling.probability_ratio
#print axioms KaprekarMomentSampling.distinct_limit
#print axioms KaprekarMomentSampling.ternary_limit
#print axioms KaprekarLevelCoefficients.shape_add
#print axioms KaprekarLevelCoefficients.shape_sub
#print axioms KaprekarLevelCoefficients.shape_sum
#print axioms KaprekarLevelCoefficients.negligible
#print axioms KaprekarLevelCoefficients.zero_shape
#print axioms KaprekarLevelCoefficients.broad_shape
#print axioms KaprekarLevelCoefficients.low_shape
#print axioms KaprekarLevelCoefficients.both_shape
#print axioms KaprekarLevelCoefficients.high_shape
#print axioms KaprekarMomentDistribution.empirical_moment
#print axioms KaprekarMomentDistribution.polynomial_tests
#print axioms KaprekarMomentDistribution.uniform_bound
#print axioms KaprekarLevelLeading.family_shape
#print axioms KaprekarLevelLeading.leading_term
#print axioms KaprekarLevelLimits.level_limit
#print axioms KaprekarLevelLimits.proportion_eq
#print axioms KaprekarLevelLimits.singleton_fraction
#print axioms KaprekarLevelLimits.fixed_fraction
#print axioms KaprekarLevelCutoff.cumulative_one
#print axioms KaprekarLevelCutoff.cumulative_succ
#print axioms KaprekarLevelCutoff.vanishing
#print axioms KaprekarLevelCutoff.fixed_cutoff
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
