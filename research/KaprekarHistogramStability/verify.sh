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
  KaprekarHistogramMoments/KaprekarMomentBasis.lean
  KaprekarImageCounts/KaprekarSlotCounts.lean
  KaprekarHistogramMoments/KaprekarMomentTerms.lean
  KaprekarHistogramFibers/MultisetMapFibers.lean
  KaprekarDigits.lean
  KaprekarHistogramFibers/BalancedDigitProducts.lean
  KaprekarHistogramMoments/KaprekarMomentConvolution.lean
  KaprekarZero/KaprekarWidth.lean
  KaprekarHistogramMoments/KaprekarMomentCapped.lean
  KaprekarZero/KaprekarTwo.lean
  KaprekarHistogramMoments/KaprekarMomentPolynomial.lean
  KaprekarHistogramMoments/KaprekarMomentBags.lean
  KaprekarZero/KaprekarNatural.lean
  KaprekarHistogramLevels/KaprekarMultiplicityKernels.lean
  KaprekarPeriodWidths/KaprekarHistograms.lean
  KaprekarHistogramStability/KaprekarBoundaryKernel.lean
  KaprekarHistogramLevels/KaprekarMultiplicityRecurrence.lean
  KaprekarPeriodWidths/KaprekarIntervalWords.lean
  KaprekarHistogramStability/KaprekarBoundaryExtremes.lean
  KaprekarHistogramLevels/KaprekarLevelSlots.lean
  KaprekarPeriodWidths/KaprekarIntervalWeights.lean
  KaprekarHistogramStability/KaprekarStabilityPenultimate.lean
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
  KaprekarHistogramFibers/KaprekarFiberLarge.lean
  KaprekarHistogramMoments/KaprekarMomentImages.lean
  KaprekarHistogramFibers/KaprekarFiberSpectrum.lean
  KaprekarHistogramLevels/KaprekarLevelFormula.lean
  KaprekarHistogramLevels/KaprekarLevelPolynomial.lean
  KaprekarHistogramLevels/KaprekarLevelExamples.lean
  KaprekarHistogramStability/KaprekarBoundaryFormula.lean
  KaprekarHistogramStability/KaprekarBoundaryGeometry.lean
  KaprekarHistogramStability/KaprekarBoundarySum.lean
  KaprekarHistogramStability/KaprekarBoundaryParity.lean
  KaprekarHistogramStability/KaprekarBoundaryWidth.lean
  KaprekarHistogramStability/KaprekarStabilityEvaluation.lean
  KaprekarHistogramStability/KaprekarStabilitySecond.lean
  KaprekarHistogramStability/KaprekarStabilityFour.lean
  KaprekarHistogramStability/KaprekarStabilitySingleton.lean
  KaprekarHistogramStability/KaprekarStabilitySmall.lean
  KaprekarHistogramStability/KaprekarStabilityExceptions.lean
  KaprekarHistogramStability/KaprekarStabilitySingletonSum.lean
  KaprekarHistogramStability/KaprekarStabilityTheorem.lean
)
for source in "${sources[@]}"; do
  file="$source_dir/../$source"
  name=$(basename "$source" .lean)
  lean -DwarningAsError=true -R "$(dirname "$file")" -o "$build_dir/$name.olean" "$file"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import KaprekarStabilityTheorem
#print axioms KaprekarBoundaryKernel.minus_one
#print axioms KaprekarBoundaryKernel.first_omission
#print axioms KaprekarBoundaryExtremes.spike_count
#print axioms KaprekarBoundaryExtremes.ones_of_prod_one
#print axioms KaprekarBoundaryExtremes.classify
#print axioms KaprekarBoundaryExtremes.defect
#print axioms KaprekarStabilityPenultimate.next_excess
#print axioms KaprekarStabilityPenultimate.minus_two
#print axioms KaprekarStabilityPenultimate.second_omission
#print axioms KaprekarBoundaryFormula.window_defect
#print axioms KaprekarBoundaryFormula.family_defect
#print axioms KaprekarBoundaryFormula.boundary
#print axioms KaprekarBoundaryGeometry.broad_deficit
#print axioms KaprekarBoundaryGeometry.low_deficit
#print axioms KaprekarBoundarySum.broad_sum
#print axioms KaprekarBoundarySum.low_sum
#print axioms KaprekarBoundarySum.total
#print axioms KaprekarBoundarySum.first_discrepancy
#print axioms KaprekarBoundaryParity.even_correction
#print axioms KaprekarBoundaryParity.odd_correction
#print axioms KaprekarBoundaryParity.zero_iff
#print axioms KaprekarBoundaryParity.boundary_agreement
#print axioms KaprekarBoundaryWidth.stable
#print axioms KaprekarBoundaryWidth.at_boundary
#print axioms KaprekarBoundaryWidth.threshold
#print axioms KaprekarBoundaryWidth.exceptional
#print axioms KaprekarStabilityEvaluation.choose_value
#print axioms KaprekarStabilityEvaluation.eval_width
#print axioms KaprekarStabilityEvaluation.extrapolate
#print axioms KaprekarStabilitySecond.edge_window
#print axioms KaprekarStabilitySecond.second_family
#print axioms KaprekarStabilitySecond.second_discrepancy
#print axioms KaprekarStabilityFour.exact_four
#print axioms KaprekarStabilityFour.poly_four
#print axioms KaprekarStabilityFour.large_threshold
#print axioms KaprekarStabilitySingleton.tuples_zero
#print axioms KaprekarStabilitySingleton.tuples_unit
#print axioms KaprekarStabilitySingleton.first_width
#print axioms KaprekarStabilitySingleton.broad_mark
#print axioms KaprekarStabilitySingleton.low_mark
#print axioms KaprekarStabilitySingleton.high_mark
#print axioms KaprekarStabilitySingleton.both_mark
#print axioms KaprekarStabilitySmall.binary
#print axioms KaprekarStabilitySmall.ternary_tail
#print axioms KaprekarStabilitySmall.ternary
#print axioms KaprekarStabilityExceptions.decimal
#print axioms KaprekarStabilityExceptions.four_two
#print axioms KaprekarStabilityExceptions.four_three
#print axioms KaprekarStabilitySingletonSum.sum_diagonal
#print axioms KaprekarStabilitySingletonSum.singleton_total
#print axioms KaprekarStabilitySingletonSum.singleton_agreement
#print axioms KaprekarStabilitySingletonSum.threshold
#print axioms KaprekarStabilityTheorem.exact_threshold
#print axioms KaprekarStabilityTheorem.any_polynomial
#print axioms KaprekarStabilityTheorem.word_threshold
#print axioms KaprekarStabilityTheorem.integer_threshold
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
