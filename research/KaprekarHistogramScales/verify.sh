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
  KaprekarHistogramScales/KaprekarScaleVolume.lean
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
  KaprekarHistogramScales/KaprekarScaleGeometry.lean
  KaprekarHistogramLevels/KaprekarLevelWindows.lean
  KaprekarHistogramFibers/KaprekarFiberLarge.lean
  KaprekarHistogramMoments/KaprekarMomentImages.lean
  KaprekarHistogramFibers/KaprekarFiberSpectrum.lean
  KaprekarHistogramMoments/KaprekarMomentFormula.lean
  KaprekarHistogramLevels/KaprekarLevelFormula.lean
  KaprekarHistogramMoments/KaprekarMomentLeading.lean
  KaprekarHistogramMoments/KaprekarMomentPairs.lean
  KaprekarHistogramLevels/KaprekarLevelPolynomial.lean
  KaprekarHistogramMoments/KaprekarMomentLimits.lean
  KaprekarHistogramLevels/KaprekarLevelCoefficients.lean
  KaprekarHistogramScales/KaprekarScaleApproximation.lean
  KaprekarHistogramScales/KaprekarScaleLeading.lean
  KaprekarHistogramScales/KaprekarScaleUnion.lean
  KaprekarHistogramScales/KaprekarScaleFamilies.lean
  KaprekarHistogramScales/KaprekarScaleInterior.lean
  KaprekarHistogramScales/KaprekarScaleMoments.lean
  KaprekarHistogramScales/KaprekarScalePowers.lean
  KaprekarHistogramScales/KaprekarScaleSupport.lean
  KaprekarHistogramScales/KaprekarScaleConditional.lean
  KaprekarHistogramScales/KaprekarScaleDistribution.lean
  KaprekarHistogramScales/KaprekarScaleWidths.lean
  KaprekarHistogramScales/KaprekarScaleLogarithm.lean
  KaprekarHistogramScales/KaprekarScaleLaw.lean
)
for source in "${sources[@]}"; do
  file="$source_dir/../$source"
  name=$(basename "$source" .lean)
  lean -DwarningAsError=true -R "$(dirname "$file")" -o "$build_dir/$name.olean" "$file"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import KaprekarScaleLaw
#print axioms KaprekarScaleVolume.missing
#print axioms KaprekarScaleVolume.fraction
#print axioms KaprekarScaleGeometry.plain_dims
#print axioms KaprekarScaleGeometry.pure
#print axioms KaprekarScaleGeometry.mixed_lower
#print axioms KaprekarMomentFormula.pair_formula
#print axioms KaprekarMomentFormula.exact_moment
#print axioms KaprekarMomentFormula.family_value
#print axioms KaprekarMomentFormula.polynomial_value
#print axioms KaprekarMomentFormula.actual_polynomial
#print axioms KaprekarScaleApproximation.count_error
#print axioms KaprekarScaleApproximation.room
#print axioms KaprekarScaleApproximation.loss
#print axioms KaprekarScaleApproximation.squeeze
#print axioms KaprekarScaleLeading.leading
#print axioms KaprekarScaleLeading.power_limit
#print axioms KaprekarScaleLeading.scaled
#print axioms KaprekarScaleUnion.count_bounds
#print axioms KaprekarScaleUnion.fraction_bounds
#print axioms KaprekarScaleUnion.exponent_count
#print axioms KaprekarScaleFamilies.valid
#print axioms KaprekarScaleFamilies.mem_layer
#print axioms KaprekarScaleFamilies.contained
#print axioms KaprekarScaleFamilies.separate
#print axioms KaprekarScaleFamilies.injOn_boxes
#print axioms KaprekarScaleFamilies.card
#print axioms KaprekarScaleFamilies.power_eq
#print axioms KaprekarScaleFamilies.mass_limit
#print axioms KaprekarScaleInterior.fill_card
#print axioms KaprekarScaleInterior.fill_count
#print axioms KaprekarScaleInterior.fill_mem
#print axioms KaprekarScaleInterior.translated_card
#print axioms KaprekarScaleInterior.translated_subset
#print axioms KaprekarScaleInterior.translated_count
#print axioms KaprekarScaleInterior.plain_weight
#print axioms KaprekarScaleInterior.bounds
#print axioms KaprekarScaleMoments.moments
#print axioms KaprekarScaleMoments.polynomials
#print axioms KaprekarScalePowers.cutoff
#print axioms KaprekarScaleSupport.family_bound
#print axioms KaprekarScaleSupport.support
#print axioms KaprekarScaleConditional.approximate
#print axioms KaprekarScaleConditional.cutoff
#print axioms KaprekarScaleDistribution.population_card
#print axioms KaprekarScaleDistribution.cutoff_probability
#print axioms KaprekarScaleWidths.combine
#print axioms KaprekarScaleWidths.cutoff_widths
#print axioms KaprekarScaleWidths.integer_eq
#print axioms KaprekarScaleWidths.integer_cutoff
#print axioms KaprekarScaleLogarithm.log_power
#print axioms KaprekarScaleLogarithm.at_rational
#print axioms KaprekarScaleLogarithm.monotone
#print axioms KaprekarScaleLogarithm.below_zero
#print axioms KaprekarScaleLogarithm.bracket
#print axioms KaprekarScaleLaw.logarithmic_limit
#print axioms KaprekarScaleLaw.logarithmic_integers
#print axioms KaprekarScaleLaw.decimal_quadratic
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
