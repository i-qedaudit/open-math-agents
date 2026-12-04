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
  KaprekarImageCounts/KaprekarSlotCounts.lean
  KaprekarHistogramFibers/BalancedDigitProducts.lean
  KaprekarHistogramFibers/MultisetMapFibers.lean
  KaprekarDigits.lean
  KaprekarZero/KaprekarWidth.lean
  KaprekarZero/KaprekarTwo.lean
  KaprekarZero/KaprekarNatural.lean
  KaprekarPeriodWidths/KaprekarHistograms.lean
  KaprekarPeriodWidths/KaprekarIntervalWords.lean
  KaprekarPeriodWidths/KaprekarIntervalWeights.lean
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
  KaprekarHistogramFibers/KaprekarFiberUpper.lean
  KaprekarHistogramFibers/KaprekarFiberSharp.lean
  KaprekarHistogramFibers/KaprekarFiberTotals.lean
  KaprekarHistogramFibers/KaprekarFiberLarge.lean
  KaprekarHistogramFibers/KaprekarFiberSpectrum.lean
)
for source in "${sources[@]}"; do
  file="$source_dir/../$source"
  name=$(basename "$source" .lean)
  lean -DwarningAsError=true -R "$(dirname "$file")" -o "$build_dir/$name.olean" "$file"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import KaprekarFiberSpectrum
#print axioms BalancedDigitProducts.bound
#print axioms BalancedDigitProducts.parts_sum
#print axioms BalancedDigitProducts.parts_prod
#print axioms MultisetMapFibers.mem_table
#print axioms MultisetMapFibers.card_table
#print axioms KaprekarRawGaps.sort_eq_self
#print axioms KaprekarRawGaps.gaps_injective
#print axioms KaprekarRawGaps.allowed_gaps
#print axioms KaprekarRawGaps.of_allowed
#print axioms KaprekarRawGaps.classify_ok
#print axioms KaprekarFiberWords.gap_range
#print axioms KaprekarFiberWords.code_range
#print axioms KaprekarFiberReadback.read_render
#print axioms KaprekarFiberReadback.display_bijective
#print axioms KaprekarFiberHistogram.classify_display
#print axioms KaprekarFiberHistogram.fiber_bijection
#print axioms KaprekarFiberSizes.mem_ends
#print axioms KaprekarFiberSizes.count_fiber
#print axioms KaprekarFiberSizes.same_fibers
#print axioms KaprekarFiberFactors.wide_lifts
#print axioms KaprekarFiberFactors.low_lifts
#print axioms KaprekarFiberFactors.high_lifts
#print axioms KaprekarFiberIntegers.positional_injective
#print axioms KaprekarFiberIntegers.positional_bijection
#print axioms KaprekarFiberIntegers.count_integers
#print axioms KaprekarFiberEndpoints.many_weight
#print axioms KaprekarFiberUpper.upper
#print axioms KaprekarFiberSharp.sharp
#print axioms KaprekarFiberSharp.largest_words
#print axioms KaprekarFiberSharp.largest_integers
#print axioms KaprekarFiberTotals.output_finite
#print axioms KaprekarFiberTotals.total_values
#print axioms KaprekarFiberTotals.total_integers
#print axioms KaprekarFiberTotals.sum_fibers
#print axioms KaprekarFiberTotals.mean_size
#print axioms KaprekarFiberLarge.three_bins
#print axioms KaprekarFiberLarge.large_width
#print axioms KaprekarFiberLarge.decimal_eight
#print axioms KaprekarFiberSpectrum.equal_spectrum
#print axioms KaprekarFiberSpectrum.ordinary_level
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
