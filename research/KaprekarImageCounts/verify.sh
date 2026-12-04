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
  KaprekarDigits.lean
  KaprekarPeriodWidths/OrderedWeightSums.lean
  KaprekarPeriodWidths/SemilinearReturnWidths.lean
  KaprekarZero/KaprekarWidth.lean
  KaprekarPeriodWidths/SemilinearFiberThresholds.lean
  KaprekarZero/KaprekarTwo.lean
  KaprekarZero/KaprekarNatural.lean
  KaprekarPeriodWidths/KaprekarHistograms.lean
  KaprekarPeriodWidths/KaprekarIntervalWords.lean
  KaprekarPeriodWidths/KaprekarHistogramPeriods.lean
  KaprekarPeriodWidths/KaprekarIntervalWeights.lean
  KaprekarImageCounts/KaprekarImageWords.lean
  KaprekarPeriodWidths/KaprekarSemilinearGraph.lean
  KaprekarImageCounts/KaprekarImageGaps.lean
  KaprekarPeriodWidths/KaprekarPeriodWidths.lean
  KaprekarImageCounts/KaprekarImageCodes.lean
  KaprekarPeriodWidths/KaprekarCycleCounts.lean
  KaprekarImageCounts/KaprekarImageSignature.lean
  KaprekarImageCounts/KaprekarImageReadout.lean
  KaprekarPeriodWidths/KaprekarMultiplicityWidths.lean
  KaprekarImageCounts/KaprekarImageUniqueness.lean
  KaprekarPeriodWidths/PaddedKaprekarPeriods.lean
  KaprekarImageCounts/KaprekarImageCounts.lean
  KaprekarImageCounts/KaprekarImageFormula.lean
  KaprekarImageCounts/KaprekarImagePolynomial.lean
  KaprekarImageCounts/KaprekarImageBounds.lean
)
for source in "${sources[@]}"; do
  file="$source_dir/../$source"
  name=$(basename "$source" .lean)
  lean -DwarningAsError=true -R "$(dirname "$file")" -o "$build_dir/$name.olean" "$file"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import KaprekarImagePolynomial
import KaprekarImageBounds
#print axioms KaprekarSlotCounts.mem_choices
#print axioms KaprekarSlotCounts.card_choices
#print axioms KaprekarImageWords.observed_perm
#print axioms KaprekarImageWords.integer_image
#print axioms KaprekarImageWords.length_word
#print axioms KaprekarImageWords.word_image_iff
#print axioms KaprekarImageGaps.raw_image
#print axioms KaprekarImageCodes.fold_small
#print axioms KaprekarImageCodes.label_bounds
#print axioms KaprekarImageCodes.pair_fold
#print axioms KaprekarImageCodes.canonical
#print axioms KaprekarImageSignature.test_u
#print axioms KaprekarImageSignature.signature_eq
#print axioms KaprekarImageReadout.read_u
#print axioms KaprekarImageReadout.read_pair
#print axioms KaprekarImageReadout.read_mass
#print axioms KaprekarImageReadout.recover
#print axioms KaprekarImageReadout.one_normal
#print axioms KaprekarImageReadout.one_bounds
#print axioms KaprekarImageReadout.tokens_injective
#print axioms KaprekarImageReadout.diagonal_normal
#print axioms KaprekarImageReadout.diagonal_bounds
#print axioms KaprekarImageReadout.diagonal_injective
#print axioms KaprekarImageUniqueness.injective
#print axioms KaprekarImageCounts.image_finite
#print axioms KaprekarImageCounts.count_words
#print axioms KaprekarImageCounts.count_integers
#print axioms KaprekarImageCounts.equal_conventions
#print axioms KaprekarImageCounts.adjacent_widths
#print axioms KaprekarImageFormula.group_endpoints
#print axioms KaprekarImageFormula.total_formula
#print axioms KaprekarImageFormula.exhaustive_formula
#print axioms KaprekarImageFormula.integer_formula
#print axioms KaprekarImagePolynomial.poly_value
#print axioms KaprekarImagePolynomial.degree_and_leading
#print axioms KaprekarImagePolynomial.series_coeff
#print axioms KaprekarImagePolynomial.series_counts
#print axioms KaprekarImageBounds.ordinary_bound
#print axioms KaprekarImageBounds.padded_bound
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
