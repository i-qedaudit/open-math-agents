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
  KaprekarPeriodWidths/OrderedWeightSums.lean
  KaprekarPeriodWidths/SemilinearReturnWidths.lean
  KaprekarDigits.lean
  KaprekarPeriodWidths/SemilinearFiberThresholds.lean
  KaprekarZero/KaprekarWidth.lean
  KaprekarZero/KaprekarTwo.lean
  KaprekarZero/KaprekarNatural.lean
  KaprekarPeriodWidths/KaprekarHistograms.lean
  KaprekarPeriodWidths/KaprekarIntervalWords.lean
  KaprekarPeriodWidths/KaprekarHistogramPeriods.lean
  KaprekarPeriodWidths/KaprekarIntervalWeights.lean
  KaprekarPeriodWidths/KaprekarSemilinearGraph.lean
  KaprekarPeriodWidths/KaprekarPeriodWidths.lean
  KaprekarPeriodWidths/KaprekarCycleCounts.lean
  KaprekarPeriodWidths/KaprekarMultiplicityWidths.lean
  KaprekarPeriodWidths/PaddedKaprekarPeriods.lean
)
for source in "${sources[@]}"; do
  file="$source_dir/../$source"
  name=$(basename "$source" .lean)
  lean -DwarningAsError=true -R "$(dirname "$file")" -o "$build_dir/$name.olean" "$file"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import PaddedKaprekarPeriods
#print axioms OrderedWeightSums.letters_finite
#print axioms OrderedWeightSums.semilinear
#print axioms SemilinearReturnWidths.compose_semilinear
#print axioms SemilinearReturnWidths.path_semilinear
#print axioms SemilinearReturnWidths.returns_semilinear
#print axioms SemilinearReturnWidths.firstReturn_semilinear
#print axioms SemilinearReturnWidths.width_support
#print axioms SemilinearReturnWidths.path_graph
#print axioms SemilinearReturnWidths.firstReturn_graph
#print axioms SemilinearReturnWidths.minimalPeriod_widths
#print axioms SemilinearFiberThresholds.at_least
#print axioms SemilinearFiberThresholds.exactly
#print axioms KaprekarHistograms.digit_inj
#print axioms KaprekarHistograms.nil_hist
#print axioms KaprekarHistograms.cons_hist
#print axioms KaprekarHistograms.append_hist
#print axioms KaprekarHistograms.replicate_hist
#print axioms KaprekarHistograms.width_hist
#print axioms KaprekarHistograms.hist_spell
#print axioms KaprekarHistograms.valid_spell
#print axioms KaprekarHistograms.perm_iff
#print axioms KaprekarHistograms.same_fixed
#print axioms KaprekarHistograms.same_step
#print axioms KaprekarHistograms.step_word
#print axioms KaprekarHistograms.padded_step_word
#print axioms KaprekarHistograms.step_integer
#print axioms KaprekarIntervalWords.membership
#print axioms KaprekarIntervalWords.valid_word
#print axioms KaprekarIntervalWords.build
#print axioms KaprekarIntervalWords.extract
#print axioms KaprekarHistogramPeriods.digits_decode
#print axioms KaprekarHistogramPeriods.factor_integer
#print axioms KaprekarHistogramPeriods.factor_hist
#print axioms KaprekarHistogramPeriods.transfer
#print axioms KaprekarHistogramPeriods.bijection
#print axioms KaprekarHistogramPeriods.width_encode
#print axioms KaprekarHistogramPeriods.at_width
#print axioms KaprekarIntervalWeights.flat
#print axioms KaprekarIntervalWeights.one
#print axioms KaprekarIntervalWeights.padded_flat
#print axioms KaprekarIntervalWeights.padded_one
#print axioms KaprekarIntervalWeights.many
#print axioms KaprekarIntervalWeights.padded_many
#print axioms KaprekarSemilinearGraph.graph_semilinear
#print axioms KaprekarSemilinearGraph.padded_graph_semilinear
#print axioms KaprekarPeriodWidths.strata_of_graph
#print axioms KaprekarPeriodWidths.strata_semilinear
#print axioms KaprekarPeriodWidths.support
#print axioms KaprekarPeriodWidths.definable_of_graph
#print axioms KaprekarPeriodWidths.definable_slices
#print axioms KaprekarPeriodWidths.fiber_for
#print axioms KaprekarPeriodWidths.fiber
#print axioms KaprekarPeriodWidths.finite_fiber_for
#print axioms KaprekarPeriodWidths.finite_fiber
#print axioms KaprekarPeriodWidths.count
#print axioms KaprekarPeriodWidths.presburger_count
#print axioms KaprekarCycleCounts.finite_points
#print axioms KaprekarCycleCounts.width_nonincreasing
#print axioms KaprekarCycleCounts.orbit_width
#print axioms KaprekarCycleCounts.count_orbits
#print axioms KaprekarCycleCounts.count_cycles
#print axioms KaprekarMultiplicityWidths.point_multiplicities
#print axioms KaprekarMultiplicityWidths.cycle_multiplicities
#print axioms KaprekarMultiplicityWidths.exactly
#print axioms KaprekarMultiplicityWidths.at_least
#print axioms PaddedKaprekarPeriods.bijection
#print axioms PaddedKaprekarPeriods.at_width
#print axioms PaddedKaprekarPeriods.presburger_count
#print axioms PaddedKaprekarPeriods.count_cycles
#print axioms PaddedKaprekarPeriods.cycle_multiplicities
#print axioms PaddedKaprekarPeriods.exact_widths
#print axioms PaddedKaprekarPeriods.at_least_widths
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
