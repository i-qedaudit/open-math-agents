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
  ../BoomerangPrimePowers/BoomerangWalk
  ../BoomerangPrimePowers/BoomerangGrowth
  ../BoomerangPrimePowers/BoomerangIntegers
  ../BoomerangPrimePowers/BoomerangMatrix
  ../BoomerangPrimePowers/BoomerangEuclid
  ../BoomerangPrimePowers/BoomerangResidues
  ../BoomerangPrimePowers/BoomerangNormal
  ../BoomerangPrimePowers/BoomerangMinimum
  ../BoomerangPrimePowers/BoomerangPrimePowers
  ../BoomerangPrimePowers/BoomerangCensus
  ../BoomerangPrimePowers/BoomerangRange
  ZarembaContinuants
  ZarembaFibonacci
  ZarembaGrowth
  ZarembaFractions
  ZarembaExamples
  ZarembaMinimum
  ZarembaAffine
  ZarembaDensity
)
for entry in "${modules[@]}"; do
  module=${entry##*/}
  cp -- "$source_dir/$entry.lean" "$build_dir/$module.lean"
  lean -DwarningAsError=true -R "$build_dir" -o "$build_dir/$module.olean" "$build_dir/$module.lean"
done
cat > "$build_dir/Audit.lean" <<'AUDIT'
import ZarembaContinuants
import ZarembaFibonacci
import ZarembaGrowth
import ZarembaFractions
import ZarembaExamples
import ZarembaMinimum
import ZarembaAffine
import ZarembaDensity

#print axioms ZarembaContinuants.digit_tail
#print axioms ZarembaContinuants.digits_pos
#print axioms ZarembaContinuants.conversion
#print axioms ZarembaContinuants.step_growth
#print axioms ZarembaContinuants.weight
#print axioms ZarembaContinuants.short_prefix
#print axioms ZarembaContinuants.ceiling
#print axioms ZarembaFibonacci.switch
#print axioms ZarembaFibonacci.repeat_step
#print axioms ZarembaFibonacci.one_run
#print axioms ZarembaFibonacci.prefix_bounds
#print axioms ZarembaFibonacci.ones
#print axioms ZarembaFibonacci.depth_budget
#print axioms ZarembaFibonacci.square_budget
#print axioms ZarembaFibonacci.fibonacci_certificate
#print axioms ZarembaFibonacci.formula
#print axioms ZarembaFibonacci.word
#print axioms ZarembaGrowth.quarter_bound
#print axioms ZarembaGrowth.scale_lt
#print axioms ZarembaFractions.coprime
#print axioms ZarembaFractions.denominator_pos
#print axioms ZarembaFractions.fraction_value
#print axioms ZarembaFractions.reduced_denominator
#print axioms ZarembaFractions.represented_iff
#print axioms ZarembaExamples.binary_power
#print axioms ZarembaExamples.factor_mem
#print axioms ZarembaExamples.certify
#print axioms ZarembaExamples.cofactor_prime
#print axioms ZarembaExamples.fib83_prime
#print axioms ZarembaExamples.powers_fib83
#print axioms ZarembaMinimum.short_word_bound
#print axioms ZarembaMinimum.scale_at_prime
#print axioms ZarembaMinimum.minimum_of_bound
#print axioms ZarembaMinimum.of_representation
#print axioms ZarembaMinimum.restricted
#print axioms ZarembaAffine.slope_injective
#print axioms ZarembaAffine.exists_smallest
#print axioms ZarembaAffine.unique_smallest
#print axioms ZarembaAffine.price_strict
#print axioms ZarembaAffine.affine_minimum
#print axioms ZarembaAffine.all_conclusions
#print axioms ZarembaAffine.five_digits
#print axioms ZarembaDensity.subset
#print axioms ZarembaDensity.transfer_count
#print axioms ZarembaDensity.prime_lower
#print axioms ZarembaDensity.relative_zero_of_bound
#print axioms ZarembaDensity.from_five_digit_estimate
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
