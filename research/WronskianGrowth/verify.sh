#!/usr/bin/env bash
set -euo pipefail
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
previous=$(cd "${2:-$src/../WronskianValuation}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

old=(AlternatingWords GridCoefficient HamiltonPaths FieldVandermonde Positions Survivors
     IntervalPolynomials CentralCoefficient NaturalCoefficient FactorialValuation FactorialUnits
     FiniteDifferences IntegralNormalization DerivativeTerms ChronologicalPoints PrimePowerResult
     WronskianOperators)
new=(CotangentRows BalancedCuts IntervalScaling GridProduct CapacityMinimum ProjectiveSums
     ExactCapacity ClonedPermanent IntervalProducts OperatorPermanent ScaledIdentity
     RowConcentration TotalRowMaxima FactorialLogBounds PermanentError)
for module in "${old[@]}"; do cp "$previous/$module.lean" "$work/"; done
for module in "${new[@]}"; do cp "$src/$module.lean" "$work/"; done

python3 - "$work" "${new[@]}" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
modules = sys.argv[2:]
for path in root.glob("*.lean"):
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text()):
        raise SystemExit(f"Unexpected proof dependency in {path.name}")
names = []
for module in modules:
    source = (root / (module + ".lean")).read_text()
    names.extend("WronskianGrowth." + x for x in re.findall(r"^(?:theorem|lemma) (\w+)", source, re.M))
assert len(names) == len(set(names))
required = ["cut_balance", "attained_capacity", "cloned_permanent", "original_operator_permanent",
            "scaled_row_sum", "scaled_column_sum", "scaled_operator_identity", "total_row_maxima",
            "factorial_log_bounds", "operator_error_of_permanent_bounds"]
assert all("WronskianGrowth." + x in names for x in required)
audit = """import PermanentError
open WronskianGrowth Finset Real

example (n : ℕ) (hn : 0 < n) :
    (Wronskian.superfactorial (2*n) : ℝ) * (Wronskian.operatorConstant n : ℝ) =
      (n : ℝ)^(n*(2*n-1)) * exp (capacityLog n) * (scaledMatrix n hn).permanent :=
  scaled_operator_identity n hn

example (n : ℕ) (hn : 0 < n) :
    IsLeast {x : ℝ | ∃ u : ℕ → ℝ, (∀ r ∈ positions (2*n+1), 0 < u r) ∧ x = logRatio n u}
      (capacityLog n) := attained_capacity n hn

example (n : ℕ) (hn : 0<n) :
    (∀ i j, 0 ≤ scaledMatrix n hn i j) ∧
    (∀ i, ∑ j, scaledMatrix n hn i j = 1) ∧
    (∀ j, ∑ i, scaledMatrix n hn i j = 1) :=
  ⟨scaled_nonneg n hn, scaled_row_sum n hn, scaled_column_sum n hn⟩
"""
(root / "Audit.lean").write_text(audit + "".join(f"\n#print axioms {x}" for x in names) + "\n")
(root / "names.txt").write_text("\n".join(names))
PY

cd "$project"
lake env sh -c '
  set -eu
  work=$1
  shift
  export LEAN_PATH="$work:${LEAN_PATH:-}"
  lean --version
  for module in "$@"; do
    lean -DwarningAsError=true -R "$work" -o "$work/$module.olean" "$work/$module.lean"
  done
  lean -DwarningAsError=true -R "$work" "$work/Audit.lean" > "$work/axioms.txt"
  for module in "$@"; do leanchecker "$module"; done
  echo "Kernel replay passed for all $# modules."
' sh "$work" "${old[@]}" "${new[@]}"

python3 - "$work" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
names = (root / "names.txt").read_text().splitlines()
out = (root / "axioms.txt").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = set()
for name in names:
    prefix = re.escape("'" + name + "'")
    match = re.search(prefix + r" depends on axioms: \[([^\]]*)\]", out)
    if match:
        axioms = {x.strip() for x in match[1].split(",") if x.strip()}
        if axioms - allowed:
            raise SystemExit(f"Unexpected axioms for {name}: {axioms - allowed}")
        used.update(axioms)
    elif not re.search(prefix + r" does not depend on any axioms", out):
        raise SystemExit(f"Missing kernel report for {name}")
print(f"Audited all {len(names)} new public theorems.")
print("Axioms used:", ", ".join(sorted(used)))
PY
