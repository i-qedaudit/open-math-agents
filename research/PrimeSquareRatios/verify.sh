#!/usr/bin/env bash
# Pass the checkout of formal-conjectures containing the pinned Mathlib cache.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
test "$(git hash-object "$src/Source.lean")" = dc1762869dc9c98a3cbdbbf9bc05993404e56b18
mkdir -p "$tmp/OMAStatements"
cp "$src/Source.lean" "$tmp/OMAStatements/S_oeis_a263399.lean"
modules=(GapAlgebra GapBounds PrimeSource SparseIndices GlobalCounts RecordReduction GapCheck GapCheckSound Certified)
for module in "${modules[@]}"; do cp "$src/$module.lean" "$tmp/"; done
cd "$project"
lake env sh -c '
  set -eu
  tmp=$1
  shift
  export LEAN_PATH="$tmp:${LEAN_PATH:-}"
  lean --version
  lean -R "$tmp" -o "$tmp/OMAStatements/S_oeis_a263399.olean" "$tmp/OMAStatements/S_oeis_a263399.lean"
  for module in "$@"; do
    lean -DwarningAsError=true -R "$tmp" -o "$tmp/$module.olean" "$tmp/$module.lean"
  done
' sh "$tmp" "${modules[@]}"

python3 - "$tmp" <<'PY'
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
names = [
    "Collision.denom_pos",
    "Collision.cross_det",
    "Collision.det_bound",
    "Collision.det_shift_bound",
    "Collision.gap_increases",
    "Collision.fixed_shift",
    "OddGaps.resultant",
    "OddGaps.divides",
    "OddGaps.strict_d",
    "OddGaps.detailed_bound",
    "OddGaps.later_bound",
    "OddGaps.sixth_power",
    "Hit.nonzero",
    "Hit.odd_sixth_power",
    "Hit.sixth_power",
    "Hit.fixed_shift",
    "registered_iff",
    "pack",
    "shell",
    "fixed_shell",
    "total_dyadic",
    "fixed_dyadic",
    "Hit.first_two_bound",
    "Hit.record_reduction",
    "Hit.relative_bound",
    "Hit.early_prime_exclusion",
    "Certificate.allProducts_sound",
    "Certificate.checked_gaps",
    "Certificate.small_gaps",
    "Certificate.witness",
]
qualified = ["PrimeRatios." + name for name in names]
audit = root / "Audit.lean"
audit.write_text("import Certified\nimport GlobalCounts\nimport RecordReduction\n" + "".join("#print axioms " + name + "\n" for name in qualified))
env = os.environ.copy()
env["LEAN_PATH"] = str(root) + os.pathsep + subprocess.check_output(
    ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
lean = subprocess.check_output(["lake", "env", "which", "lean"], text=True).strip()
output = subprocess.check_output([lean, "-R", str(root), str(audit)], env=env, text=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in qualified:
    key = re.escape("'" + name + "'")
    hit = re.search(key + r" depends on axioms: \[([^\]]*)\]", output)
    if hit:
        axioms = {item.strip() for item in hit.group(1).split(",") if item.strip()}
        if axioms - allowed:
            raise SystemExit(f"{name} depends on unexpected axioms: {axioms - allowed}")
    elif not re.search(key + r" does not depend on any axioms", output):
        raise SystemExit(f"Missing axiom report for {name}")
print(f"Audited {len(qualified)} theorems against the project's permitted axioms.")
PY
