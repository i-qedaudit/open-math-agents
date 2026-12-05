#!/usr/bin/env bash
# Pass the checkout of formal-conjectures containing the pinned Mathlib cache.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
test "$(git hash-object "$src/Source.lean")" = 95c6a70de35e4f82a00314b4ffc72a8a9649df05
mkdir -p "$tmp/OMAStatements"
cp "$src/Source.lean" "$tmp/OMAStatements/S_oeis_a293929.lean"
modules=(DigitMarks CollapseCover HardNumbers BalancedCuts SplitEncoding Counting RecordBounds)
for module in "${modules[@]}"; do cp "$src/$module.lean" "$tmp/"; done
cd "$project"
lake env sh -c '
  set -eu
  tmp=$1
  shift
  export LEAN_PATH="$tmp:${LEAN_PATH:-}"
  lean --version
  lean -R "$tmp" -o "$tmp/OMAStatements/S_oeis_a293929.olean" "$tmp/OMAStatements/S_oeis_a293929.lean"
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
    "normalize", "step_cover", "trajectory_cover", "collapse_cover", "spaced_hard",
    "witness_hard", "all_residues_hard", "hard_set_nonempty", "least_hard", "a_le_witness",
    "balanced", "least_hard_attains", "records_strictly_increase", "Encoding.encode_step",
    "Counting.easy_card", "few_easy", "record_lower", "record_upper",
]
qualified = ["DecimalCollapse." + name for name in names]
audit = root / "Audit.lean"
audit.write_text("import RecordBounds\n" + "".join("#print axioms " + name + "\n" for name in qualified))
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
