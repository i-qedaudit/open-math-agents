#!/usr/bin/env bash
# Run from a pinned formal-conjectures project, or pass its directory as the first argument.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
test "$(git hash-object "$src/Source.lean")" = 57bc4eae194b349ca67798b8e44b8e307bea4670
mkdir -p "$tmp/OMAStatements"
cp "$src/Source.lean" "$tmp/OMAStatements/S_oeis_a306599.lean"
modules=(OctalDelay Residue Trace Mixing FiniteResidues AllDelays)
for module in "${modules[@]}"; do cp "$src/$module.lean" "$tmp/"; done
cd "$project"
lake env sh -c '
  set -eu
  tmp=$1
  shift
  export LEAN_PATH="$tmp:${LEAN_PATH:-}"
  lean --version
  lean -R "$tmp" -o "$tmp/OMAStatements/S_oeis_a306599.olean" "$tmp/OMAStatements/S_oeis_a306599.lean"
  for module in "$@"; do
    lean -DwarningAsError=true -R "$tmp" -o "$tmp/$module.olean" "$tmp/$module.lean"
  done
' sh "$tmp" "${modules[@]}"
python3 - "$tmp" <<'PY'
from pathlib import Path
import re
import os
import subprocess
import sys

root = Path(sys.argv[1])
theorems = [
    "step_copy", "palindrome_copy", "first_hit_copy", "first_hit_in_residue",
    "bound_on_multiples_iff", "main_iff_first_bound", "first_hit_tail", "checkTrace_sound",
    "common_step_frame", "all_residues_of_pair", "checkResidues_sound",
    "explicit_first_hit", "all_delays_through_165",
]
audit = root / "Audit.lean"
audit.write_text("import AllDelays\n" + "".join("#print axioms OctalDelay." + name + "\n" for name in theorems))
env = os.environ.copy()
env["LEAN_PATH"] = str(root) + os.pathsep + subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
lean = subprocess.check_output(["lake", "env", "which", "lean"], text=True).strip()
out = subprocess.check_output([lean, "-R", str(root), str(audit)], env=env, text=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in theorems:
    pattern = re.escape("'OctalDelay." + name + "'")
    hit = re.search(pattern + r" depends on axioms: \[([^\]]*)\]", out)
    if hit:
        axioms = {ax.strip() for ax in hit.group(1).split(",") if ax.strip()}
        assert axioms <= allowed, (name, axioms - allowed)
    else:
        assert re.search(pattern + r" does not depend on any axioms", out), name
print("Lean verified the exact 165-step trajectory and all delays 0 through 165 in every odd-modulus residue class.")
print("Audited", len(theorems), "supporting theorems against the project's permitted axioms.")
PY
