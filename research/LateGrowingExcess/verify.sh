#!/usr/bin/env bash
set -euo pipefail
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

modules=(PrefixMinimum PointedWords WordAlphabets PointedRecurrence ExcessFormula ZeroProbability UniformRatio ProperBlocks LocalWeights FoldedSum LatePermutations LatticeParity ParityLimit FirstCorrection)
for module in "${modules[@]}"; do cp "$src/$module.lean" "$work/"; done

python3 - "$work" "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
names = []
for module in sys.argv[2:]:
    source = (root / (module + ".lean")).read_text()
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
        raise SystemExit(f"Unexpected proof dependency in {module}")
    for name in re.findall(r"^(?:@\[[^\]\n]*\]\s*)?(?:theorem|lemma) ([\w.']+)", source, re.M):
        names.append("LateGrowing." + name)
assert len(names) == len(set(names))
required = {"pointed_recurrence", "excess_formula", "ratio_uniform", "late_count", "pair_count",
            "forbidden_size", "bad_count_bound", "local_weight_limit", "folded_limit",
            "first_corrections_of_lattice_estimates", "adjacent_comparison"}
assert {"LateGrowing." + name for name in required} <= set(names)
audit = """import FirstCorrection
open LateGrowing Finset
example (A : Finset ℤ) (hz : total A = 0) :
    A.card * countWeak A = ∑ B ∈ remnants A, countWeak B * (A \\\\ B).card.factorial :=
  pointed_recurrence A hz
example (r k : ℕ) : zeroProbability (alphabet (2*r+2)) (2*k+1) = 0 :=
  forbidden_probability r k
example (m : ℕ) : (zeroSets (alphabet m) 2).card = m/2 := pair_count m
example (m : ℕ) : (lateWords m).card = countWeak (alphabet m) := late_count m
""".replace("\\\\", "\\")
(root / "Audit.lean").write_text(audit + "".join(f"\n#print axioms {name}" for name in names) + "\n")
(root / "names.txt").write_text("\n".join(names))
PY

cd "$project"
lake env bash -c '
  set -euo pipefail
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
' bash "$work" "${modules[@]}"

python3 - "$work" <<'PY'
from pathlib import Path
import re
import sys

work = Path(sys.argv[1])
output = (work / "axioms.txt").read_text()
names = (work / "names.txt").read_text().splitlines()
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = set()
for name in names:
    prefix = re.escape("'" + name + "'")
    match = re.search(prefix + r" depends on axioms: \[([^\]]*)\]", output)
    if match:
        deps = {x.strip() for x in match[1].split(",") if x.strip()}
        if deps - allowed:
            raise SystemExit(f"Unexpected axioms for {name}: {deps-allowed}")
        used.update(deps)
    elif not re.search(prefix + r" does not depend on any axioms", output):
        raise SystemExit(f"No kernel report for {name}")
print(f"Audited all {len(names)} public theorems.")
print("Axioms used:", ", ".join(sorted(used)))
PY
