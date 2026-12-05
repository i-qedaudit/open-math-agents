#!/usr/bin/env bash
set -euo pipefail
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

modules=(BallotInsertion AlternatingDeletion BallotWalks BallotDominance SignedClassification ExtremalOrder SymmetricWalks ZeroTotalWalks LateParity)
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
        names.append("SignedBallot." + name)
assert len(names) == len(set(names))
required = {"walk_deletion", "alternating_deletion", "signed_walk_sum", "signed_walk_formula",
            "symmetric_even_count", "symmetric_odd_count", "vanishes_of_missing_opposite",
            "zero_total_classification", "even_late_growing", "odd_late_growing", "late_total_odd"}
assert {"SignedBallot." + name for name in required} <= set(names)
audit = """import LateParity
import ZeroTotalWalks

open SignedBallot Equiv
open scoped BigOperators Classical

private noncomputable def referenceCount (n : ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin n) =>
    (∀ k : Fin (n+1), (∑ i : Fin n, if i.val < k.val then ((σ i).val : ℝ)+1 else 0) ≤
      (k.val : ℝ) * ((n : ℝ)+1) / 2) ∧ (Perm.sign σ : ℤ) = s).card

private theorem reference_eq (n : ℕ) (s : ℤ) : referenceCount n s = lateCount n s := by
  unfold referenceCount lateCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro σ _
  rfl

example (q : ℕ) : (referenceCount (2*q) 1 : ℤ) - referenceCount (2*q) (-1) = 1 := by
  simp only [reference_eq, even_late_growing]

example (q : ℕ) : (referenceCount (2*q+1) 1 : ℤ) - referenceCount (2*q+1) (-1) = (-1 : ℤ)^q := by
  simp only [reference_eq, odd_late_growing]

example {n : ℕ} (x : Fin n → ℝ) (hs : magnitudeOrder x) :
    (∑ σ : Perm (Fin n), if (∀ k : Fin (n+1),
      (∑ i : Fin n, if i.val < k.val then x (σ i) else 0) ≤ 0)
      then (Perm.sign σ : ℤ) else 0) = indicator false (bits x) := signed_walk_sum x hs

example {n : ℕ} (x : Fin n → ℝ) (hs : StrictMono x) (hz : ∑ i, x i = 0) :
    walkSum x = if (∀ i, x i.rev = -x i) then (Perm.sign (extremes n) : ℤ) else 0 := by
  rw [zero_total_classification x hs hz]
  by_cases h : symmetric x
  · rw [if_pos h, if_pos (show ∀ i, x i.rev = -x i from h)]
  · rw [if_neg h, if_neg (show ¬∀ i, x i.rev = -x i from h)]
"""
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
    lean -j 2 -DwarningAsError=true -R "$work" -o "$work/$module.olean" "$work/$module.lean"
  done
  lean -j 2 -DwarningAsError=true -R "$work" "$work/Audit.lean" > "$work/axioms.txt"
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
