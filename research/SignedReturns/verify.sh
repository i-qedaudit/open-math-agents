#!/usr/bin/env bash
set -euo pipefail
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

previous=$(cd "${2:-$src/../SignedBallot}" && pwd)
old=(BallotInsertion AlternatingDeletion BallotWalks BallotDominance SignedClassification ExtremalOrder SymmetricWalks ZeroTotalWalks LateParity)
new=(StrictWalks ExcursionParity OneReturn BlockPermutations BlockSigns ReflectedSubsets SymmetricSelections BlockWalks BlockEvaluation FirstReturn ReturnStirling UnitTransform ExactReturns MarkedReturns LateMarked ExactCuts)
modules=("${old[@]}" "${new[@]}")
for module in "${old[@]}"; do cp "$previous/$module.lean" "$work/"; done
for module in "${new[@]}"; do cp "$src/$module.lean" "$work/"; done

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
    namespace, = re.findall(r"^namespace (SignedBallot|SignedReturns)$", source, re.M)
    for name in re.findall(r"^(?:@\[[^\]\n]*\]\s*)?(?:theorem|lemma) ([\w.']+)", source, re.M):
        names.append(namespace + "." + name)
assert len(names) == len(set(names))
required = {
    "SignedBallot.zero_total_classification", "SignedReturns.proper_reciprocity",
    "SignedReturns.combine", "SignedReturns.first_event_blocks", "SignedReturns.scalar_renewal",
    "SignedReturns.exact_formula", "SignedReturns.marked_formula", "SignedReturns.late_return_even",
    "SignedReturns.late_return_odd", "SignedReturns.late_marked_formula", "SignedReturns.late_exactCuts_formula",
}
assert required <= set(names)
audit = """import ExactReturns
import ExactCuts

open Equiv SignedBallot SignedReturns
open scoped BigOperators Classical

private def labelSum {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then ((σ i).val : ℝ)+1 else 0

private noncomputable def fixedReturns (n r : ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin n) =>
    ((∀ k : Fin (n+1), labelSum σ k.val ≤ (k.val : ℝ)*((n : ℝ)+1)/2) ∧
     (Finset.univ.filter fun k : Fin (n+1) =>
       0 < k.val ∧ labelSum σ k.val = (k.val : ℝ)*((n : ℝ)+1)/2).card = r) ∧
     (Perm.sign σ : ℤ) = s).card

private theorem fixed_eq (n r : ℕ) (s : ℤ) : fixedReturns n r s = lateExactCount n r s := by
  unfold fixedReturns lateExactCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro σ _
  rfl

example (q r : ℕ) : (fixedReturns (2*q) r 1 : ℤ) - fixedReturns (2*q) r (-1) =
    (-1 : ℤ)^(q-r) * (r.factorial : ℤ) * (q.stirlingSecond r : ℤ) := by
  simp only [fixed_eq,late_return_even]

example (q r : ℕ) : (fixedReturns (2*q+1) r 1 : ℤ) - fixedReturns (2*q+1) r (-1) =
    (-1 : ℤ)^q * (-1 : ℤ)^(q+1-r) * (r.factorial : ℤ) * ((q+1).stirlingSecond r : ℤ) := by
  simp only [fixed_eq,late_return_odd]

private noncomputable def prescribed (ds : List ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin ds.sum) =>
    ((∀ k : Fin (ds.sum+1), labelSum σ k.val ≤ (k.val : ℝ)*((ds.sum : ℝ)+1)/2) ∧
     ∀ k ∈ cutTimes ds, labelSum σ k = (k : ℝ)*((ds.sum : ℝ)+1)/2) ∧
    (Perm.sign σ : ℤ) = s).card

private theorem prescribed_eq (ds : List ℕ) (s : ℤ) : prescribed ds s = lateMarkedCount ds s := by
  unfold prescribed lateMarkedCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro σ _
  rfl

example (ds : List ℕ) : (prescribed ds 1 : ℤ) - prescribed ds (-1) =
    if (ds.map (fun d => d%2)).sum = ds.sum%2 then
      orientation ds.sum * (((ds.sum/2).factorial / (ds.map (fun d => (d/2).factorial)).prod : ℕ) : ℤ)
    else 0 := by
  simp only [prescribed_eq]
  exact late_marked_formula ds

example (r N : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) (h : ¬∀ i, x i.rev = -x i) :
    signedFor (fun y => (legal y ∧ (∑ i, y i)=0) ∧ (returnTimes y).card=r) x = 0 := by
  change signedFor (exactEvent r) x = 0
  change ¬symmetric x at h
  rw [exact_formula r N x hx,if_neg h]

private noncomputable def exactlyPrescribed (ds : List ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin ds.sum) =>
    ((∀ k : Fin (ds.sum+1), labelSum σ k.val ≤ (k.val : ℝ)*((ds.sum : ℝ)+1)/2) ∧
     ∀ k : Fin (ds.sum+1), labelSum σ k.val = (k.val : ℝ)*((ds.sum : ℝ)+1)/2 ↔ k.val ∈ cutTimes ds) ∧
    (Perm.sign σ : ℤ)=s).card

private theorem exactly_eq (ds : List ℕ) (s : ℤ) : exactlyPrescribed ds s = lateCutCount ds s := by
  unfold exactlyPrescribed lateCutCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro σ _
  rfl

example (ds : List ℕ) (hd : ∀ d ∈ ds, 0<d) : (exactlyPrescribed ds 1 : ℤ) - exactlyPrescribed ds (-1) =
    if (ds.map (fun d => d%2)).sum = ds.sum%2 then
      orientation ds.sum * (-1 : ℤ)^((ds.sum+1)/2-ds.length) *
        (((ds.sum/2).factorial / (ds.map (fun d => (d/2).factorial)).prod : ℕ) : ℤ)
    else 0 := by
  simp only [exactly_eq]
  exact late_exactCuts_formula ds hd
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
  if ! lean -j 2 -DwarningAsError=true -R "$work" "$work/Audit.lean" > "$work/axioms.txt"; then cat "$work/axioms.txt" >&2; exit 1; fi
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
