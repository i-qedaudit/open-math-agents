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
new=(PinnedPath PinnedScaling PinnedCoefficient PinGrading PinRows PinSelection PinSigns PinnedTheorem PinnedPaths FallingWeights)
for module in "${old[@]}"; do cp "$previous/$module.lean" "$work/"; done
for module in "${new[@]}"; do cp "$src/$module.lean" "$work/"; done

python3 - "$work" "${old[@]}" "${new[@]}" <<'PY'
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
    names.extend("Wronskian." + x for x in
                 re.findall(r"^(?:@\[[^\]\n]*\]\s*)?(?:theorem|lemma) ([\w.']+)", source, re.M))
assert len(names) == len(set(names))
required = {"operator_identity", "pinned_path_vand", "coefficient_of_pin", "arm_term_identity",
            "pin_selects_word", "pinSign_four_steps", "pinSign_two_orders", "pin_numerator_value",
            "inadmissible_term_zero", "pinned_path_conjecture", "word_weight", "signed_pinned_sum"}
assert {"Wronskian." + name for name in required} <= set(names)
audit = """import FallingWeights
open Wronskian Finset
noncomputable section
open Classical in
example (p k : ℕ) (hp : 0 < p) (hk : k ≤ 2*p-1) :
    let m := 2*p-1
    (∑ σ ∈ (univ : Finset (Equiv.Perm (Fin (m+1)))).filter (fun σ =>
      σ 0 = 0 ∧ (∀ j ≤ m, j*p ≤ ∑ i, if m-j < i.val then (σ i).val else 0) ∧
        (∑ i, if m-k < i.val then (σ i).val else 0) = k*p),
      (Equiv.Perm.sign σ : ℤ) * (fallingWalk p
        (List.ofFn (fun i : Fin m => (σ i.succ.rev).val)) (σ (0 : Fin (m+1)).rev).val : ℚ) /
        (monomialWronskian m:ℚ)) =
      (-1:ℚ)^((k+1).choose 2+k*p) * (operatorConstant p:ℚ) := by
  classical
  simpa only [pinnedPaths, admissibleWord, suffixDegree, and_assoc, fallingWeight, backwardDegrees]
    using signed_pinned_sum p k hp hk

example (p k : ℕ) (hp : 0 < p) (hk : k ≤ 2*p-1) :
    pinnedNumerator p (2*p-1) k =
        (superfactorial (2*p):ℤ) * ((-1:ℤ)^((k+1).choose 2+k*p) * (constant p:ℤ)) := by
  simpa only [pinSign, monomialWronskian_eq, operatorConstant_eq p hp,
    show 2*p-1+1=2*p by omega] using pin_numerator_value p k hp hk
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
    lean -j 2 -DwarningAsError=true -R "$work" -o "$work/$module.olean" "$work/$module.lean"
  done
  lean -j 2 -DwarningAsError=true -R "$work" "$work/Audit.lean" > "$work/axioms.txt"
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
print(f"Audited all {len(names)} public theorems.")
print("Axioms used:", ", ".join(sorted(used)))
PY
