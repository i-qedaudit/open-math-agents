#!/usr/bin/env bash
set -euo pipefail

if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

base=$(cd "${2:-$src/../WronskianValuation}" && pwd)
old=(AlternatingWords HamiltonPaths GridCoefficient Positions IntervalPolynomials FieldVandermonde Survivors CentralCoefficient NaturalCoefficient FactorialValuation FiniteDifferences IntegralNormalization)
new=(ForestFractions MatchingSupport NonedgeCoefficient ParentTree TreeCoefficient GreeneForest ExtensionWords TreeExpansion TreeImbalance ExtensionOrder DominoCancellation DominoPairs ContractedOrders MatchingSign TreeMatching LeafExtraction TreeWeights PinnedTreeWalk BlockPermutations ShuffleCrossing AlternatingSelections ShuffleEnumeration OrderedBlocks ArmOrders JointPinFormula)
modules=("${old[@]}" "${new[@]}")
for module in "${old[@]}"; do cp "$base/$module.lean" "$work/"; done
for module in "${new[@]}" CheckedStatements; do cp "$src/$module.lean" "$work/"; done

python3 - "$work" "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
modules = sys.argv[2:]
names = []
for module in modules:
    source=(root/f"{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",source),module
    namespaces=[]
    for line in source.splitlines():
        if m:=re.fullmatch(r"namespace ([\w.]+)",line):
            namespaces.append(m[1])
        elif m:=re.fullmatch(r"end ([\w.]+)",line):
            assert namespaces.pop()==m[1]
        elif m:=re.match(r"^(?:@\[[^]\n]+\][ \t]+)?(?:theorem|lemma) (\w+)",line):
            names.append(".".join([*namespaces,m[1]]))
assert len(names)==len(set(names))
required={"Wronskian.sum_far_grid","TreeWronskian.greene_forest"}
required.update("TreeWronskian.ParentTree."+n for n in ("full_expansion","extension_order","prime_power_imbalance","prime_power_vanish","matching_unique","imbalance_domino","domino_card","matched_sign","imbalance_matching","prime_power_matching","leaf_coefficient","signed_tree_weights","signed_pinned_coefficient","pinned_weight_congruence"))
required.update("TreeWronskian."+n for n in ("shuffle_sum_formula","blockSum_formula","ordered_arms","spider_imbalance","multinomial_quotient","joint_pin_formula","joint_pin_reading_order"))
assert required<=set(names)
checked=(root/"CheckedStatements.lean").read_text()
assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",checked)
(root/"Audit.lean").write_text(checked+"\n"+"".join(f"#print axioms {n}\n" for n in names))
(root/"names.txt").write_text("\n".join(names))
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
  if ! lean -j 2 -DwarningAsError=true -R "$work" "$work/Audit.lean" > "$work/axioms.txt"; then cat "$work/axioms.txt" >&2; exit 1; fi
  for module in "$@"; do leanchecker "$module"; done
  echo "Kernel replay passed for all $# modules."
' sh "$work" "${modules[@]}"

python3 - "$work" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
names = (root / "names.txt").read_text().splitlines()
output = (root / "axioms.txt").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = set()
for name in names:
    prefix = re.escape("'" + name + "'")
    match = re.search(prefix + r" depends on axioms: \[([^\]]*)\]", output)
    if match:
        axioms = {part.strip() for part in match.group(1).split(",") if part.strip()}
        if axioms - allowed:
            raise SystemExit(f"Unexpected axioms for {name}: {axioms - allowed}")
        used.update(axioms)
    elif not re.search(prefix + r" does not depend on any axioms", output):
        raise SystemExit(f"Missing axiom report for {name}")
print(f"Audited {len(names)} public theorems. All axiom reports passed.")
print("Axioms used across the proof:", ", ".join(sorted(used)))
PY
