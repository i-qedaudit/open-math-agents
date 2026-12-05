#!/usr/bin/env bash
set -euo pipefail

if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

modules=(AlternatingWords GridCoefficient HamiltonPaths FieldVandermonde Positions Survivors
         IntervalPolynomials CentralCoefficient NaturalCoefficient FactorialValuation FactorialUnits
         FiniteDifferences IntegralNormalization DerivativeTerms ChronologicalPoints PrimePowerResult
         WronskianOperators)
for module in "${modules[@]}"; do cp "$src/$module.lean" "$work/"; done

python3 - "$work" "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
modules = sys.argv[2:]
names = []
for module in modules:
    source = (root / f"{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source), module
    for match in re.finditer(r"^(?:@\[[^\]\n]+\][ \t]+)?theorem (\w+)", source, re.M):
        names.append("Wronskian." + match.group(1))
assert len(names) == len(set(names))
required = {"grid_coefficient", "saturated_word", "field_vand_fourth", "path_sum",
            "sum_far_grid", "coefficient_prime_power", "normalization_dvd", "constant_spec",
            "prime_power_congruence", "translated_derivatives", "operator_identity",
            "monomialWronskian_eq", "operator_conjecture_8_6", "operator_prime_power_valuation",
            "operator_prime_power_congruence"}
assert {"Wronskian." + name for name in required} <= set(names)
(root / "Audit.lean").write_text(
    "".join(f"import {module}\n" for module in modules)
    + """\nexample (p : ℕ) [Fact p.Prime] :
    padicValInt p (Wronskian.operatorConstant p) = p - 1 :=
  Wronskian.operator_conjecture_8_6 p
example (p a : ℕ) [Fact p.Prime] (ha : 0 < a) :
    padicValInt p (Wronskian.operatorConstant (p ^ a)) =
      a * p ^ a - (p ^ a - 1) / (p - 1) :=
  Wronskian.operator_prime_power_valuation p a ha.ne'
example (p a : ℕ) [Fact p.Prime] (ha : 0 < a) :
    let E := a * p ^ a - (p ^ a - 1) / (p - 1)
    Wronskian.operatorConstant (p ^ a) ≡
      (p : ℤ)^E * ((-1 : ℤ)^(p*(p+1)/2))^a [ZMOD (p : ℤ)^(E+1)] :=
  Wronskian.operator_prime_power_congruence p a ha.ne'
"""
    + "".join(f"#print axioms {name}\n" for name in names)
)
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
