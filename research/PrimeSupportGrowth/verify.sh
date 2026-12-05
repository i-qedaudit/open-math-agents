#!/usr/bin/env bash
set -euo pipefail

if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
original=${2:-"$src/../../statements/oeis-a396949.lean"}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

modules=(ExponentProfiles FactorBudget SupportCounts SupportFamilies PrimeRanks Strata
         BinomialEntropy CutoffExpansion Saddle ShellBinomial)
mkdir "$work/OMAStatements"
cp "$src/Source.lean" "$work/OMAStatements/S_oeis_a396949.lean"
for module in "${modules[@]}"; do cp "$src/$module.lean" "$work/"; done

python3 - "$work" "$original" "${modules[@]}" <<'PY'
from hashlib import sha1
from pathlib import Path
import re
import sys

root, reference = map(Path, sys.argv[1:3])
source = (root / "OMAStatements/S_oeis_a396949.lean").read_bytes()

def blob(data):
    return sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

assert blob(source) == "79ac901440a0af82e7778d2a9a460aab28a9dc33"
if reference.is_file():
    original = reference.read_bytes()
    assert blob(original) == "bd084254ff63108d2d7b58798d00a0610cb7e79f"
    prefix, separator, _ = original.partition(b"def conjecture : Prop :=")
    assert separator and source == prefix + b"end OMA.S_oeis_a396949\n"
    print("Matched the definitions against the pinned upstream statement.", flush=True)
names = []
modules = sys.argv[3:]
for module in modules:
    code = (root / f"{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", code)
    names.extend(re.findall(r"^theorem ([A-Za-z0-9_]+)", code, re.M))
assert len(names) == len(set(names))
assert {"card_profile", "lower_fiber", "upper_fiber", "count_eq_sum_fibers",
        "support_product_bound", "exchange_penalty", "stratum_lower", "stratum_upper",
        "split_family_bound", "log_choose_limit", "inverse_cutoff_limit",
        "shellValue_lt_max", "binomial_shell_limit"} <= set(names)
names = ["PrimeSupportGrowth." + name for name in names]
(root / "Audit.lean").write_text(
    "".join("import " + module + "\n" for module in modules) +
    "".join("#print axioms " + name + "\n" for name in names)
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
  for module in OMAStatements/S_oeis_a396949 "$@"; do
    lean -DwarningAsError=true -R "$work" -o "$work/$module.olean" "$work/$module.lean"
  done
  lean -DwarningAsError=true -R "$work" "$work/Audit.lean" > "$work/axioms.txt"
' sh "$work" "${modules[@]}"

python3 - "$work" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
names = (root / "names.txt").read_text().splitlines()
output = (root / "axioms.txt").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    pattern = re.escape("'" + name + "'")
    match = re.search(pattern + r" depends on axioms: \[([^\]]*)\]", output)
    if match:
        used = {part.strip() for part in match.group(1).split(",") if part.strip()}
        if used - allowed:
            raise SystemExit(f"Unexpected axioms for {name}: {used - allowed}")
    elif not re.search(pattern + r" does not depend on any axioms", output):
        raise SystemExit(f"Missing axiom report for {name}")
print(f"Audited {len(names)} public theorems. All axiom reports passed.")
PY
