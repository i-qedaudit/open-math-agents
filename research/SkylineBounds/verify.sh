#!/usr/bin/env bash
set -euo pipefail
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
test "$(git hash-object "$src/Source.lean")" = 38b306d915a7c7381e76a8d04706ae5ff40a9caf
mkdir -p "$tmp/OMAStatements"
cp "$src/Source.lean" "$tmp/OMAStatements/S_oeis_a401614.lean"
modules=(SkylineBlocks SkylineCheck ArrayCheck HeightDistribution Witnesses)
for module in "${modules[@]}"; do cp "$src/$module.lean" "$tmp/"; done
python3 - "$tmp" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
modules = ["SkylineBlocks", "SkylineCheck", "ArrayCheck", "HeightDistribution", "Witnesses"]
names = [name for module in modules for name in
         re.findall(r"^theorem ([a-zA-Z0-9_]+)", (root / (module + ".lean")).read_text(), re.M)]
assert len(names) == len(set(names))
assert all(f"upper{n}" in names and f"isValid{n}" in names for n in range(36, 56))
assert {"factorial_tail", "bounded_height_length", "rawChecked_iff", "exceptional_blocked"} <= set(names)
qualified = ["SkylineBlocks." + name for name in names]
(root / "names.txt").write_text("\n".join(qualified))
(root / "Audit.lean").write_text("import HeightDistribution\nimport Witnesses\n" +
                                  "".join("#print axioms " + name + "\n" for name in qualified))
PY
cd "$project"
lake env sh -c '
  set -eu
  tmp=$1
  shift
  export LEAN_PATH="$tmp:${LEAN_PATH:-}"
  lean --version
  lean -R "$tmp" -o "$tmp/OMAStatements/S_oeis_a401614.olean" "$tmp/OMAStatements/S_oeis_a401614.lean"
  for module in "$@"; do
    lean -DwarningAsError=true -R "$tmp" -o "$tmp/$module.olean" "$tmp/$module.lean"
  done
  lean -R "$tmp" "$tmp/Audit.lean" > "$tmp/axioms.txt"
' sh "$tmp" "${modules[@]}"
python3 - "$tmp" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
names = (root / "names.txt").read_text().splitlines()
out = (root / "axioms.txt").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    prefix = re.escape("'" + name + "'")
    match = re.search(prefix + r" depends on axioms: \[([^\]]*)\]", out)
    if match:
        extra = {x.strip() for x in match.group(1).split(",") if x.strip()} - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {extra}")
    elif not re.search(prefix + r" does not depend on any axioms", out):
        raise SystemExit(f"Missing axiom report for {name}")
print(f"Audited {len(names)} public theorems against the project's permitted axioms.")
PY
