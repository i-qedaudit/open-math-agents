#!/usr/bin/env bash
set -euo pipefail

if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-.}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

modules=(SquareProgressions RootEnumeration FirstCounterexample InfiniteFamily)
for module in "${modules[@]}"; do cp "$src/$module.lean" "$work/"; done
python3 - "$work" "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
names = []
for module in sys.argv[2:]:
    code = (root / f"{module}.lean").read_text()
    assert not re.search(r"^\s*(axiom|sorry|admit)\b", code, re.M)
    names.extend(re.findall(r"^theorem ([a-zA-Z0-9_]+)", code, re.M))
assert len(names) == len(set(names))
assert {"conjecture_false", "term284", "leastScale284", "unique_minimizer284",
        "rootCandidates_complete", "leastScale_family", "strict_family",
        "unbounded_relative_error"} <= set(names)
(root / "Audit.lean").write_text(
    "import FirstCounterexample\nimport InfiniteFamily\n" +
    "".join(f"#print axioms SquareProgressions.{name}\n" for name in names)
)
(root / "names.txt").write_text("\n".join("SquareProgressions." + name for name in names))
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
    prefix = re.escape("'" + name + "'")
    match = re.search(prefix + r" depends on axioms: \[([^\]]*)\]", output)
    if match:
        used = {x.strip() for x in match.group(1).split(",") if x.strip()}
        if used - allowed:
            raise SystemExit(f"Unexpected axioms for {name}: {used - allowed}")
    elif not re.search(prefix + r" does not depend on any axioms", output):
        raise SystemExit(f"Missing axiom report for {name}")
print(f"Audited {len(names)} public theorems. All axiom reports passed.")
PY
