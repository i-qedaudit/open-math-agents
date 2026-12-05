#!/usr/bin/env bash
# Run from the pinned formal-conjectures project with its Mathlib cache.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
project=$(pwd -P)
mathlib="$project/.lake/packages/mathlib"
[[ -d "$mathlib/Mathlib" ]] || mathlib="$project"
[[ $(git -C "$mathlib" rev-parse HEAD) == 0df444a360eaa60ab8c11dca51a86af692955474 ]] || { echo 'Mathlib revision mismatch' >&2; exit 1; }
[[ $(lake env lean --version) == 'Lean (version 4.33.1,'* ]] || { echo 'Lean version mismatch' >&2; exit 1; }
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
modules=(YoungTorsionLines YoungTorsionLifts YoungSparseSlices)
python3 - "$src" "$build" "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys
source, build = map(Path, sys.argv[1:3])
lines = ['import ' + name for name in sys.argv[3:]]
decls = []
for name in sys.argv[3:]:
    content = (source / (name+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',content):
        raise SystemExit('Unexpected proof placeholder in '+name)
    theorem_names = re.findall(r'^(?:theorem|lemma)\s+(\w+)',content,re.M)
    if not theorem_names:
        raise SystemExit('No theorems in '+name)
    decls += [name+'.'+theorem for theorem in theorem_names]
(build/'Audit.lean').write_text('\n'.join(lines + [''] + ['#print axioms '+n for n in decls])+'\n')
PY
lake env bash -euo pipefail -s -- "$src" "$build" "${modules[@]}" <<'LEAN'
src=$1
build=$2
shift 2
export LEAN_PATH="$build:$LEAN_PATH"
cp "$src/../YoungPrimePowers/YoungSparse.lean" "$build/YoungSparse.lean"
lean -j 2 -DwarningAsError=true -R "$build" -o "$build/YoungSparse.olean" "$build/YoungSparse.lean"
for mod in "$@"; do
  cp "$src/$mod.lean" "$build/$mod.lean"
  lean -j 2 -DwarningAsError=true -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
done
lean -j 2 -DwarningAsError=true -R "$build" "$build/Audit.lean" > "$build/axioms.log" || { cat "$build/axioms.log" >&2; exit 1; }
LEAN
python3 - "$build" <<'PY'
from pathlib import Path
import re
import sys
build=Path(sys.argv[1])
names=re.findall(r'^#print axioms (\S+)$',(build/'Audit.lean').read_text(),re.M)
report=(build/'axioms.log').read_text()
allowed={'propext','Classical.choice','Quot.sound'}
for name,line in zip(names,report.splitlines(),strict=True):
    if line==f"'{name}' does not depend on any axioms":
        continue
    hit=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
    if not hit or hit[1]!=name or set(hit[2].split(', '))-allowed:
        raise SystemExit(line)
print(report,end='')
print(f'Audited {len(names)} supporting Lean theorems.')
PY
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$src/LineAudit.cpp" -o "$build/line-audit"
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$src/../YoungMedians/VerifyYoung.cpp" -o "$build/geometry"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$src:$src/../YoungPrimePowers"
runner=(python3)
if ! python3 -c 'import flint, sys; sys.exit(flint.__version__ != "0.9.0")' 2>/dev/null; then
  runner=(uv run --isolated --with python-flint==0.9.0 python)
fi
"${runner[@]}" "$src/Verify.py" "$build/geometry" "$build/line-audit" "$build" --jobs "${YOUNG_JOBS:-3}"
