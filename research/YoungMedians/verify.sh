#!/usr/bin/env bash
# Run from a Lake project with Lean 4.33.1, the pinned Mathlib and its build cache.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
project=$(pwd -P)
mathlib=0df444a360eaa60ab8c11dca51a86af692955474
mathlib_dir="$project/.lake/packages/mathlib"
[[ -d "$mathlib_dir/Mathlib" ]] || mathlib_dir="$project"
[[ $(git -C "$mathlib_dir" rev-parse HEAD) == "$mathlib" ]] || { echo 'Mathlib revision mismatch' >&2; exit 1; }
[[ $(lake env lean --version) == 'Lean (version 4.33.1,'* ]] || { echo 'Lean version mismatch' >&2; exit 1; }

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
modules=(YoungIncidence YoungTransfer YoungBounds YoungWitnesses YoungSupport)
python3 - "$src" "$build" "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

source, build = map(Path, sys.argv[1:3])
modules = sys.argv[3:]
lines = [f'import {m}' for m in modules]
names = []
for module in modules:
    lean = (source / (module + '.lean')).read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', lean):
        raise SystemExit(f'Unexpected declaration or proof placeholder in {module}')
    declarations = re.findall(r'^(?:@\[[^\n]+?\]\s+)?(?:theorem|lemma)\s+(\w+)', lean, re.M)
    if not declarations:
        raise SystemExit(f'No theorems in {module}')
    names.extend(f'{module}.{name}' for name in declarations)
if len(names) != len(set(names)):
    raise SystemExit('Duplicate theorem name')
(build / 'Audit.lean').write_text('\n'.join(lines + [''] + ['#print axioms ' + n for n in names]) + '\n')
PY
lake env bash -euo pipefail -s -- "$src" "$build" "${modules[@]}" <<'LEAN'
src=$1
build=$2
shift 2
export LEAN_PATH="$build:$LEAN_PATH"
for module in "$@"; do
  cp "$src/$module.lean" "$build/$module.lean"
  lean -j 2 -DwarningAsError=true -R "$build" -o "$build/$module.olean" "$build/$module.lean"
done
lean -j 2 -DwarningAsError=true -R "$build" "$build/Audit.lean" > "$build/axioms.log" || { cat "$build/axioms.log" >&2; exit 1; }
LEAN
python3 - "$build" "${#modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

build = Path(sys.argv[1])
names = re.findall(r'^#print axioms (\S+)$', (build / 'Audit.lean').read_text(), re.M)
report = (build / 'axioms.log').read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, line in zip(names, report.splitlines(), strict=True):
    if line == f"'{name}' does not depend on any axioms":
        continue
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
    if not match or match[1] != name or set(match[2].split(', ')) - allowed:
        raise SystemExit(line)
print(report, end='')
print(f'Audited {len(names)} theorems in {sys.argv[2]} modules.')
PY
jobs=${YOUNG_JOBS:-3}
export PYTHONDONTWRITEBYTECODE=1
python3 "$src/VerifyYoung.py" --jobs "$jobs" > "$build/primes.txt"
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$src/VerifyYoung.cpp" -o "$build/verify-young"
"$build/verify-young" 3 5 7 11 13 17 > "$build/small.txt"
python3 "$src/census.py" --jobs "$jobs" --binary "$build/verify-young" 1 3 5 > "$build/orders.txt"
cmp "$src/certificates.txt" "$build/orders.txt"
python3 - "$build" <<'CHECK'
from pathlib import Path
import sys
build=Path(sys.argv[1])
def read(name):
    return {int(parts[0]): int(parts[-1]) for line in (build/name).read_text().splitlines()
            if (parts:=line.split()) and parts[0].isdigit()}
prime=read('primes.txt')
small=read('small.txt')
orders=read('orders.txt')
if len(prime)!=48 or len(small)!=6 or len(orders)!=126:
    raise SystemExit("Incomplete list of polygon orders")
both=orders | small
if any(value!=both.get(p) for p,value in prime.items()):
    raise SystemExit("Independent prime-order counts disagree")
print("Auxiliary prime product, determinant support, Gram bounds and density enclosure verified.")
print("Independent exact programs agree at all 48 prime orders through 227.")
print("Certified all 126 required auxiliary orders, with largest polygon order 1135.")
CHECK
