#!/usr/bin/env bash
set -euo pipefail

src=$(cd "$(dirname "$0")" && pwd)
library=$(cd "${1:?Pass the path to the pinned hofstadter_g checkout}" && pwd)
commit=de2bc29a0b3a7dc1f57baf1131353856ee74ddf7
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
modules=(MoreLib/MoreTac MoreLib/MoreFun MoreLib/MoreList MoreLib/DeltaList Fib FunG GenFib GenG DirectGrowth)
mkdir -p "$work/MoreLib"
for module in "${modules[@]}"; do
  git -C "$library" show "$commit:$module.v" > "$work/$module.v"
done
cp "$src/DelayedOrder.v" "$work/"
cd "$work"
coqc --version
for module in "${modules[@]}" DelayedOrder; do
  coqc -q -R . Hofstadter "$module.v"
done
coqchk -silent -R . Hofstadter Hofstadter.DelayedOrder
printf '%s\n' 'From Hofstadter Require Import DelayedOrder.' > Check.v
awk '/^(Lemma|Theorem) / {print "Print Assumptions PlattOrder." $2 "."}' DelayedOrder.v >> Check.v
expected=$(grep -c '^Print Assumptions' Check.v)
test "$expected" -gt 0
coqc -q -R . Hofstadter Check.v > assumptions.txt
test "$(grep -cx 'Closed under the global context' assumptions.txt)" = "$expected"
echo "Rocq rechecked the dependency graph. All $expected local theorem assumption reports are closed."
