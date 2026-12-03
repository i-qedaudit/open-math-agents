set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/OMAStatements" "$work/OMAReductions"
cp "$root/statements/oeis-a223732.lean" "$work/OMAStatements/S_oeis_a223732.lean"
cp "$root/reductions/oeis-a223732.R1.lean" "$work/OMAReductions/R_oeis_a223732_R1.lean"
cp "$root/reductions/oeis-a223732.R1.H2.R2.lean" "$work/OMAReductions/R_oeis_a223732_R1_H2_R2.lean"
cp "$root/reductions/oeis-a223732.R1.H2.R2.H2.R1.lean" "$work/A223732Reduction.lean"
cp "$root"/research/primitive-three-squares/*.lean "$work/"
cd "$root/.oma/formal-conjectures"
lake env bash -c '
  set -euo pipefail
  work=$1
  shift
  export LEAN_PATH="$work:$LEAN_PATH"
  for m; do
    lean -j2 -DautoImplicit=false --root="$work" -o "$work/$m.olean" "$work/$m.lean"
  done
' _ "$work" OMAStatements/S_oeis_a223732 OMAReductions/R_oeis_a223732_R1 \
  OMAReductions/R_oeis_a223732_R1_H2_R2 A223732Reduction A223732ReducedForms \
  A223732ClassValues A223732SmallClasses A223732Original A223732Audit
