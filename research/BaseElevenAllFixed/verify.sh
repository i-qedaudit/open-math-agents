#!/usr/bin/env bash
# Run from the pinned formal-conjectures checkout (9097e2f90e66, Lean 4.33.1) with its Mathlib cache.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
python3 "$source_dir/GenerateElevenFixedCases.py" --check "$source_dir"
lake env bash -euo pipefail -s -- "$source_dir" "$build_dir" <<'BUILD'
source_dir=$1
build_dir=$2
export LEAN_PATH="$build_dir:$LEAN_PATH"
python3 - "$source_dir" "$build_dir" <<'MODULES'
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import threading
import subprocess
import sys

source, build = (Path(p) for p in sys.argv[1:])
files = [
    'KaprekarDigits.lean',
    'DyadicFixedPoints/DyadicFixedTree.lean',
    'KaprekarZero/KaprekarWidth.lean',
    'BaseElevenFixedPoints/ElevenWidthArithmetic.lean',
    'KaprekarZero/KaprekarTwo.lean',
    'KaprekarZero/KaprekarNatural.lean',
    'OddBasePeriods/LiftCore.lean',
    'OddBasePeriods/LiftBags.lean',
    'OddBasePeriods/LiftLayers.lean',
    'OddBasePeriods/LiftRuns.lean',
    'DyadicFixedPoints/DyadicFixedRank.lean',
    'OddBasePeriods/LiftOrbit.lean',
    'OddBasePeriods/LiftFamily.lean',
    'OddBasePeriods/LiftTail.lean',
    'OddBasePeriods/LiftEntry.lean',
    'OddBasePeriods/LiftDyadic.lean',
    'OddBasePeriods/LiftCycle.lean',
    'OddBasePeriods/LiftRegular.lean',
    'BaseNineCycles/NinePairs.lean',
    'BaseNineFixedPoints/NineFixedCore.lean',
    'PrimitiveFixedPoints/FixedTransport.lean',
    'BaseElevenAllFixed/NestedKaprekarBands.lean',
    'OddBaseFixedOrbits/OddFixedPairs.lean',
    'OddBaseFixedOrbits/OddFixedFrame.lean',
    'PrimitiveFixedPoints/FixedSubgroup.lean',
    'OddBaseFixedOrbits/OddFixedBands.lean',
    'BaseElevenAllFixed/KaprekarFixedBalance.lean',
    'OddBaseFixedOrbits/OddFixedCenter.lean',
    'OddBaseFixedOrbits/OddFixedMass.lean',
    'BaseElevenAllFixed/NestedKaprekarGeometry.lean',
    'BaseElevenAllFixed/KaprekarFixedObstruction.lean',
    'BaseElevenAllFixed/KaprekarBandRealization.lean',
    'OddBaseFixedOrbits/OddFixedStructure.lean',
    'OddBaseFixedOrbits/OddFixedDecompose.lean',
    'BaseElevenAllFixed/KaprekarFixedSupport.lean',
    'OddBaseFixedOrbits/OddFixedNatural.lean',
    'DyadicFixedPoints/OddCutRows.lean',
    'OddBaseFixedOrbits/OddFixedOrbits.lean',
    'BaseElevenAllFixed/KaprekarBoxCertificate.lean',
    'DyadicFixedPoints/DyadicFixedBands.lean',
    'BaseElevenFixedPoints/OddFixedUnitGap.lean',
    'OddBaseFixedOrbits/OddFixedClassification.lean',
    'BaseElevenAllFixed/ElevenFixedWeights.lean',
    'DyadicFixedPoints/DyadicFixedCounts.lean',
    'TripleDyadicFixedPoints/TripleFixedBand.lean',
    'OddBaseFixedOrbits/OddFixedConsequences.lean',
    'BaseElevenAllFixed/ElevenSpecialBoxes.lean',
    'BaseElevenAllFixed/ElevenSpecialNumbers.lean',
    'DyadicFixedPoints/DyadicFixedNatural.lean',
    'BaseElevenAllFixed/ElevenSpecialCasesA.lean',
    'BaseElevenAllFixed/ElevenSpecialCasesB.lean',
    'BaseElevenAllFixed/ElevenSpecialCasesC.lean',
    'BaseElevenAllFixed/ElevenSpecialCasesD.lean',
    'TripleDyadicFixedPoints/TripleFixedView.lean',
    'DyadicFixedPoints/DyadicFixedClassification.lean',
    'BaseElevenAllFixed/ElevenSpecialCatalogue.lean',
    'BaseElevenFixedPoints/OddFixedEdges.lean',
    'TripleDyadicFixedPoints/TripleFixedChamber.lean',
    'BaseElevenAllFixed/ElevenSpecialRegular.lean',
    'BaseElevenFixedPoints/ElevenFixedShape.lean',
    'BaseElevenAllFixed/ElevenSpecialParameters.lean',
    'BaseElevenFixedPoints/ElevenAlignedRows.lean',
    'BaseElevenFixedPoints/ElevenFixedCore.lean',
    'BaseElevenFixedPoints/ElevenFixedInteger.lean',
    'BaseElevenFixedPoints/ElevenFixedPrimitive.lean',
    'BaseElevenFixedPoints/ElevenFixedWidths.lean',
    'BaseElevenAllFixed/ElevenAllFixed.lean',
    'BaseElevenAllFixed/ElevenFixedCount.lean',
    'BaseElevenAllFixed/ElevenSpecialDigits.lean',
]
paths = {Path(name).stem: source.parent/name for name in files}
deps = {m: set(re.findall(r"^import (\w+)", p.read_text(), re.M)) & paths.keys()
        for m, p in paths.items()}
order = TopologicalSorter(deps)
order.prepare()
heavy = {"ElevenSpecialCases"+c for c in "ABCD"}
large_compiles = threading.BoundedSemaphore(2)


def compile_module(m):
    path = paths[m]
    args = ["lean", "-R", str(path.parent), "-o", str(build/(m+".olean")), str(path)]
    if m in heavy:
        with large_compiles:
            subprocess.run(args, check=True)
    else:
        subprocess.run(args, check=True)


with ThreadPoolExecutor(max_workers=min(3, os.cpu_count() or 1)) as workers:
    running = {}
    while order.is_active():
        for m in order.get_ready():
            running[workers.submit(compile_module, m)] = m
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in finished:
            task.result()
            order.done(running.pop(task))
MODULES
cat > "$build_dir/Audit.lean" <<'AUDIT'
import ElevenSpecialDigits
#print axioms NestedKaprekarBands.compress
#print axioms KaprekarFixedBalance.heads
#print axioms KaprekarFixedBalance.lasts
#print axioms KaprekarFixedBalance.accounting
#print axioms KaprekarFixedBalance.fixed_word
#print axioms KaprekarFixedBalance.necessary
#print axioms KaprekarFixedObstruction.admissible
#print axioms KaprekarFixedSupport.necessary
#print axioms KaprekarFixedSupport.absent
#print axioms NestedKaprekarGeometry.refl
#print axioms NestedKaprekarGeometry.trans
#print axioms NestedKaprekarGeometry.antisymm
#print axioms NestedKaprekarGeometry.ordered
#print axioms NestedKaprekarGeometry.nodup
#print axioms NestedKaprekarGeometry.from_support
#print axioms NestedKaprekarGeometry.pairs_comparable
#print axioms NestedKaprekarGeometry.extremes
#print axioms KaprekarBoxCertificate.sound
#print axioms ElevenFixedWeights.catalog_ordered
#print axioms ElevenSpecialBoxes.member
#print axioms ElevenSpecialBoxes.digit_mem
#print axioms ElevenSpecialBoxes.interval_mem
#print axioms ElevenSpecialBoxes.whole
#print axioms ElevenSpecialCasesA.row0
#print axioms ElevenSpecialCasesB.row1
#print axioms ElevenSpecialCasesC.row2
#print axioms ElevenSpecialCasesC.row3
#print axioms ElevenSpecialCasesD.row4
#print axioms ElevenSpecialCasesD.row5
#print axioms ElevenSpecialCasesD.row6
#print axioms ElevenSpecialCasesD.row7
#print axioms ElevenSpecialCasesD.row8
#print axioms ElevenSpecialCasesD.row9
#print axioms ElevenSpecialCatalogue.checked
#print axioms ElevenSpecialCatalogue.shapes
#print axioms KaprekarBandRealization.indicator_sum
#print axioms KaprekarBandRealization.fixed_perm
#print axioms KaprekarBandRealization.digits_injective
#print axioms KaprekarBandRealization.realization
#print axioms KaprekarBandRealization.ordered_source
#print axioms KaprekarBandRealization.balanced
#print axioms ElevenSpecialNumbers.properties
#print axioms ElevenSpecialNumbers.digit_length
#print axioms ElevenSpecialNumbers.positive
#print axioms ElevenSpecialNumbers.zero_count
#print axioms ElevenSpecialNumbers.special
#print axioms ElevenSpecialNumbers.top_count
#print axioms ElevenSpecialNumbers.injective
#print axioms ElevenSpecialNumbers.examples
#print axioms ElevenSpecialRegular.alternatives
#print axioms ElevenSpecialRegular.regular_of_pattern
#print axioms ElevenSpecialParameters.parameters
#print axioms ElevenAllFixed.special_iff
#print axioms ElevenAllFixed.classification
#print axioms ElevenAllFixed.index_member
#print axioms ElevenAllFixed.enumeration
#print axioms ElevenAllFixed.count
#print axioms ElevenAllFixed.overlap
#print axioms ElevenAllFixed.positive_width
#print axioms ElevenAllFixed.last_missing
#print axioms ElevenFixedCount.mem_parameters
#print axioms ElevenFixedCount.regular_inj
#print axioms ElevenFixedCount.separation
#print axioms ElevenFixedCount.enumeration
#print axioms ElevenFixedCount.total
#print axioms ElevenFixedCount.split_width
#print axioms ElevenSpecialDigits.displayed
#print axioms ElevenSpecialDigits.special_expansion
AUDIT
lean "$build_dir/Audit.lean" > "$build_dir/axioms.txt"
python3 - "$build_dir/Audit.lean" "$build_dir/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", Path(sys.argv[1]).read_text(), re.M)
lines = Path(sys.argv[2]).read_text().splitlines()
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(lines) != len(expected):
    raise SystemExit("Incomplete axiom report")
for theorem, line in zip(expected, lines):
    empty = f"'{theorem}' does not depend on any axioms"
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    if line != empty:
        if not match or match[1] != theorem or set(match[2].split(", ")) - allowed:
            raise SystemExit("Unexpected axiom report: " + line)
    print(line)
PY
BUILD
