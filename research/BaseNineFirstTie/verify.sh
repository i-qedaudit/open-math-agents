#!/usr/bin/env bash
# Run from the pinned formal-conjectures checkout (9097e2f90e66, Lean 4.33.1) with its Mathlib cache.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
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
import subprocess
import sys

source, build = (Path(p) for p in sys.argv[1:])
files = '''KaprekarDigits.lean
KaprekarZero/KaprekarWidth.lean
KaprekarZero/KaprekarTwo.lean
KaprekarZero/KaprekarNatural.lean
OddBasePeriods/LiftCore.lean
OddBasePeriods/LiftBags.lean
OddBasePeriods/LiftRuns.lean
OddBasePeriods/LiftFamily.lean
OddBasePeriods/LiftTail.lean
OddBasePeriods/LiftEntry.lean
OddBasePeriods/LiftDyadic.lean
OddBasePeriods/LiftCycle.lean
OddBasePeriods/LiftLayers.lean
OddBasePeriods/LiftOrbit.lean
OddBasePeriods/LiftRegular.lean
BaseNineFixedPoints/NineFixedCore.lean
PrimitiveFixedPoints/FixedTransport.lean
OddBaseFixedOrbits/OddFixedFrame.lean
PrimitiveFixedPoints/FixedSubgroup.lean
OddBaseFixedOrbits/OddFixedMass.lean
OddBaseFixedOrbits/OddFixedBands.lean
OddBaseFixedOrbits/OddFixedDecompose.lean
OddBaseFixedOrbits/OddFixedOrbits.lean
OddBaseFixedOrbits/OddFixedPairs.lean
OddBaseFixedOrbits/OddFixedCenter.lean
OddBaseFixedOrbits/OddFixedStructure.lean
OddBaseFixedOrbits/OddFixedNatural.lean
OddBaseFixedOrbits/OddFixedClassification.lean
OddBaseFixedOrbits/OddFixedConsequences.lean
DyadicCycleInequality/RegularCycleCore.lean
DyadicCycleInequality/RankRuns.lean
PrimitiveFixedPoints/FixedCounter.lean
LiftedCycleInequality/LiftedRangeCounts.lean
LiftedCycleInequality/KaprekarCutPairs.lean
DyadicFixedPoints/DyadicFixedTree.lean
DyadicFixedPoints/DyadicFixedRank.lean
DyadicFixedPoints/OddCutRows.lean
DyadicFixedPoints/DyadicFixedBands.lean
DyadicFixedPoints/DyadicFixedCounts.lean
DyadicFixedPoints/DyadicFixedNatural.lean
TripleDyadicFixedPoints/TripleFixedBand.lean
TripleDyadicFixedPoints/TripleFixedView.lean
TripleDyadicFixedPoints/TripleFixedChamber.lean
BaseTwentyOneFixedPoints/OddAdjacentRows.lean
BaseElevenFixedPoints/OddFixedEdges.lean
BaseTwentyOneFixedPoints/OddAdjacentLevels.lean
BaseTwentyOneFixedPoints/OddAdjacentFixed.lean
BaseElevenFixedPoints/OddFixedUnitGap.lean
BaseTwentyOneFixedPoints/TwentyOneFixedCore.lean
DyadicFixedPoints/DyadicFixedClassification.lean
TripleDyadicFixedPoints/TripleFixedCoverage.lean
BaseTwentyOneFixedPoints/TwentyOneFixedShape.lean
BaseTwentyOneFixedPoints/TwentyOneFixedInteger.lean
BaseTwentyOneFixedPoints/TwentyOneFixedInequality.lean
OddFixedPointInequality/OddFixedPrefix.lean
LiftedCycleInequality/CumulativeDigitView.lean
LiftedCycleInequality/KaprekarCoreCuts.lean
LiftedCycleInequality/PositiveCoreCuts.lean
BaseNineCycles/NinePairs.lean
BaseNineCycles/NineTable.lean
BaseNineCycles/NineOrbit.lean
BaseNineCycles/NineLift.lean
BaseNineCycles/NineLiteral.lean
BaseNineCycles/NineResults.lean
LiftedCycleInequality/NineCumulativeCuts.lean
OddBasePeriods/LiftResults.lean
LiftedCycleInequality/DyadicCycleCuts.lean
DyadicCycleInequality/DyadicSparseCore.lean
DyadicCycleInequality/DyadicCyclePatterns.lean
DyadicCycleInequality/DyadicStateCuts.lean
DyadicCycleInequality/MarkedPeriodicWalk.lean
DyadicCycleInequality/DyadicTailArithmetic.lean
DyadicCycleInequality/DyadicCycleTails.lean
DyadicCycleInequality/RankRunStep.lean
DyadicCycleInequality/DyadicGapCase0.lean
DyadicCycleInequality/DyadicGapCase1.lean
DyadicCycleInequality/DyadicGapCase2.lean
DyadicCycleInequality/DyadicGapCase3.lean
DyadicCycleInequality/DyadicGapCase4.lean
DyadicCycleInequality/DyadicGapCase5.lean
DyadicCycleInequality/DyadicGapCase6.lean
DyadicCycleInequality/DyadicCaseTransitions.lean
DyadicCycleInequality/DyadicPatternFacts.lean
DyadicCycleInequality/DyadicMarkedCycle.lean
LiftedCycleInequality/RepeatedCutPairs.lean
LiftedCycleInequality/RepeatedCutCard.lean
LiftedCycleInequality/KaprekarLiftLaw.lean
LiftedCycleInequality/LiftedPeriodicInequality.lean
LiftedCycleInequality/PeriodicCumulativeCuts.lean
LiftedCycleInequality/NineCumulativeOrbit.lean
LiftedCycleInequality/TwoPeriodicCycles.lean
DyadicCycleInequality/DyadicExcessCycle.lean
DyadicCycleInequality/SmallBaseCycleInequality.lean
LiftedCycleInequality/LiteralOrbitCertificate.lean
LiftedCycleInequality/SeventeenCycleWitness.lean
DyadicCycleInequality/OddRegularCycleBases.lean
BaseNineFirstTie/PeriodicCoreFrame.lean
BaseNineFirstTie/NineWidthCore.lean
BaseNineFirstTie/RankGapThreshold.lean
BaseNineFirstTie/RankGapProjection.lean
BaseNineFirstTie/NineArithmeticStep.lean
BaseNineFirstTie/NineCensusTable.lean
BaseNineFirstTie/NineCensusHeight.lean
BaseNineFirstTie/NineCensusCheck.lean
BaseNineFirstTie/NineCensusLower.lean
BaseNineFirstTie/NineCensusMiddle.lean
BaseNineFirstTie/NineCensusUpper.lean
BaseNineFirstTie/NinePeriodicCensus.lean
BaseNineFirstTie/NineCensusCuts.lean
BaseNineFirstTie/NineCensusVerified.lean
BaseNineFirstTie/NineFirstTie.lean
BaseNineFirstTie/FramedPeriodicNumber.lean
BaseNineFirstTie/NineCatalogueEdges.lean
BaseNineFirstTie/NineCensusRealization.lean
BaseNineFirstTie/NineOddWidths.lean'''.splitlines()
paths = {Path(name).stem: source.parent/name for name in files}
deps = {m: set(re.findall(r"^import (\w+)", p.read_text(), re.M)) & paths.keys()
        for m, p in paths.items()}
order = TopologicalSorter(deps)
order.prepare()


def compile_module(m):
    path = paths[m]
    subprocess.run(["lean", "-R", str(path.parent), "-o", str(build/(m+".olean")), str(path)], check=True)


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
import NineOddWidths
#print axioms PeriodicCoreFrame.core
#print axioms PeriodicCoreFrame.identifies
#print axioms PeriodicCoreFrame.at_iterate
#print axioms PeriodicCoreFrame.form
#print axioms PeriodicCoreFrame.orbit
#print axioms PeriodicCoreFrame.periodic
#print axioms PeriodicCoreFrame.previous
#print axioms PeriodicCoreFrame.symmetry
#print axioms PeriodicCoreFrame.width
#print axioms NineWidthCore.symmetric_profile
#print axioms NineWidthCore.Row
#print axioms NineWidthCore.decode
#print axioms NineWidthCore.read
#print axioms NineWidthCore.mass
#print axioms NineWidthCore.positive
#print axioms NineWidthCore.read_decode
#print axioms NineWidthCore.represents
#print axioms NineWidthCore.runs
#print axioms NineWidthCore.encoded
#print axioms NineWidthCore.sorted
#print axioms NineWidthCore.raw
#print axioms NineWidthCore.next
#print axioms NineWidthCore.count_next
#print axioms NineWidthCore.partialStep
#print axioms NineWidthCore.positive_at
#print axioms NineWidthCore.step_at
#print axioms RankGapThreshold.above
#print axioms RankGapThreshold.decreasing
#print axioms RankGapThreshold.above_rank
#print axioms RankGapThreshold.coverage
#print axioms RankGapThreshold.lt_coverage
#print axioms RankGapThreshold.count
#print axioms RankGapThreshold.exact_count
#print axioms RankGapProjection.interior
#print axioms RankGapProjection.top
#print axioms RankGapProjection.unit
#print axioms NineArithmeticStep.cumulative
#print axioms NineArithmeticStep.prefix_value
#print axioms NineArithmeticStep.above_eq
#print axioms NineArithmeticStep.Thresholds
#print axioms NineArithmeticStep.thresholds
#print axioms NineArithmeticStep.project
#print axioms NineArithmeticStep.edge
#print axioms NineArithmeticStep.edge_eq
#print axioms NineCensusTable.cycles
#print axioms NineCensusTable.listed
#print axioms NineCensusTable.rowsPart
#print axioms NineCensusTable.rowsAt
#print axioms NineCensusTable.enumerated
#print axioms NineCensusHeight.height
#print axioms NineCensusCheck.localCheck
#print axioms NineCensusCheck.descends
#print axioms NineCensusLower.bands
#print axioms NineCensusMiddle.bands
#print axioms NineCensusUpper.bands
#print axioms NinePeriodicCensus.row
#print axioms NinePeriodicCensus.row_card
#print axioms NinePeriodicCensus.mass_bound
#print axioms NinePeriodicCensus.orbit_mass
#print axioms NinePeriodicCensus.complete
#print axioms NineCensusCuts.tied
#print axioms NineCensusCuts.marked
#print axioms NineCensusCuts.decode_prefix
#print axioms NineCensusCuts.tie_iff
#print axioms NineCensusCuts.digit_tie
#print axioms NineCensusCuts.unique
#print axioms NineCensusVerified.verified
#print axioms NineCensusVerified.catalogue_at_mass
#print axioms NineCensusVerified.catalogue
#print axioms NineFirstTie.equal_step
#print axioms NineFirstTie.frame_of_tie
#print axioms NineFirstTie.literal_cycle
#print axioms NineFirstTie.unique_integer
#print axioms NineFirstTie.below_35
#print axioms NineFirstTie.least_width
#print axioms FramedPeriodicNumber.output
#print axioms FramedPeriodicNumber.step_from
#print axioms NineCatalogueEdges.succIndex
#print axioms NineCatalogueEdges.prevIndex
#print axioms NineCatalogueEdges.succ_prev
#print axioms NineCatalogueEdges.prev_succ
#print axioms NineCatalogueEdges.succ_residue
#print axioms NineCatalogueEdges.correct
#print axioms NineCatalogueEdges.valid
#print axioms NineCatalogueEdges.advances
#print axioms NineCatalogueEdges.regular_frame
#print axioms NineCensusRealization.realizes
#print axioms NineCensusRealization.well_indexed
#print axioms NineCensusRealization.coreCycles
#print axioms NineCensusRealization.corePhases
#print axioms NineCensusRealization.totals
#print axioms NineOddWidths.marked_iff
#print axioms NineOddWidths.cut_of_frame
#print axioms NineOddWidths.family
#print axioms NineOddWidths.odd_spectrum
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
