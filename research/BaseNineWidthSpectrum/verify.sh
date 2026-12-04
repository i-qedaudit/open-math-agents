#!/usr/bin/env bash
# Run from the pinned formal-conjectures checkout (9097e2f90e66, Lean 4.33.1) with its Mathlib cache.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
python3 "$source_dir/GenerateEvenCertificate.py" --check "$source_dir"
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
BaseNineFirstTie/PeriodicCoreFrame.lean
BaseNineFirstTie/FramedPeriodicNumber.lean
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
BaseNineFirstTie/NineWidthCore.lean
BaseNineFirstTie/RankGapThreshold.lean
BaseNineFirstTie/RankGapProjection.lean
OddBasePeriods/LiftResults.lean
LiftedCycleInequality/DyadicCycleCuts.lean
DyadicCycleInequality/DyadicSparseCore.lean
DyadicCycleInequality/DyadicCyclePatterns.lean
DyadicCycleInequality/DyadicStateCuts.lean
BaseNineFirstTie/NineArithmeticStep.lean
BaseNineFirstTie/NineCensusTable.lean
BaseNineFirstTie/NineCensusCuts.lean
LiftedCycleInequality/RepeatedCutPairs.lean
LiftedCycleInequality/RepeatedCutCard.lean
LiftedCycleInequality/KaprekarLiftLaw.lean
LiftedCycleInequality/LiftedPeriodicInequality.lean
LiftedCycleInequality/PeriodicCumulativeCuts.lean
LiftedCycleInequality/NineCumulativeOrbit.lean
LiftedCycleInequality/TwoPeriodicCycles.lean
LiftedCycleInequality/LiteralOrbitCertificate.lean
BaseNineFirstTie/NineCatalogueEdges.lean
BaseNineFirstTie/NineCensusHeight.lean
BaseNineFirstTie/NineCensusCheck.lean
BaseNineFirstTie/NineCensusLower.lean
BaseNineFirstTie/NineCensusMiddle.lean
BaseNineFirstTie/NineCensusUpper.lean
BaseNineFirstTie/NinePeriodicCensus.lean
BaseNineFirstTie/NineCensusVerified.lean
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
DyadicCycleInequality/DyadicExcessCycle.lean
DyadicCycleInequality/SmallBaseCycleInequality.lean
LiftedCycleInequality/SeventeenCycleWitness.lean
DyadicCycleInequality/OddRegularCycleBases.lean
BaseNineFirstTie/NineFirstTie.lean
BaseNineFirstTie/NineCensusRealization.lean
BaseNineFirstTie/NineOddWidths.lean
BaseNineWidthSpectrum/NineHomogeneousCore.lean
BaseNineWidthSpectrum/NineEvenCandidates.lean
BaseNineWidthSpectrum/NineEvenDescent.lean
BaseNineWidthSpectrum/NineHalfCatalog.lean
BaseNineWidthSpectrum/NineScaledRegular.lean
BaseNineWidthSpectrum/NineEvenFamily.lean
BaseNineWidthSpectrum/NineEvenBounds.lean
BaseNineWidthSpectrum/NineEvenFrameKeys.lean
BaseNineWidthSpectrum/NineEvenLow.lean
BaseNineWidthSpectrum/NineEvenRangeA.lean
BaseNineWidthSpectrum/NineEvenRangeB.lean
BaseNineWidthSpectrum/NineEvenRangeC.lean
BaseNineWidthSpectrum/NineEvenRangeD.lean
BaseNineWidthSpectrum/NineEvenRangeE.lean
BaseNineWidthSpectrum/NineEvenRangeF.lean
BaseNineWidthSpectrum/NineEvenCertificate.lean
BaseNineWidthSpectrum/NineEvenCensus.lean
BaseNineWidthSpectrum/NineWidthSpectrum.lean'''.splitlines()
paths = {Path(name).stem: source.parent/name for name in files}
deps = {m: set(re.findall(r"^import (\w+)", p.read_text(), re.M)) & paths.keys()
        for m, p in paths.items()}
order = TopologicalSorter(deps)
order.prepare()
heavy = {"NineEvenLow", *("NineEvenRange"+c for c in "ABCDEF")}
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
import NineWidthSpectrum
#print axioms NineHomogeneousCore.dilate
#print axioms NineHomogeneousCore.divide
#print axioms NineHomogeneousCore.total
#print axioms NineHomogeneousCore.project_dilate
#print axioms NineHomogeneousCore.pos_dilate
#print axioms NineHomogeneousCore.edge_dilate
#print axioms NineHomogeneousCore.prefix_dilate
#print axioms NineHomogeneousCore.tied_dilate
#print axioms NineEvenCandidates.evenRow
#print axioms NineEvenCandidates.clears
#print axioms NineEvenCandidates.rows
#print axioms NineEvenCandidates.member
#print axioms NineEvenCandidates.band
#print axioms NineEvenCandidates.from_band
#print axioms NineEvenDescent.recover
#print axioms NineEvenDescent.half_injective
#print axioms NineEvenDescent.stays_even
#print axioms NineEvenDescent.middle
#print axioms NineEvenDescent.regular_edge
#print axioms NineEvenDescent.mid_at
#print axioms NineEvenDescent.periodic_even
#print axioms NineHalfCatalog.half_mass
#print axioms NineHalfCatalog.half_pos
#print axioms NineHalfCatalog.half_edge
#print axioms NineHalfCatalog.catalogue
#print axioms NineHalfCatalog.marked_double
#print axioms NineScaledRegular.value
#print axioms NineScaledRegular.frame
#print axioms NineScaledRegular.step_value
#print axioms NineScaledRegular.realizes
#print axioms NineScaledRegular.periodic_unique
#print axioms NineScaledRegular.listed_realization
#print axioms NineEvenFamily.witness
#print axioms NineEvenFamily.cuts
#print axioms NineEvenFamily.family
#print axioms NineEvenFamily.phase_cuts
#print axioms NineEvenFamily.n68
#print axioms NineEvenFamily.identifies
#print axioms NineEvenFamily.digits68
#print axioms NineEvenFamily.expansion
#print axioms NineEvenFamily.literal
#print axioms NineEvenBounds.weight
#print axioms NineEvenBounds.zero_pos
#print axioms NineEvenBounds.even_mass
#print axioms NineEvenBounds.max_mass
#print axioms NineEvenBounds.frame_zeros
#print axioms NineEvenBounds.read_frame
#print axioms NineEvenBounds.frame_of_double
#print axioms NineEvenBounds.unique_double
#print axioms NineEvenFrameKeys.orbits
#print axioms NineEvenFrameKeys.allRows
#print axioms NineEvenFrameKeys.heads
#print axioms NineEvenFrameKeys.in_catalogue
#print axioms NineEvenFrameKeys.heads_subset
#print axioms NineEvenFrameKeys.keys
#print axioms NineEvenFrameKeys.member
#print axioms NineEvenFrameKeys.unique_keys
#print axioms NineEvenFrameKeys.totals
#print axioms NineEvenLow.valid
#print axioms NineEvenRangeA.valid
#print axioms NineEvenRangeB.valid
#print axioms NineEvenRangeC.valid
#print axioms NineEvenRangeD.valid
#print axioms NineEvenRangeE.valid
#print axioms NineEvenRangeF.valid
#print axioms NineEvenCertificate.verified
#print axioms NineEvenCertificate.even_coordinates
#print axioms NineEvenCertificate.six_needed
#print axioms NineEvenCensus.classified
#print axioms NineEvenCensus.frame_iff
#print axioms NineEvenCensus.small
#print axioms NineEvenCensus.key
#print axioms NineEvenCensus.selected
#print axioms NineEvenCensus.bijection
#print axioms NineEvenCensus.count
#print axioms NineEvenCensus.totals
#print axioms NineWidthSpectrum.occurs
#print axioms NineWidthSpectrum.unique_even
#print axioms NineWidthSpectrum.even_widths
#print axioms NineWidthSpectrum.first_even
#print axioms NineWidthSpectrum.spectrum
#print axioms NineWidthSpectrum.last_missing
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
