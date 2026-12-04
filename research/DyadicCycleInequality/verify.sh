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
PrimitiveFixedPoints/FixedTransport.lean
BaseNineFixedPoints/NineFixedCore.lean
OddBaseFixedOrbits/OddFixedFrame.lean
PrimitiveFixedPoints/FixedCounter.lean
LiftedCycleInequality/LiftedRangeCounts.lean
LiftedCycleInequality/KaprekarCutPairs.lean
DyadicFixedPoints/DyadicFixedTree.lean
DyadicFixedPoints/DyadicFixedRank.lean
OddBaseFixedOrbits/OddFixedPairs.lean
OddBaseFixedOrbits/OddFixedCenter.lean
OddBaseFixedOrbits/OddFixedStructure.lean
DyadicFixedPoints/OddCutRows.lean
DyadicFixedPoints/DyadicFixedBands.lean
DyadicFixedPoints/DyadicFixedCounts.lean
PrimitiveFixedPoints/FixedSubgroup.lean
OddBaseFixedOrbits/OddFixedMass.lean
OddBaseFixedOrbits/OddFixedBands.lean
OddBaseFixedOrbits/OddFixedDecompose.lean
OddBaseFixedOrbits/OddFixedOrbits.lean
OddBaseFixedOrbits/OddFixedNatural.lean
OddBaseFixedOrbits/OddFixedClassification.lean
OddBaseFixedOrbits/OddFixedConsequences.lean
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
OddBasePeriods/LiftResults.lean
LiftedCycleInequality/DyadicCycleCuts.lean
LiftedCycleInequality/RepeatedCutPairs.lean
LiftedCycleInequality/RepeatedCutCard.lean
LiftedCycleInequality/KaprekarLiftLaw.lean
LiftedCycleInequality/LiftedPeriodicInequality.lean
LiftedCycleInequality/PeriodicCumulativeCuts.lean
BaseNineCycles/NinePairs.lean
BaseNineCycles/NineTable.lean
BaseNineCycles/NineOrbit.lean
BaseNineCycles/NineLift.lean
BaseNineCycles/NineLiteral.lean
BaseNineCycles/NineResults.lean
LiftedCycleInequality/NineCumulativeCuts.lean
LiftedCycleInequality/NineCumulativeOrbit.lean
LiftedCycleInequality/TwoPeriodicCycles.lean
LiftedCycleInequality/LiteralOrbitCertificate.lean
LiftedCycleInequality/SeventeenCycleWitness.lean
DyadicCycleInequality/RankRuns.lean
DyadicCycleInequality/RankRunStep.lean
DyadicCycleInequality/DyadicGapCase0.lean
DyadicCycleInequality/DyadicGapCase1.lean
DyadicCycleInequality/DyadicGapCase2.lean
DyadicCycleInequality/DyadicGapCase3.lean
DyadicCycleInequality/DyadicGapCase4.lean
DyadicCycleInequality/DyadicGapCase5.lean
DyadicCycleInequality/DyadicGapCase6.lean
DyadicCycleInequality/DyadicSparseCore.lean
DyadicCycleInequality/DyadicTailArithmetic.lean
DyadicCycleInequality/DyadicCyclePatterns.lean
DyadicCycleInequality/DyadicCycleTails.lean
DyadicCycleInequality/DyadicStateCuts.lean
DyadicCycleInequality/DyadicCaseTransitions.lean
DyadicCycleInequality/DyadicPatternFacts.lean
DyadicCycleInequality/MarkedPeriodicWalk.lean
DyadicCycleInequality/DyadicMarkedCycle.lean
DyadicCycleInequality/DyadicExcessCycle.lean
DyadicCycleInequality/RegularCycleCore.lean
DyadicCycleInequality/SmallBaseCycleInequality.lean
DyadicCycleInequality/OddRegularCycleBases.lean'''.splitlines()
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
import OddRegularCycleBases
#print axioms RankRuns.Run
#print axioms RankRuns.ramp
#print axioms RankRuns.span
#print axioms RankRuns.mass
#print axioms RankRuns.length_ramp
#print axioms RankRuns.rank_ramp
#print axioms RankRuns.word
#print axioms RankRuns.total
#print axioms RankRuns.length_word
#print axioms RankRuns.value
#print axioms RankRuns.rank_word
#print axioms RankRuns.fit
#print axioms RankRuns.ordered
#print axioms RankRuns.multiplicity
#print axioms RankRuns.count_word
#print axioms RankRuns.signed_word
#print axioms RankRuns.value_at
#print axioms RankRuns.multiplicity_at
#print axioms RankRunStep.projected
#print axioms RankRunStep.transition
#print axioms DyadicGapCase0.source
#print axioms DyadicGapCase0.gaps
#print axioms DyadicGapCase0.target
#print axioms DyadicGapCase0.rank_identity
#print axioms DyadicGapCase0.step
#print axioms DyadicGapCase1.source
#print axioms DyadicGapCase1.gaps
#print axioms DyadicGapCase1.target
#print axioms DyadicGapCase1.rank_identity
#print axioms DyadicGapCase1.step
#print axioms DyadicGapCase2.source
#print axioms DyadicGapCase2.gaps
#print axioms DyadicGapCase2.target
#print axioms DyadicGapCase2.rank_identity
#print axioms DyadicGapCase2.step
#print axioms DyadicGapCase3.source
#print axioms DyadicGapCase3.gaps
#print axioms DyadicGapCase3.target
#print axioms DyadicGapCase3.rank_identity
#print axioms DyadicGapCase3.step
#print axioms DyadicGapCase4.source
#print axioms DyadicGapCase4.gaps
#print axioms DyadicGapCase4.target
#print axioms DyadicGapCase4.rank_identity
#print axioms DyadicGapCase4.step
#print axioms DyadicGapCase5.source
#print axioms DyadicGapCase5.gaps
#print axioms DyadicGapCase5.target
#print axioms DyadicGapCase5.rank_identity
#print axioms DyadicGapCase5.step
#print axioms DyadicGapCase6.source
#print axioms DyadicGapCase6.gaps
#print axioms DyadicGapCase6.target
#print axioms DyadicGapCase6.rank_identity
#print axioms DyadicGapCase6.step
#print axioms DyadicSparseCore.pair
#print axioms DyadicSparseCore.atoms
#print axioms DyadicSparseCore.state
#print axioms DyadicSparseCore.pair_neg
#print axioms DyadicSparseCore.pair_congr
#print axioms DyadicSparseCore.pair_inside
#print axioms DyadicSparseCore.pair_zero
#print axioms DyadicSparseCore.pair_sym
#print axioms DyadicSparseCore.pair_move
#print axioms DyadicSparseCore.atoms_sym
#print axioms DyadicSparseCore.atoms_move
#print axioms DyadicSparseCore.base_sym
#print axioms DyadicSparseCore.basal
#print axioms DyadicSparseCore.state_sym
#print axioms DyadicSparseCore.supported
#print axioms DyadicSparseCore.step
#print axioms DyadicSparseCore.proper_unit
#print axioms DyadicTailArithmetic.top_iff
#print axioms DyadicTailArithmetic.rep_scale
#print axioms DyadicTailArithmetic.atoms_scale
#print axioms DyadicTailArithmetic.scale
#print axioms DyadicTailArithmetic.atoms_one_scale
#print axioms DyadicTailArithmetic.transfer
#print axioms DyadicTailArithmetic.before
#print axioms DyadicTailArithmetic.track
#print axioms DyadicCyclePatterns.maximum
#print axioms DyadicCyclePatterns.eighth
#print axioms DyadicCyclePatterns.start
#print axioms DyadicCyclePatterns.spread
#print axioms DyadicCyclePatterns.quarter
#print axioms DyadicCyclePatterns.middle
#print axioms DyadicCyclePatterns.outerSpikes
#print axioms DyadicCyclePatterns.eighthSpikes
#print axioms DyadicCyclePatterns.neighbours
#print axioms DyadicCyclePatterns.firstTail
#print axioms DyadicCyclePatterns.secondTail
#print axioms DyadicCyclePatterns.thirdTail
#print axioms DyadicCyclePatterns.parameter
#print axioms DyadicCyclePatterns.eighth_param
#print axioms DyadicCyclePatterns.base_param
#print axioms DyadicCyclePatterns.base_pos
#print axioms DyadicCyclePatterns.base_even
#print axioms DyadicCycleTails.factor4
#print axioms DyadicCycleTails.factor8
#print axioms DyadicCycleTails.factor2
#print axioms DyadicCycleTails.first_before
#print axioms DyadicCycleTails.second_before
#print axioms DyadicCycleTails.third_before
#print axioms DyadicCycleTails.first_end
#print axioms DyadicCycleTails.second_end
#print axioms DyadicCycleTails.third_end
#print axioms DyadicStateCuts.ties
#print axioms DyadicStateCuts.bounded_state
#print axioms DyadicStateCuts.interior
#print axioms DyadicStateCuts.full
#print axioms DyadicStateCuts.proper_two
#print axioms DyadicStateCuts.tail_clean
#print axioms DyadicStateCuts.atoms_card
#print axioms DyadicStateCuts.mass
#print axioms DyadicStateCuts.copies_prefix
#print axioms DyadicStateCuts.low_base
#print axioms DyadicStateCuts.low_state
#print axioms DyadicStateCuts.singleton_prefix
#print axioms DyadicCaseTransitions.source0
#print axioms DyadicCaseTransitions.source1
#print axioms DyadicCaseTransitions.source2
#print axioms DyadicCaseTransitions.source3
#print axioms DyadicCaseTransitions.source4
#print axioms DyadicCaseTransitions.source5
#print axioms DyadicCaseTransitions.source6
#print axioms DyadicCaseTransitions.target1
#print axioms DyadicCaseTransitions.target4
#print axioms DyadicCaseTransitions.target6
#print axioms DyadicCaseTransitions.step0
#print axioms DyadicCaseTransitions.step1
#print axioms DyadicCaseTransitions.step2
#print axioms DyadicCaseTransitions.step3
#print axioms DyadicCaseTransitions.step4
#print axioms DyadicCaseTransitions.step5
#print axioms DyadicCaseTransitions.step6
#print axioms DyadicPatternFacts.proper0
#print axioms DyadicPatternFacts.clean0
#print axioms DyadicPatternFacts.proper1
#print axioms DyadicPatternFacts.clean1
#print axioms DyadicPatternFacts.proper2
#print axioms DyadicPatternFacts.clean2
#print axioms DyadicPatternFacts.proper3
#print axioms DyadicPatternFacts.clean3
#print axioms DyadicPatternFacts.proper4
#print axioms DyadicPatternFacts.clean4
#print axioms DyadicPatternFacts.proper5
#print axioms DyadicPatternFacts.exceptional
#print axioms DyadicPatternFacts.exceptional_mass
#print axioms DyadicPatternFacts.proper6
#print axioms DyadicPatternFacts.clean6
#print axioms MarkedPeriodicWalk.Walk
#print axioms MarkedPeriodicWalk.one
#print axioms MarkedPeriodicWalk.join
#print axioms MarkedPeriodicWalk.marked_period
#print axioms DyadicMarkedCycle.length
#print axioms DyadicMarkedCycle.mark
#print axioms DyadicMarkedCycle.cut
#print axioms DyadicMarkedCycle.seed
#print axioms DyadicMarkedCycle.Phase
#print axioms DyadicMarkedCycle.tour
#print axioms DyadicMarkedCycle.periodic
#print axioms DyadicMarkedCycle.orbit
#print axioms DyadicMarkedCycle.least_period
#print axioms DyadicExcessCycle.witness
#print axioms DyadicExcessCycle.cycle
#print axioms DyadicExcessCycle.frame_at
#print axioms DyadicExcessCycle.phases
#print axioms DyadicExcessCycle.mass_at
#print axioms DyadicExcessCycle.family
#print axioms RegularCycleCore.RegularCycle
#print axioms RegularCycleCore.forward
#print axioms RegularCycleCore.extract_core
#print axioms RegularCycleCore.step_zeros
#print axioms RegularCycleCore.zero_constant
#print axioms RegularCycleCore.successor_core
#print axioms SmallBaseCycleInequality.skipped
#print axioms SmallBaseCycleInequality.gap_bounds
#print axioms SmallBaseCycleInequality.small
#print axioms OddRegularCycleBases.primitive_regular
#print axioms OddRegularCycleBases.rotate
#print axioms OddRegularCycleBases.dyadic_counter
#print axioms OddRegularCycleBases.nontrivial_counter
#print axioms OddRegularCycleBases.odd_bases
#print axioms OddRegularCycleBases.one_mod_four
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
