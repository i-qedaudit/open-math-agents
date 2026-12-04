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
compile() {
    lean -R "$1" -o "$build_dir/$2.olean" "$1/$2.lean"
}
modules=(KaprekarCutPairs RepeatedCutPairs RepeatedCutCard)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
compile "$source_dir/.." KaprekarDigits
modules=(KaprekarWidth KaprekarTwo KaprekarNatural)
for m in "${modules[@]}"; do
    compile "$source_dir/../KaprekarZero" "$m"
done
modules=(LiftCore LiftBags LiftRuns LiftFamily LiftTail LiftEntry LiftDyadic LiftCycle LiftLayers LiftOrbit LiftRegular)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBasePeriods" "$m"
done
compile "$source_dir/../BaseNineFixedPoints" NineFixedCore
compile "$source_dir/../PrimitiveFixedPoints" FixedTransport
compile "$source_dir/../OddBaseFixedOrbits" OddFixedFrame
compile "$source_dir/../PrimitiveFixedPoints" FixedCounter
compile "$source_dir" LiftedRangeCounts
modules=(DyadicFixedTree DyadicFixedRank)
for m in "${modules[@]}"; do
    compile "$source_dir/../DyadicFixedPoints" "$m"
done
modules=(OddFixedPairs OddFixedCenter OddFixedStructure)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBaseFixedOrbits" "$m"
done
modules=(OddCutRows DyadicFixedBands DyadicFixedCounts)
for m in "${modules[@]}"; do
    compile "$source_dir/../DyadicFixedPoints" "$m"
done
compile "$source_dir/../PrimitiveFixedPoints" FixedSubgroup
modules=(OddFixedMass OddFixedBands OddFixedDecompose OddFixedOrbits OddFixedNatural OddFixedClassification OddFixedConsequences)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddBaseFixedOrbits" "$m"
done
compile "$source_dir/../DyadicFixedPoints" DyadicFixedNatural
modules=(TripleFixedBand TripleFixedView TripleFixedChamber)
for m in "${modules[@]}"; do
    compile "$source_dir/../TripleDyadicFixedPoints" "$m"
done
compile "$source_dir/../BaseTwentyOneFixedPoints" OddAdjacentRows
compile "$source_dir/../BaseElevenFixedPoints" OddFixedEdges
modules=(OddAdjacentLevels OddAdjacentFixed)
for m in "${modules[@]}"; do
    compile "$source_dir/../BaseTwentyOneFixedPoints" "$m"
done
compile "$source_dir/../BaseElevenFixedPoints" OddFixedUnitGap
compile "$source_dir/../BaseTwentyOneFixedPoints" TwentyOneFixedCore
compile "$source_dir/../DyadicFixedPoints" DyadicFixedClassification
compile "$source_dir/../TripleDyadicFixedPoints" TripleFixedCoverage
modules=(TwentyOneFixedShape TwentyOneFixedInteger TwentyOneFixedInequality)
for m in "${modules[@]}"; do
    compile "$source_dir/../BaseTwentyOneFixedPoints" "$m"
done
compile "$source_dir/../OddFixedPointInequality" OddFixedPrefix
modules=(CumulativeDigitView KaprekarCoreCuts PositiveCoreCuts KaprekarLiftLaw)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
compile "$source_dir/../OddBasePeriods" LiftResults
modules=(LiftedPeriodicInequality DyadicCycleCuts PeriodicCumulativeCuts)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
modules=(NinePairs NineTable NineOrbit NineLift NineLiteral NineResults)
for m in "${modules[@]}"; do
    compile "$source_dir/../BaseNineCycles" "$m"
done
modules=(NineCumulativeCuts NineCumulativeOrbit TwoPeriodicCycles LiteralOrbitCertificate SeventeenCycleWitness ThirtyThreeCycleWitness)
for m in "${modules[@]}"; do
    compile "$source_dir" "$m"
done
compile "$source_dir/../BaseTwentyOneFixedPoints" FiveAdjacent
modules=(OddPartInequality OddOrbitInequality OddFixedInequalityBases)
for m in "${modules[@]}"; do
    compile "$source_dir/../OddFixedPointInequality" "$m"
done
compile "$source_dir" DyadicInequalityExamples
cat > "$build_dir/Audit.lean" <<'AUDIT'
import DyadicInequalityExamples
#print axioms KaprekarCutPairs.PrefixBounds
#print axioms KaprekarCutPairs.orderedPairs
#print axioms KaprekarCutPairs.pairs
#print axioms KaprekarCutPairs.diagonals
#print axioms KaprekarCutPairs.mem_ordered
#print axioms KaprekarCutPairs.mem_pairs
#print axioms KaprekarCutPairs.both_pos
#print axioms KaprekarCutPairs.ordered_card
#print axioms KaprekarCutPairs.repeated
#print axioms KaprekarCutPairs.coordinates
#print axioms KaprekarCutPairs.expand
#print axioms KaprekarCutPairs.fit
#print axioms KaprekarCutPairs.packed_le
#print axioms KaprekarCutPairs.equality_iff
#print axioms RepeatedCutPairs.boundaries
#print axioms RepeatedCutPairs.opposite
#print axioms RepeatedCutPairs.middle
#print axioms RepeatedCutPairs.across
#print axioms RepeatedCutPairs.central
#print axioms RepeatedCutPairs.packed_mem
#print axioms RepeatedCutPairs.all_pairs
#print axioms RepeatedCutCard.boundaries_card
#print axioms RepeatedCutCard.across_card
#print axioms RepeatedCutCard.central_card
#print axioms RepeatedCutCard.count
#print axioms RepeatedCutCard.count_formula
#print axioms RepeatedCutCard.clean_blocks
#print axioms LiftedRangeCounts.prefix_blocks
#print axioms LiftedRangeCounts.suffix_blocks
#print axioms LiftedRangeCounts.partial_blocks
#print axioms LiftedRangeCounts.block_masses
#print axioms LiftedRangeCounts.integer_cut
#print axioms LiftedRangeCounts.violates
#print axioms CumulativeDigitView.copies
#print axioms CumulativeDigitView.low_mass
#print axioms CumulativeDigitView.suffix
#print axioms CumulativeDigitView.inequality_iff
#print axioms KaprekarCoreCuts.corePrefix
#print axioms KaprekarCoreCuts.digitPairs
#print axioms KaprekarCoreCuts.mem_digitPairs
#print axioms KaprekarCoreCuts.empty_iff
#print axioms KaprekarCoreCuts.complement
#print axioms KaprekarCoreCuts.bounds
#print axioms KaprekarCoreCuts.lifted_prefix
#print axioms KaprekarCoreCuts.frame_ranges
#print axioms KaprekarCoreCuts.frame_pairs
#print axioms KaprekarCoreCuts.lifted_pairs
#print axioms PositiveCoreCuts.next
#print axioms PositiveCoreCuts.monotone
#print axioms PositiveCoreCuts.strict
#print axioms PositiveCoreCuts.diagonal_le_one
#print axioms PositiveCoreCuts.even_clean
#print axioms PositiveCoreCuts.symmetric_clean
#print axioms KaprekarLiftLaw.midpoint_iff
#print axioms KaprekarLiftLaw.classification
#print axioms KaprekarLiftLaw.counts
#print axioms KaprekarLiftLaw.quotient_remainder
#print axioms LiftedPeriodicInequality.orbit_frame
#print axioms LiftedPeriodicInequality.cut_orbit
#print axioms LiftedPeriodicInequality.witness
#print axioms LiftedPeriodicInequality.witness_properties
#print axioms DyadicCycleCuts.initial
#print axioms DyadicCycleCuts.tail
#print axioms DyadicCycleCuts.orbit
#print axioms DyadicCycleCuts.advance_card
#print axioms DyadicCycleCuts.iterate_card
#print axioms DyadicCycleCuts.orbit_card
#print axioms PeriodicCumulativeCuts.exact_pairs
#print axioms PeriodicCumulativeCuts.positions
#print axioms PeriodicCumulativeCuts.masses
#print axioms PeriodicCumulativeCuts.count_pass
#print axioms PeriodicCumulativeCuts.every_period
#print axioms NineCumulativeCuts.first_pairs
#print axioms NineCumulativeCuts.second_pairs
#print axioms NineCumulativeCuts.scale_pairs
#print axioms NineCumulativeCuts.fourth_pairs
#print axioms NineCumulativeCuts.fifth_pairs
#print axioms NineCumulativeOrbit.coreAt
#print axioms NineCumulativeOrbit.phase
#print axioms NineCumulativeOrbit.mass
#print axioms NineCumulativeOrbit.frame
#print axioms TwoPeriodicCycles.second_counts
#print axioms TwoPeriodicCycles.disjoint_orbits
#print axioms TwoPeriodicCycles.primitiveCycle
#print axioms TwoPeriodicCycles.two_cycles
#print axioms LiteralOrbitCertificate.checkedStep
#print axioms LiteralOrbitCertificate.step_eq_checked
#print axioms LiteralOrbitCertificate.coreWord
#print axioms LiteralOrbitCertificate.coreCounts
#print axioms LiteralOrbitCertificate.checks
#print axioms LiteralOrbitCertificate.proper_of_checks
#print axioms LiteralOrbitCertificate.residue
#print axioms LiteralOrbitCertificate.iter_table
#print axioms LiteralOrbitCertificate.least_table
#print axioms LiteralOrbitCertificate.cycle_of_table
#print axioms LiteralOrbitCertificate.passes
#print axioms LiteralOrbitCertificate.passes_iff
#print axioms SeventeenCycleWitness.witness
#print axioms SeventeenCycleWitness.cycle
#print axioms SeventeenCycleWitness.phase
#print axioms SeventeenCycleWitness.equal_ranges
#print axioms SeventeenCycleWitness.violates
#print axioms ThirtyThreeCycleWitness.witness
#print axioms ThirtyThreeCycleWitness.cycle
#print axioms ThirtyThreeCycleWitness.phase
#print axioms ThirtyThreeCycleWitness.equal_ranges
#print axioms ThirtyThreeCycleWitness.violates
#print axioms DyadicInequalityExamples.fixed_dyadic
#print axioms DyadicInequalityExamples.base17
#print axioms DyadicInequalityExamples.base33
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
