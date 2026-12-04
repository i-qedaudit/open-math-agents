#!/usr/bin/env python3
"""Census regular base-nine cycles through 35 digits by ordinary integer subtraction."""
from collections import Counter
from pathlib import Path
import re
import runpy

DIRECTORY = Path(__file__).resolve().parent
HELPER = DIRECTORY.parent / 'OddFixedPointInequality' / 'OddInequalityChecks.py'
if not HELPER.is_file():
    HELPER = DIRECTORY / 'OddInequalityChecks.py'
integer = runpy.run_path(str(HELPER))
subtraction = integer['subtraction']
histogram = integer['histogram']
tied_pairs = integer['tied_pairs']
WITNESS = 2464472918782857477562011802418320


def rows(m):
    for a in range(1, m // 2):
        for b in range(1, (m - 2*a) // 2):
            for c in range(1, (m - 2*a - 2*b) // 2):
                remainder = m - 2*(a + b + c)
                for middle in range(1, remainder):
                    yield a, b, c, middle, remainder-middle


def expand(row, zeros):
    a, b, c, middle, top = row
    return zeros, a, b, c, middle, c, b, a, zeros + top


def transition(row, zeros):
    h = expand(row, zeros)
    n = subtraction(h)
    out = histogram(n, 9)
    if out[0] != zeros or out[-1] <= zeros or min(out) == 0:
        return None
    a, b, c, middle = out[1:5]
    result = a, b, c, middle, out[-1]-zeros
    assert expand(result, zeros) == out and sum(out) == sum(h)
    return result


def cycles_of(edges):
    seen = set()
    cycles = set()
    for r in edges:
        trail = {}
        while r is not None and r not in seen and r not in trail:
            trail[r] = len(trail)
            r = edges[r]
        if r in trail:
            cycle = list(trail)[trail[r]:]
            start = cycle.index(min(cycle))
            cycles.add(tuple(cycle[start:] + cycle[:start]))
        seen.update(trail)
    return cycles


def read_catalogue():
    groups = {}
    in_table = False
    for raw in (DIRECTORY / 'NineCensusTable.lean').read_text().splitlines():
        if raw.startswith('def cycles '):
            in_table = True
        if not in_table:
            continue
        if raw.startswith('  | _ =>'):
            break
        line = re.fullmatch(r'  \| (\d+) =>', raw)
        if line:
            group = groups.setdefault(int(line[1]), set())
        elif '⟨' in raw:
            row = tuple(tuple(map(int, r.split(','))) for r in re.findall('⟨([0-9,]+)⟩', raw))
            assert row and row not in group
            group.add(row)
    return groups


def main():
    catalogue = read_catalogue()
    count_rows = count_frames = ordinary_cycles = phases = 0
    violating = []
    by_width = Counter()
    for m in range(8, 34):
        candidates = tuple(rows(m))
        count_rows += len(candidates)
        for zeros in range(1, (35-m)//2+1):
            count_frames += len(candidates)
            edges = {r: transition(r, zeros) for r in candidates}
            cycles = cycles_of(edges)
            assert cycles == catalogue.get(m, set()), (m, zeros)
            ordinary_cycles += len(cycles)
            by_width[m+2*zeros] += len(cycles)
            for cycle in cycles:
                # A periodic integer is the subtraction at its predecessor histogram.
                values = tuple(subtraction(expand(cycle[i-1], zeros)) for i in range(len(cycle)))
                assert len(set(values)) == len(cycle)
                for i, n in enumerate(values):
                    h = histogram(n, 9)
                    assert h == expand(cycle[i], zeros)
                    assert subtraction(h) == values[(i+1) % len(values)]
                    assert sum(h) == m+2*zeros
                    phases += 1
                    for lo, hi in tied_pairs(h):
                        violating.append((n, sum(h), len(cycle), lo, hi, sum(h[:lo+1])))
    expected = {17: 1, 19: 2, 21: 3, 23: 5, 25: 8, 27: 10,
                29: 13, 31: 15, 32: 1, 33: 18, 34: 1, 35: 24}
    assert +by_width == Counter(expected)
    assert (ordinary_cycles, phases) == (101, 471)
    assert violating == [(WITNESS, 35, 5, 5, 8, 14)]
    ncycles = sum(map(len, catalogue.values()))
    nrows = sum(len(c) for group in catalogue.values() for c in group)
    assert (count_rows, ncycles, nrows) == (22932, 25, 122)
    print(f'Checked {count_rows} cores in {count_frames} framed histograms by ordinary base-nine subtraction.')
    print(f'Verified {ncycles} core cycles and {nrows} core phases against the complete Lean catalogue.')
    print(f'Verified {ordinary_cycles} ordinary cycles and {phases} distinct phase occurrences through width 35.')
    print(f'The unique tie is at {WITNESS}, width 35, period 5, cut (5, 8), common count 14.')


if __name__ == '__main__':
    main()
