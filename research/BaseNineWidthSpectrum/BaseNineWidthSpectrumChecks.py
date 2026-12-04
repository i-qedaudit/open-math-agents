#!/usr/bin/env python3
"""Check the even-width census using the base-nine map on ordinary integers."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import runpy

directory = Path(__file__).resolve().parent
helper = directory.parent / "BaseNineFirstTie" / "BaseNineFirstTieChecks.py"
if not helper.is_file():
    helper = directory / "BaseNineFirstTieChecks.py"
base = runpy.run_path(str(helper))
expand = base["expand"]
transition = base["transition"]
subtraction = base["subtraction"]
histogram = base["histogram"]
tied_pairs = base["tied_pairs"]
WITNESS = 76267754440339462688071237871933954782464563413110062797007263744
MARKED = (2, 5, 2, 2, 13)


def candidates(half_mass):
    for i, j, k, l in combinations(range(1, half_mass), 4):
        yield i, j-i, k-j, 2*(l-k), 2*(half_mass-l)


def dilate(cycle, factor):
    return tuple(tuple(factor*k for k in row) for row in cycle)


def phase_values(cycle, zeros):
    # The ordinary periodic member of a histogram is the output at its predecessor.
    values = tuple(subtraction(expand(cycle[i-1], zeros)) for i in range(len(cycle)))
    assert len(set(values)) == len(cycle)
    for i, value in enumerate(values):
        h = histogram(value, 9)
        assert h == expand(cycle[i], zeros)
        assert subtraction(h) == values[(i+1) % len(values)]
        assert min(h) > 0 and h[8] > h[0]
    return values


def check_descent(edges, distances):
    for row in edges:
        if all(k % 2 == 0 for k in row):
            continue
        distance = 0
        while row is not None and any(k % 2 for k in row):
            assert distance < 6
            row = edges[row]
            distance += 1
        distances[distance] += 1


def check_family(cycle):
    checked = 0
    for factor in (1, 2, 3, 4, 7, 16):
        for zeros in (1, 2, 7, 18):
            scaled = dilate(cycle, factor)
            values = phase_values(scaled, zeros)
            assert len(values) == 5
            for row, value in zip(scaled, values, strict=True):
                h = histogram(value, 9)
                assert sum(h) == 33*factor+2*zeros
                ties = tied_pairs(h)
                if row == tuple(factor*k for k in MARKED):
                    assert ties == [(5, 8)] and sum(h[:6]) == h[8] == zeros+13*factor
                else:
                    assert ties == []
                checked += 1
    return checked


def main():
    small = base["read_catalogue"]()
    by_width = Counter()
    distances = Counter()
    unique_ties = []
    core_cycles = core_phases = row_count = frames = integer_phases = 0
    for half in range(5, 34):
        states = tuple(candidates(half))
        expected = {dilate(c, 2) for c in small.get(half, ())}
        assert len(states) == comb(half-1, 4)
        row_count += len(states)
        for zeros in range(1, 35-half):
            edges = {row: transition(row, zeros) for row in states}
            frames += len(edges)
            actual = base["cycles_of"](edges)
            assert actual == expected, (half, zeros)
            if zeros == 1:
                check_descent(edges, distances)
                core_cycles += len(actual)
                core_phases += sum(map(len, actual))
            width = 2*half+2*zeros
            by_width[width] += len(actual)
            for cycle in actual:
                vals = phase_values(cycle, zeros)
                integer_phases += len(vals)
                for value in vals:
                    h = histogram(value, 9)
                    assert sum(h) == width
                    for lo, hi in tied_pairs(h):
                        unique_ties.append((value, width, len(vals), lo, hi, sum(h[:lo+1])))
    assert distances == {1: 105406, 2: 86565, 3: 20308, 4: 2038, 5: 86, 6: 1}
    assert row_count == comb(33, 5) == 237336 and frames == comb(34, 6)
    assert (core_cycles, core_phases) == (25, 122)
    assert +by_width == Counter(dict(zip(range(32, 69, 2),
        (1, 1, 2, 2, 3, 3, 5, 5, 8, 8, 10, 10, 13, 13, 15, 16, 19, 19, 25), strict=True)))
    assert (sum(by_width.values()), integer_phases) == (178, 821)
    assert unique_ties == [(WITNESS, 68, 5, 5, 8, 27)]
    orbit, = (c for c in small[33] if MARKED in c)
    extra = check_family(orbit)
    print(f"Checked {row_count} even-mass rows and {frames} framed histograms by ordinary subtraction.")
    print(f"All {sum(distances.values())} rows with an odd coordinate exit or become even within six steps.")
    print(f"Verified {core_cycles} doubled core cycles and {core_phases} doubled core phases.")
    print(f"Verified {sum(by_width.values())} regular cycles and {integer_phases} integer phases at even widths through 68.")
    print(f"The unique tied integer is {WITNESS}, with cut (5,8), common count 27 and period 5.")
    print(f"Checked {extra} additional phase occurrences in the two-parameter construction.")


if __name__ == "__main__":
    main()
