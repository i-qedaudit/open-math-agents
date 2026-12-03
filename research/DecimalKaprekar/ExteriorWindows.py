"""Verify the finite decimal Kaprekar windows by matching the outer digit runs.

Run with Python 3. The default uses the standard library throughout.
Use --backend ppl to repeat the same branch enumeration with the Parma Polyhedra Library.
"""

from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from Kaprekar_cycles import (
    Regions,
    PARAMETERS,
    plus,
    minus,
    shift,
    total,
    pair_digits,
    extrema,
    histogram,
)

PERIODS = (1, 2, 3, 4, 5, 7, 8, 14)
ENDPOINTS = [(b, a) for b in range(1, 10) for a in range(b, 10)]


def lattice_point(poly):
    """Decide integer feasibility in a pointed rational polyhedron.

    Divide each recession coefficient into its integer and fractional part
    to get a finite bounding box for a possible integer witness.
    """
    vertices = [r for r in poly.rays if r[0] > 0]
    directions = [r[1:] for r in poly.rays if r[0] == 0]
    dim = len(poly.rays[0]) - 1
    lower = [
        min(-(-v[i + 1] // v[0]) for v in vertices)
        + sum(min(r[i], 0) for r in directions)
        for i in range(dim)
    ]
    upper = [
        max(v[i + 1] // v[0] for v in vertices) + sum(max(r[i], 0) for r in directions)
        for i in range(dim)
    ]

    def search(cell, remaining):
        if cell.integer_witness() is not None:
            return True
        vertices = [r for r in cell.rays if r[0] > 0]
        directions = [r[1:] for r in cell.rays if r[0] == 0]
        ranges = []
        for i in remaining:
            lo = lower[i]
            hi = upper[i]
            if all(r[i] >= 0 for r in directions):
                lo = max(lo, min(-(-v[i + 1] // v[0]) for v in vertices))
            if all(r[i] <= 0 for r in directions):
                hi = min(hi, max(v[i + 1] // v[0] for v in vertices))
            if lo > hi:
                return False
            ranges.append((hi - lo, i, lo, hi))
        if not ranges:
            return True
        _, i, lo, hi = min(ranges)
        remaining = remaining - {i}
        if all(r[i] == 0 for r in directions) and all(
            v[i + 1] == lo * v[0] for v in vertices
        ):
            return search(cell, remaining)
        unit = tuple(int(j == i) for j in range(dim))
        for k in range(lo, hi + 1):
            section = cell.cut((-k, *unit))
            if section is not None:
                section = section.cut((k, *[-a for a in unit]))
            if section is not None and search(section, remaining):
                return True
        return False

    return search(poly, set(range(dim)))


def initial(regions, low, high):
    cell = regions.orthant()
    for j in range(5):
        possible = {d for d in range(low, high + 1) if min(d, 9 - d) == j}
        if possible:
            forced = len(possible & {low, high})
            cell = regions.impose(cell, shift(PARAMETERS[j], -forced))
        else:
            cell = regions.impose(cell, PARAMETERS[j], True)
    return regions.impose(cell, shift(PARAMETERS[0], -int(high == 9)), True)


def check(task):
    low, high, constant, backend = task
    regions = Regions(backend)
    first = initial(regions, low, high)
    if not constant and low == 5:
        first = regions.impose(first, PARAMETERS[5], True)
    limit = 25 if constant else 28
    nodes = [0] * (limit + 1)
    width = plus(total(PARAMETERS[:5]), total(PARAMETERS))

    def visit(cell, state, history, depth):
        nodes[depth] += 1
        current = history[-1]
        cells = [cell]
        for distance in PERIODS:
            if distance > depth:
                break
            earlier = history[-1 - distance]
            refined = []
            for piece in cells:
                equal = regions.equal(piece, current, earlier)
                if equal is None:
                    refined.append(piece)
                elif not equal.contains(piece):
                    refined.extend(regions.unequal(piece, current, earlier))
            cells = refined
            if not cells:
                return
        if depth == limit:
            for piece in cells:
                feasible = (
                    lattice_point(piece)
                    if backend == "cone"
                    else piece.contains_integer_point()
                )
                if feasible:
                    raise ArithmeticError(("uncovered integer path", task))
            return
        for cell in cells:
            for next_cell, m in pair_digits(regions, cell, current):
                count = total(m)
                center = minus(width, plus(count, count))
                displacement = minus(center, PARAMETERS[5])
                if constant:
                    next_cell = regions.impose(next_cell, displacement, True)
                elif depth == 0:
                    next_cell = regions.impose(next_cell, shift(displacement, -2), True)
                else:
                    next_cell = regions.impose(next_cell, displacement)
                if next_cell is None:
                    continue
                next_state = (
                    m[8],
                    plus(m[0], m[7]),
                    plus(m[1], m[6]),
                    plus(m[2], m[5]),
                    plus(m[3], m[4]),
                    center,
                )
                if constant and depth == 10:
                    next_cell = regions.impose(
                        next_cell, minus(state[3], next_state[3])
                    )
                    if next_cell is None:
                        continue
                for cell2, new_low, new_high in extrema(regions, next_cell, m):
                    normalized = regions.impose(
                        cell2, shift(next_state[0], -int(new_high == 9)), True
                    )
                    if normalized is not None:
                        next_h = histogram(next_state, new_low, new_high)
                        visit(normalized, next_state, history + [next_h], depth + 1)

    if first is not None:
        visit(first, PARAMETERS, [histogram(PARAMETERS, low, high)], 0)
    return constant, sum(nodes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--backend", choices=("cone", "ppl"), default="cone")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    tasks = [(b, a, True, args.backend) for b, a in ENDPOINTS]
    tasks += [
        (b, a, False, args.backend) for b, a in ENDPOINTS if b < 5 == a or b == 5 < a
    ]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(check, tasks))
    for constant in (True, False):
        results = [n for mode, n in rows if mode == constant]
        print(
            "constant" if constant else "varying",
            len(results),
            "starting types,",
            sum(results),
            "states checked",
        )


if __name__ == "__main__":
    main()
