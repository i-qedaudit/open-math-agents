"""Independently verify the two decimal orbit windows using folded digit cuts and integer sets."""

from concurrent.futures import ProcessPoolExecutor
from itertools import accumulate
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import Kaprekar_folded as F

PERIODS = (1, 2, 3, 4, 5, 7, 8, 14)
ENDPOINTS = [(b, a) for b in range(1, 10) for a in range(b, 10)]


def initial(low, high):
    s = ((int(high == 9), 0, 0, 0, 0, 0), *F.basis)
    cell = F.univ
    for v in F.basis:
        cell = F.clip(cell, v)
    for j in range(5):
        matches = {k for k in range(low, high + 1) if F.group(k) == j}
        cell = F.clip(cell, F.addc(s[j], -len({high, low} & matches)), not matches)
        if cell is None:
            break
    return cell, (low, high, s)


def successors(cell, state, width, constant, depth, initial_center):
    digits = F.new_hist(state)
    cuts = tuple(accumulate(digits[:-1], F.plus))
    for section, ordered in F.sorted_cuts(cell, cuts, width):
        center = F.minus(width, F.plus(ordered[-1], ordered[-1]))
        delta = F.minus(center, initial_center)
        if constant:
            section = F.clip(section, delta, True)
        elif depth == 0:
            section = F.clip(section, F.addc(delta, -2), True)
        else:
            section = F.clip(section, delta)
        if section is None:
            continue
        m = tuple(
            reversed([F.minus(v, u) for v, u in zip(ordered, (F.zero,) + ordered)])
        )
        counts = (m[8], *(F.plus(m[i - 1], m[8 - i]) for i in range(1, 5)), center)
        if constant and depth == 10:
            section = F.clip(section, F.minus(state[2][3], counts[3]))
            if section is None:
                continue
        for domain, low, high in F.nonzero_extremes(section, m):
            domain = F.clip(domain, F.addc(counts[0], -int(high == 9)), True)
            if domain is not None:
                yield domain, (low, high, counts)


def check(task):
    low, high, constant = task
    cell, start = initial(low, high)
    center = start[2][-1]
    width = F.plus(F.summ(start[2]), F.summ(start[2][:5]))
    if not constant and low == 5:
        cell = F.clip(cell, center, True)
    limit = 25 if constant else 28
    nodes = [0] * (limit + 1)

    def visit(domain, state, history, depth):
        nodes[depth] += 1
        remaining = domain.to_set()
        for r in PERIODS:
            if r > depth:
                break
            earlier = history[-r]
            if earlier[:2] != state[:2]:
                continue
            same = domain
            for old, new in zip(earlier[2], state[2]):
                same = F.clip(same, F.minus(old, new), True)
                if same is None:
                    break
            if same is not None:
                remaining = remaining.subtract(same)
                if remaining.is_empty():
                    return
        if depth == limit:
            raise ArithmeticError(
                ("uncovered integer path", task, str(remaining.sample_point()))
            )
        for piece in remaining.get_basic_sets():
            for child, next_state in successors(
                piece, state, width, constant, depth, center
            ):
                visit(child, next_state, history + [state], depth + 1)

    if cell is not None:
        visit(cell, start, [], 0)
    return constant, sum(nodes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    tasks = [(b, a, True) for b, a in ENDPOINTS]
    tasks += [(b, a, False) for b, a in ENDPOINTS if b < 5 == a or b == 5 < a]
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
