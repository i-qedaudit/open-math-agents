"""Classify fixed periods of decimal Kaprekar subtraction at every digit width.

Default arithmetic uses the accompanying kaprekar_cones.py and the Python
standard library. The optional ppl backend uses the Parma Polyhedra Library.
All parameter points considered are nonnegative integers with no upper bound.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import json
from operator import add, sub

from kaprekar_cones import Cone

# Affine forms have one constant and six digit-count parameters.
ZERO = (0,) * 7
PARAMETERS = tuple(tuple(int(i == j) for i in range(7)) for j in range(1, 7))


def plus(a, b):
    return tuple(map(add, a, b))


def minus(a, b):
    return tuple(map(sub, a, b))


def shift(a, c):
    return (a[0] + c, *a[1:])


def negative(a):
    return tuple(-v for v in a)


def total(items):
    result = ZERO
    for a in items:
        result = plus(result, a)
    return result


class Regions:
    def __init__(self, backend):
        self.backend = backend
        if backend == "ppl":
            import ppl

            self.ppl = ppl

    def orthant(self):
        if self.backend == "cone":
            return Cone.orthant(7)
        p = self.ppl.C_Polyhedron(6, "universe")
        for i in range(6):
            p.add_constraint(self.ppl.Variable(i) >= 0)
        return p

    @lru_cache(maxsize=16000)
    def ppl_constraint(self, form, equality):
        expr = self.ppl.Linear_Expression(list(form[1:]), form[0])
        return expr == 0 if equality else expr >= 0

    def impose(self, p, form, equality=False):
        if form[1:] == ZERO[1:]:
            valid = form[0] == 0 if equality else form[0] >= 0
            return p if valid else None
        if self.backend == "cone":
            q = p.cut(form)
            if equality and q is not None:
                q = q.cut(negative(form))
            return q
        q = self.ppl.C_Polyhedron(p)
        q.add_constraint(self.ppl_constraint(form, equality))
        return None if q.is_empty() else q

    def split(self, p, form):
        yes = self.impose(p, form)
        if yes is None:
            return None, p
        no = self.impose(p, shift(negative(form), -1))
        # The split concerns integer points, so one infeasible branch can
        # be dropped even when the open real interval (-1,0) meets p.
        if no is None:
            return p, None
        return yes, no

    def equal(self, p, x, y):
        for a, b in zip(x, y):
            p = self.impose(p, minus(a, b), True)
            if p is None:
                break
        return p

    def unequal(self, p, x, y):
        for a, b in zip(x, y):
            f = minus(a, b)
            for signed in (f, negative(f)):
                side = self.impose(p, shift(signed, -1))
                if side is not None:
                    yield side
            p = self.impose(p, f, True)
            if p is None:
                break

    def describe(self, p):
        if self.backend == "cone":
            vertices = sorted(r for r in p.rays if r[0] > 0)
            directions = sorted(r[1:] for r in p.rays if r[0] == 0)
            return {
                "vertices": vertices,
                "directions": directions,
                "integer_witness": p.integer_witness(),
            }
        return {
            "constraints": str(p.minimized_constraints()),
            "has_integer_point": p.contains_integer_point(),
        }


def histogram(s, small, large):
    """Output multiplicities from the five paired counts, the middle and the two borrows."""
    h = list(s[:5]) + list(reversed(s[:5]))
    h[9] = plus(h[9], s[5])
    for digit, delta in ((small, -1), (small - 1, 1), (9 - large, -1), (10 - large, 1)):
        h[digit] = shift(h[digit], delta)
    return tuple(h)


def initial_region(R, lo, hi):
    p = R.orthant()
    for i in range(5):
        differences = {d for d in range(lo, hi + 1) if min(d, 9 - d) == i}
        if differences:
            forced = len(differences & {lo, hi})
            p = R.impose(p, shift(PARAMETERS[i], -forced))
        else:
            p = R.impose(p, PARAMETERS[i], True)
    if hi == 1:
        p = R.impose(p, shift(PARAMETERS[1], -2))
    return p


def pair_digits(R, p, h):
    """Match the remaining lowest and highest digits from the outside in."""

    def walk(region, i, j, low_count, high_count, m):
        if i >= j:
            yield region, m
            return
        left, right = R.split(region, minus(high_count, low_count))
        if left is not None:
            out = list(m)
            out[j - i - 1] = plus(out[j - i - 1], low_count)
            yield from walk(left, i + 1, j, h[i + 1], minus(high_count, low_count), out)
        if right is not None:
            out = list(m)
            out[j - i - 1] = plus(out[j - i - 1], high_count)
            yield from walk(
                right, i, j - 1, minus(low_count, high_count), h[j - 1], out
            )

    yield from walk(p, 0, 9, h[0], h[9], [ZERO] * 9)


def extrema(R, p, m):
    for lo in range(9):
        positive, p = R.split(p, shift(m[lo], -1))
        if positive is not None:
            for hi in range(8, lo, -1):
                last, positive = R.split(positive, shift(m[hi], -1))
                if last is not None:
                    yield last, lo + 1, hi + 1
                if positive is None:
                    break
            if positive is not None:
                yield positive, lo + 1, lo + 1
        if p is None:
            break


def check_case(task):
    period, lo, hi, mode, backend = task
    R = Regions(backend)
    start = initial_region(R, lo, hi)
    if mode == "vary" and lo == 5:
        start = R.impose(start, PARAMETERS[5], True)
    original = histogram(PARAMETERS, lo, hi)
    width = total(original)
    middle = PARAMETERS[5]
    proper_divisors = [k for k in range(1, period) if period % k == 0]
    result = {
        "period": period,
        "extremes": [lo, hi],
        "middle": mode,
        "nodes": [0] * (period + 1),
        "returning_cells": 0,
        "primitive_cells": [],
    }

    def visit(region, h, history, depth):
        result["nodes"][depth] += 1
        if depth == period:
            fixed = R.equal(region, original, h)
            if fixed is None:
                return
            result["returning_cells"] += 1
            for j in proper_divisors:
                short = R.equal(fixed, original, history[j])
                if short is not None and short.contains(fixed):
                    return
            cells = [fixed]
            for j in proper_divisors:
                cells = [
                    out
                    for cell in cells
                    for out in R.unequal(cell, original, history[j])
                ]
                if not cells:
                    return
            result["primitive_cells"].extend(R.describe(cell) for cell in cells)
            return
        if depth in proper_divisors:
            short = R.equal(region, original, h)
            if short is not None and short.contains(region):
                return
        for domain, m in pair_digits(R, region, h):
            count = total(m)
            next_middle = minus(width, plus(count, count))
            displacement = minus(next_middle, middle)
            if mode == "const" or depth + 1 == period:
                domain = R.impose(domain, displacement, True)
            elif depth == 0:
                domain = R.impose(domain, shift(displacement, -2), True)
            else:
                domain = R.impose(domain, displacement)
                if domain is not None:
                    domain = R.impose(
                        domain, shift(negative(displacement), 2 * (depth + 1))
                    )
            if domain is None:
                continue
            s = (
                m[8],
                plus(m[0], m[7]),
                plus(m[1], m[6]),
                plus(m[2], m[5]),
                plus(m[3], m[4]),
                next_middle,
            )
            for cell, low, high in extrema(R, domain, m):
                if mode == "const" and (low, high) < (lo, hi):
                    continue
                if depth + 1 == period and (low, high) != (lo, hi):
                    continue
                if high == 1:
                    cell = R.impose(cell, shift(count, -2))
                    if cell is None:
                        continue
                nxt = histogram(s, low, high)
                visit(cell, nxt, history + [nxt], depth + 1)

    visit(start, original, [original], 0)
    return result


def cases(period, backend):
    for lo in range(1, 10):
        for hi in range(lo, 10):
            yield period, lo, hi, "const", backend
            if (lo < 5 and hi == 5) or (lo == 5 and hi > 5):
                yield period, lo, hi, "vary", backend


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("period", type=int, nargs="+")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--backend", choices=["cone", "ppl"], default="cone")
    args = parser.parse_args()
    if any(p < 2 for p in args.period):
        parser.error("Use periods at least two. The all-equal digit state is excluded.")
    tasks = [t for p in args.period for t in cases(p, args.backend)]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for answer in pool.map(check_case, tasks):
            print(json.dumps(answer, separators=(",", ":")), flush=True)
