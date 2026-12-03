"""Exact affine-branch traversal for unpadded base-ten Kaprekar cycles."""

from functools import lru_cache
from operator import add, sub
import argparse
import time
from concurrent.futures import ProcessPoolExecutor
import islpy as isl

names = ("one", "two", "three", "four", "z")
space = isl.Space.create_from_names(isl.DEFAULT_CONTEXT, set=list(names))
univ = isl.BasicSet.universe(space)
zero = (0,) * 6
unit = (1, 0, 0, 0, 0, 0)
basis = [tuple(int(i == j) for i in range(6)) for j in range(1, 6)]


def plus(x, y):
    return tuple(map(add, x, y))


def minus(x, y):
    return tuple(map(sub, x, y))


def addc(x, c):
    return (x[0] + c, *x[1:])


def neg(x):
    return tuple(-i for i in x)


def summ(seq):
    a = zero
    for x in seq:
        a = plus(a, x)
    return a


@lru_cache(maxsize=65536)
def constraint(e, eq):
    v = {name: a for name, a in zip(names, e[1:]) if a}
    if e[0]:
        v[1] = e[0]
    return (isl.Constraint.eq_from_names if eq else isl.Constraint.ineq_from_names)(
        space, v
    )


def clip(dom, e, eq=False):
    if e[1:] == zero[1:]:
        return dom if (e[0] == 0 if eq else e[0] >= 0) else None
    result = dom.add_constraint(constraint(e, eq))
    return None if result.is_empty() else result


def split(dom, e):
    yes = clip(dom, e)
    if yes is None:
        return None, dom
    no = clip(dom, addc(neg(e), -1))
    if no is None:
        return dom, None
    return yes, no


def group(d):
    return min(d, 9 - d)


def seed(q, small, large):
    s = ((q, *zero[1:]), *basis)
    dom = univ
    for x in basis:
        dom = clip(dom, x)
    for i in range(5):
        forced = len({d for d in (small, large) if group(d) == i})
        if any(group(d) == i for d in range(small, large + 1)):
            dom = clip(dom, addc(s[i], -forced))
        else:
            dom = clip(dom, s[i], True)
        if dom is None:
            return
    if large == 1:
        dom = clip(dom, addc(s[1], -2))
        if dom is None:
            return
    return dom, (small, large, s)


def new_hist(state):
    lo, hi, s = state
    h = [s[min(i, 9 - i)] for i in range(10)]
    h[9] = plus(h[9], s[5])
    for i, delta in [(lo, -1), (lo - 1, 1), (9 - hi, -1), (10 - hi, 1)]:
        h[i] = addc(h[i], delta)
    return h


def sorted_cuts(dom, ps, n):
    # The smallest unsorted folded cut is at one of the two ends.
    right = tuple(minus(n, p) for p in ps)

    def visit(d, i, j, ordered):
        if i > j:
            yield d, ordered
            return
        L, R = ps[i], right[j]
        yes, no = split(d, minus(R, L))
        if yes is not None:
            yield from visit(yes, i + 1, j, ordered + (L,))
        if no is not None:
            yield from visit(no, i, j - 1, ordered + (R,))

    yield from visit(dom, 0, 8, ())


def nonzero_extremes(dom, m):
    def first(d, i):
        for j in range(i, 9):
            hp, hz = split(d, addc(m[j], -1))
            if hp is not None:
                yield from last(hp, j)
            if hz is None:
                break
            d = hz

    def last(d, i):
        for j in range(8, i, -1):
            hp, hz = split(d, addc(m[j], -1))
            if hp is not None:
                yield hp, i + 1, j + 1
            if hz is None:
                return
            d = hz
        yield d, i + 1, i + 1

    yield from first(dom, 0)


def successors(dom, state, n):
    h = new_hist(state)
    ps = []
    v = zero
    for x in h[:-1]:
        v = plus(v, x)
        ps.append(v)
    for subdom, t in sorted_cuts(dom, ps, n):
        m = tuple(reversed([minus(b, a) for a, b in zip((zero,) + t, t)]))
        z = minus(n, plus(t[-1], t[-1]))
        s = (m[8], *(plus(m[i - 1], m[8 - i]) for i in range(1, 5)), z)
        for d, lo, hi in nonzero_extremes(subdom, m):
            if hi == 1:
                d = clip(d, addc(m[0], -2))
                if d is None:
                    continue
            yield d, (lo, hi, s)


def eqstate(dom, x, y):
    if x[:2] != y[:2]:
        return None
    for a, b in zip(x[2], y[2]):
        dom = clip(dom, minus(a, b), True)
        if dom is None:
            break
    return dom


def report(q, small, large, period):
    initial = seed(q, small, large)
    if initial is None:
        return
    dom, start = initial
    n = plus(summ(start[2][:5]), summ(start[2]))
    visits = [0] * (period + 1)
    outcomes = []

    def visit(d, state, states, depth):
        visits[depth] += 1
        if depth == period:
            fixed = eqstate(d, start, state)
            if fixed is None:
                return
            primitive = isl.Set.from_basic_set(fixed)
            for j in range(1, period):
                if period % j == 0:
                    same = eqstate(fixed, start, states[j])
                    if same is not None:
                        primitive = primitive.subtract(same.to_set())
            if not primitive.is_empty():
                outcomes.append(
                    (str(primitive.coalesce()), str(primitive.sample_point()))
                )
            return
        if depth and period % depth == 0:
            same = eqstate(d, start, state)
            if same is not None and d.is_subset(same):
                return
        for d2, y in successors(d, state, n):
            if y[:2] < start[:2]:
                continue
            if depth + 1 == period and y[:2] != start[:2]:
                continue
            visit(d2, y, states + [y], depth + 1)

    before = time.monotonic()
    visit(dom, start, [start], 0)
    print(
        q,
        small,
        large,
        "period",
        period,
        "nodes",
        visits,
        "regions",
        len(outcomes),
        "secs",
        round(time.monotonic() - before, 3),
        flush=True,
    )
    for v in outcomes:
        print("solution", q, small, large, *v, flush=True)


def verify_case(case):
    report(*case)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("period", nargs="?", type=int, default=6)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.workers < 1 or args.period < 2:
        parser.error("workers must be positive and period must be at least two")
    cases = [
        (int(hi == 9), lo, hi, args.period)
        for lo in range(1, 10)
        for hi in range(lo, 10)
    ]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        list(pool.map(verify_case, cases))


if __name__ == "__main__":
    main()
