"""Construct skylines and verify them with an independent exact slope scan."""

from dataclasses import dataclass
from functools import lru_cache
from math import isqrt


def degrees(heights):
    n = len(heights)
    degree = [0] * n
    for i, base in enumerate(heights):
        numerator, denominator = 0, 0
        for j in range(i + 1, n):
            rise, run = heights[j] - base, j - i
            if denominator == 0 or rise * denominator >= numerator * run:
                degree[i] += 1
                degree[j] += 1
                numerator, denominator = rise, run
    return degree


@dataclass(frozen=True)
class Plan:
    n: int
    cost: int
    peak: int
    width: int = 0
    flat_children: bool = False


def flat(n):
    return Plan(n, n * max(0, n - 1), max(0, n - 1))


def dimensions(n, b):
    r, t = divmod(n - b, b + 1)
    return r, t, r - 1 + 2 * b


def candidate(n, b, ordinary, last, flat_children):
    r, t, high = dimensions(n, b)
    if r < 2:
        return None
    maximum_ordinary = max(ordinary.peak + 2, last.peak + 1)
    # Constant blocks have no internal roof above the segment to a separator.
    if not flat_children and (b + t) * maximum_ordinary > high:
        return None
    if maximum_ordinary + t >= high:
        return None
    # r ordinary blocks of length b, followed by the final block of length b+t.
    # Left and right exterior blocks gain one each. Every interior roof gains two.
    increments = 2 * (r - 1) * b + b + (b + t)
    cost = r * high + t + r * ordinary.cost + last.cost + increments
    return Plan(n, cost, high + t, b, flat_children)


@lru_cache(None)
def best(n):
    if n < 0:
        raise ValueError("negative skyline length")
    choice = flat(n)
    for b in range(1, (n - 2) // 3 + 1):
        r, t, _ = dimensions(n, b)
        if r < 2:
            continue
        for flat_children in (True, False):
            child = flat if flat_children else best
            option = candidate(n, b, child(b), child(b + t), flat_children)
            if option is not None and (option.cost, option.peak) < (choice.cost, choice.peak):
                choice = option
    return choice


def integer_root(x, q):
    """The greatest integer u with u**q <= x."""
    lo, hi = 0, 1 << ((x.bit_length() + q - 1) // q)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** q <= x:
            lo = mid
        else:
            hi = mid
    return lo


@lru_cache(None)
def guaranteed(n):
    """The construction in Theorem 3, using integer arithmetic for the scale."""
    if n < 0:
        raise ValueError("negative skyline length")
    if n <= 1:
        return flat(n)
    q = 32 * n.bit_length()
    # beta = (3-sqrt(5))/2. The square root is irrational for positive q.
    p = (3*q - isqrt(5*q*q) - 1) // 2
    u = integer_root(n ** p, q)
    if u < 60:
        return flat(n)
    b = u // 16 - 1
    _, t, _ = dimensions(n, b)
    ordinary, last = guaranteed(b), guaranteed(b + t)
    result = candidate(n, b, ordinary, last, False)
    if result is None:
        raise ArithmeticError("separator inequalities failed")
    return result


def heights(plan, choose=best):
    if plan.width == 0:
        return [plan.peak] * plan.n
    b = plan.width
    r, t, high = dimensions(plan.n, b)
    child = flat if plan.flat_children else choose
    inside, end = heights(child(b), choose), heights(child(b + t), choose)
    ans = [h + 1 for h in inside]
    for j in range(r):
        ans.append(high + (t if j == r - 1 else 0))
        if j < r - 1:
            ans.extend(h + 2 for h in inside)
    ans.extend(h + 1 for h in end)
    return ans


def verify(n):
    plan = best(n)
    result = heights(plan)
    assert len(result) == n and sum(result) == plan.cost
    assert max(result, default=0) == plan.peak
    assert degrees(result) == result, (n, plan)
    return plan


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=300)
    parser.add_argument("--extra", type=int, nargs="*", default=[])
    parser.add_argument("--bound", type=int, nargs="*", default=[])
    args = parser.parse_args()
    for n in range(args.through + 1):
        verify(n)
    print(f"Verified every constructed skyline of length 0 through {args.through}.")
    for n in args.extra:
        result = verify(n)
        print(f"n={n}  total={result.cost}  tallest={result.peak}  base block={result.width}")

    for n in args.bound:
        result = guaranteed(n)
        print(f"recursive theorem n={n}  total={result.cost}  tallest={result.peak}  base block={result.width}")
