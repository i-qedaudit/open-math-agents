"""Enumerate square roots with a prescribed divisor count, using integer arithmetic."""
from bisect import bisect_right
from functools import lru_cache
from math import isqrt, prod


@lru_cache(None)
def partitions(n, smallest=3):
    """Nondecreasing unordered factorizations of the odd integer n."""
    if n == 1:
        return ((),)
    result = [(n,)] if n >= smallest else []
    for f in range(smallest, isqrt(n) + 1, 2):
        if n % f == 0:
            result.extend((f,) + tail for tail in partitions(n // f, f))
    return tuple(result)


class PrimeTable:
    def __init__(self):
        self.bound = 0
        self.values = []

    def through(self, limit):
        if limit > self.bound:
            self.bound = max(100, limit, 2 * self.bound)
            sieve = bytearray([1]) * (self.bound + 1)
            sieve[0:2] = bytes(2)
            for p in range(2, isqrt(self.bound) + 1):
                if sieve[p]:
                    count = 1 + (self.bound - p * p) // p
                    sieve[p * p::p] = bytes(count)
            self.values = [p for p in range(2, self.bound + 1) if sieve[p]]
        return self.values[:bisect_right(self.values, limit)]


primes = PrimeTable()


def root(x, exponent):
    """Integer floor of the positive exponent-th root."""
    if exponent == 1 or x <= 1:
        return x
    if exponent == 2:
        return isqrt(x)
    lo, hi = 1, 1 << ((x.bit_length() + exponent - 1) // exponent)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** exponent <= x:
            lo = mid
        else:
            hi = mid
    return lo


def exponents(factors):
    return tuple((f - 1) // 2 for f in reversed(factors))


@lru_cache(None)
def candidate_scale(t, forbidden=(7, 13, 17)):
    available = [p for p in primes.through(100) if p not in forbidden]
    r = max(map(len, partitions(t)))
    while len(available) < r:
        available = [p for p in primes.through(2 * primes.bound) if p not in forbidden]
    return min(prod(p ** e for p, e in zip(available, exponents(f)))
               for f in partitions(t))


def possible_roots(target, limit):
    result = set()

    def visit(remaining, current, used, previous):
        if not remaining:
            result.add(current)
            return
        e, *tail = remaining
        small = [p for p in primes.through(100) if p not in used]
        while len(small) < len(tail):
            small = [p for p in primes.through(2 * primes.bound) if p not in used]
        # Allow the next prime to be reused in this lower bound for the tail.
        floor_tail = prod(p ** k for p, k in zip(small, tail))
        upper = root(limit // (current * floor_tail), e)
        lower = previous[1] + 1 if previous and previous[0] == e else 2
        for p in primes.through(upper):
            if p < lower or p in used:
                continue
            visit(tail, current * p ** e, used | {p}, (e, p))

    for factors in partitions(target):
        visit(exponents(factors), 1, set(), None)
    return sorted(result)


def solve(n):
    """Return the exact minimizing roots and the conjectured middle root."""
    if n < 1:
        raise ValueError("the OEIS sequence begins at n=1")
    bound = 13 * candidate_scale(2 * n - 1)
    roots = possible_roots(6 * n - 3, isqrt(2 * bound * bound - 1))
    by_square = {x * x: x for x in roots}
    for j, middle in enumerate(roots):
        if middle > bound:
            break
        for left in roots[:j]:
            right = by_square.get(2 * middle * middle - left * left)
            if right is not None:
                return (left, middle, right), bound
    raise ArithmeticError("the guaranteed progression was absent")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stop", type=int)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.start <= args.stop:
        parser.error("require 1 <= start <= stop")
    exceptions = 0
    for n in range(args.start, args.stop + 1):
        triple, bound = solve(n)
        if triple[1] < bound:
            exceptions += 1
        if args.all or triple[1] < bound:
            print(n, *triple, bound, flush=True)
    print(f"Checked {args.start} through {args.stop}. Strict improvements: {exceptions}.")
