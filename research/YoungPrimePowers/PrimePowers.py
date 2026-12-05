"""Exact affine congruence search for medians whose polygon has prime-power order."""

from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, permutations, product
from math import gcd
import sys

from BalancedMedians import (
    ZERO,
    UNITS,
    S,
    OFF,
    POLY,
    GROUPS,
    sub,
    scale,
    dot,
    bezout,
    combine,
    hermite,
    restrict,
    project,
    initial_systems,
)


@lru_cache(maxsize=12000)
def split_basis(basis, h):
    """Isolate the nonzero value of an integral row by unimodular operations."""
    dirs = list(basis)
    vals = list(h)
    k = next(i for i, c in enumerate(vals) if c)
    dirs[0], dirs[k] = dirs[k], dirs[0]
    vals[0], vals[k] = vals[k], vals[0]
    for j in range(1, len(dirs)):
        a, b = vals[0], vals[j]
        if b:
            g, u, v = bezout(a, b)
            x, y = dirs[0], dirs[j]
            dirs[0] = combine(u, x, v, y)
            dirs[j] = combine(-b // g, x, a // g, y)
            vals[0], vals[j] = g, 0
    if vals[0] < 0:
        vals[0] = -vals[0]
        dirs[0] = scale(-1, dirs[0])
    return vals[0], dirs[0], hermite(dirs[1:])


@cache
def annihilator(basis):
    rows = UNITS
    for b in basis:
        _, rows = restrict(rows, project(b, rows))
    return rows


@cache
def flat_groups(basis):
    return tuple(
        tuple(group) for group in GROUPS if all(all(dot(w, b) == 0 for b in basis) for w in group)
    )


@lru_cache(maxsize=1200)
def slopes(basis):
    return tuple((project(e, basis), e, c) for e, c in POLY.items())


def ppart(n, p):
    m = 1
    while n % p == 0:
        m *= p
        n //= p
    return m, n


def offsets_for(numer, den, g, p):
    m, unit = ppart(g, p)
    start = (-numer * pow(unit, -1, den)) % den
    return den * m, range(start, den * m, den)


def cut_affine(basis, a, den, h, numer, p):
    if not any(h):
        if numer % den == 0:
            yield basis, a, den
        return
    g, pivot, kernel = split_basis(basis, h)
    newden, values = offsets_for(numer, den, g, p)
    mult = newden // den
    for v in values:
        new = tuple((mult * t + v * b) % newden for t, b in zip(a, pivot))
        yield kernel, new, newden


DOUBLE = tuple(sub(scale(2, r), S) for r in OFF)


def block_equations(block, p):
    first = block[0]
    for indices in permutations(range(1, p)):
        for signs in product((1, -1), repeat=p - 1):
            yield tuple(
                (sub(scale(s, DOUBLE[i]), DOUBLE[first]), -k)
                for i, k, s in zip(block[1:], indices, signs)
            )


def affine_systems(p):
    for system in initial_systems():
        yield tuple((f, 0) for f in system)
    if p not in (3, 5):
        return
    six = range(6)
    for block in combinations(six, p):
        rest = tuple(i for i in six if i not in block)
        for eqs in block_equations(block, p):
            if p == 5:
                yield eqs + ((DOUBLE[rest[0]], 0),)
                continue
            for zero in rest:
                i, j = (k for k in rest if k != zero)
                for sign in (1, -1):
                    yield eqs + ((DOUBLE[zero], 0), (sub(DOUBLE[i], scale(sign, DOUBLE[j])), 0))
            if block[0] == 0:
                for others in block_equations(rest, p):
                    yield eqs + others


class PowerCensus:
    def __init__(self, p):
        self.p = p
        self.seen = set()
        self.nodes = Counter()
        self.bad = set()
        self.finite = 0
        self.max_order = 0
        self.generic = []
        self.starts = 0
        self.small_limit = 1300
        self.small = set()
        self.terminal_bounds = Counter()

    def small_powers(self, bound):
        order = self.p
        while order <= min(bound, self.small_limit):
            self.small.add(order)
            order *= self.p

    def key(self, b, a, den):
        residues = tuple(dot(w, a) % den for w in annihilator(b))
        g = gcd(den, *residues)
        d = den // g
        if d == 1:
            return b, 1, ()
        vals = tuple(r // g for r in residues)
        unit = next(r for r in vals if r % self.p)
        inv = pow(unit, -1, d)
        return b, d, tuple(r * inv % d for r in vals)

    def point(self, a, den):
        g = gcd(den, *a)
        n = den // g
        if n < 3 or gcd(a[5] // g, n) != 1:
            return
        if n <= self.small_limit:
            self.small.add(n)
            return
        v = tuple(x // g for x in a)
        if any(all(dot(w, v) % n == 0 for w in group) for group in GROUPS):
            return
        self.finite += 1
        self.max_order = max(self.max_order, n)
        totals = Counter()
        for e, c in POLY.items():
            totals[dot(e, v) % n] += c
        delta = n // self.p
        if all(totals[x] == totals[(x + delta) % n] for x in list(totals)):
            self.bad.add((n, tuple(t * pow(v[5], -1, n) % n for t in v)))

    def visit(self, basis, a, den):
        if not basis:
            self.point(a, den)
            return
        if any(all(dot(w, a) % den == 0 for w in group) for group in flat_groups(basis)):
            return
        if all(b[5] % self.p == 0 for b in basis) and den <= self.small_limit:
            self.small_powers(den)
            return
        key = self.key(basis, a, den)
        if key in self.seen:
            return
        self.seen.add(key)
        self.nodes[len(basis)] += 1
        # Keep the order-p difference in the coefficient group.
        vals = Counter()
        delta = den // self.p
        for v, e, c in slopes(basis):
            h = dot(e, a) % den
            vals[(v, h)] += c
            vals[(v, (h + delta) % den)] -= c
        pos = sorted(k for k, c in vals.items() if c > 0)
        neg = sorted(k for k, c in vals.items() if c < 0)
        if not pos or not neg:
            self.generic.append((basis, a, den))
            return
        origins, opponents = (pos, neg) if len(pos) >= len(neg) else (neg, pos)
        # Choose a term with many opponents on the same slope: unequal
        # constant phases on that slope can never cancel the chosen term.
        counts = Counter(v for v, h in opponents)
        seed = max(origins, key=lambda key: counts[key[0]])
        if len(basis) == 1:
            # Different slopes can coincide only if the parameter order
            # divides den times the p-part of their difference.
            origins1 = {v[0] for v, h in origins}
            opponents1 = {v[0] for v, h in opponents}
            power = self.p
            while True:
                representatives = {}
                for x in opponents1:
                    k = x % power
                    if k in representatives and representatives[k] != x:
                        representatives[k] = None
                    else:
                        representatives[k] = x
                found = next(
                    (x for x in sorted(origins1) if representatives.get(x % power, x) == x), None
                )
                if found is not None:
                    break
                power *= self.p
            bound = den * (power // self.p)
            self.terminal_bounds[bound] += 1
            if bound <= self.small_limit:
                self.small_powers(bound)
                return
            seed = next(k for k in origins if k[0][0] == found)
        v, h = seed
        children = set()
        for w, k in opponents:
            if w == v:
                continue
            for child in cut_affine(basis, a, den, sub(v, w), h - k, self.p):
                children.add(child)
        for child in sorted(children):
            self.visit(*child)

    def run(self):
        for eqs in affine_systems(self.p):
            self.starts += 1
            states = [(UNITS, ZERO, self.p)]
            for f, h in eqs:
                states = [
                    child
                    for b, a, d in states
                    for child in cut_affine(
                        b, a, d, project(f, b), dot(f, a) + h * (d // self.p), self.p
                    )
                ]
            for state in states:
                self.visit(*state)


if __name__ == "__main__":
    for p in map(int, sys.argv[1:]):
        solver = PowerCensus(p)
        solver.run()
        print(
            "p",
            p,
            "systems",
            solver.starts,
            "nodes",
            sorted(solver.nodes.items()),
            "finite",
            solver.finite,
            "largest tested",
            solver.max_order,
            "small orders",
            sorted(solver.small),
            "bad",
            sorted(solver.bad),
            "generic",
            len(solver.generic),
            flush=True,
        )
        expected_starts = {3: 1720, 5: 2424}.get(p, 120)
        if solver.bad or solver.generic or solver.starts != expected_starts:
            raise ArithmeticError(f"Uncertified power of {p}")
