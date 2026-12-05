"""Classify balanced integral determinants at every odd order."""

from collections import Counter
from functools import cache
from math import gcd
from BalancedMedians import GROUPS, POLY, UNITS, ZERO, dot, factors, initial_systems, project, sub
from PrimePowers import annihilator, flat_groups, slopes, split_basis


@cache
def primary_moduli(n):
    out = []
    for p in factors(n):
        k = 1
        while n % p == 0:
            n //= p
            k *= p
        out.append((p, k))
    return tuple(out)


def coset_key(b, a, d):
    residues = tuple(dot(w, a) % d for w in annihilator(b))
    g = gcd(d, *residues)
    d //= g
    if d == 1:
        return b, ()
    vals = [z // g for z in residues]
    components = []
    for p, m in primary_moduli(d):
        i = next(x for x in vals if x % p)
        u = pow(i, -1, m)
        components.append((m, tuple((v * u) % m for v in vals)))
    return b, tuple(components)


def odd_cuts(b, a, d, h, c):
    if not any(h):
        if c % d == 0:
            yield b, a, d
        return
    g, pivot, base = split_basis(b, h)
    two = g & -g
    m = g // two
    first = (-c * pow(two, -1, d)) % d
    dd = d * m
    for j in range(first, dd, d):
        v = tuple((m * x + j * y) % dd for x, y in zip(a, pivot))
        g0 = gcd(dd, *v)
        yield base, tuple(x // g0 for x in v), dd // g0


class Check:
    def __init__(self):
        self.seen = set()
        self.points = set()
        self.dims = Counter()
        self.orders = Counter()
        self.generic = set()
        self.bad = set()

    def point(self, a, d):
        if d < 3 or gcd(a[5], d) != 1:
            return
        u = pow(a[5], -1, d)
        v = tuple(x * u % d for x in a)
        key = (d, v)
        if key in self.points:
            return
        self.points.add(key)
        if any(all(dot(w, v) % d == 0 for w in group) for group in GROUPS):
            return
        self.orders[d] += 1
        coeff = Counter()
        for e, c in POLY.items():
            coeff[dot(e, v) % d] += c
        if not any(coeff.values()):
            self.bad.add(key)

    def visit(self, b, a, d):
        if not b:
            self.point(a, d)
            return
        if any(all(dot(w, a) % d == 0 for w in group) for group in flat_groups(b)):
            return
        key = coset_key(b, a, d)
        if key in self.seen:
            return
        self.seen.add(key)
        self.dims[len(b)] += 1
        coefficients = Counter()
        for v, e, c in slopes(b):
            coefficients[(v, dot(e, a) % d)] += c
        pos = sorted(x for x, c in coefficients.items() if c > 0)
        neg = sorted(x for x, c in coefficients.items() if c < 0)
        if not pos or not neg:
            self.generic.add((b, a, d))
            return
        starts, ends = (pos, neg) if len(pos) >= len(neg) else (neg, pos)
        counts = Counter(v for v, h in ends)
        v, z = max(starts, key=lambda x: counts[x[0]])
        children = set()
        for w, h in ends:
            if v != w:
                children.update(odd_cuts(b, a, d, sub(v, w), z - h))
        for child in sorted(children):
            self.visit(*child)

    def run(self):
        for family in initial_systems():
            states = [(UNITS, ZERO, 1)]
            for f in family:
                states = [
                    s for b, a, d in states for s in odd_cuts(b, a, d, project(f, b), dot(f, a))
                ]
            for state in states:
                self.visit(*state)
        print(
            "nodes",
            sorted(self.dims.items()),
            "normalized points",
            len(self.points),
            "orders",
            len(self.orders),
            "max order",
            max(self.orders, default=0),
            "generic",
            len(self.generic),
            "bad",
            len(self.bad),
            flush=True,
        )
        print("generic and bad samples", list(self.generic)[:3], list(self.bad)[:3], flush=True)
        if self.generic or self.bad:
            raise ArithmeticError("The balance classification has an unresolved case")


if __name__ == "__main__":
    Check().run()
