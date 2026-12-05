"""Classify balanced median determinants by pairing a six-term reduction modulo two.

Only exact integer arithmetic is used. A basis consists of independent integer
directions in the six coordinates (x2,x3,y1,y2,y3,s); x1 is fixed at zero.
"""

from collections import Counter
from functools import cache
from itertools import permutations, product
from math import gcd, isqrt, prod

ZERO = (0,) * 6
UNITS = tuple(tuple(int(i == j) for j in range(6)) for i in range(6))
X = (ZERO, UNITS[0], UNITS[1])
Y = UNITS[2:5]
S = UNITS[5]


def add(*vs):
    return tuple(map(sum, zip(*vs)))


def scale(k, v):
    return tuple(k * x for x in v)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3] + a[4] * b[4] + a[5] * b[5]


def support():
    rows = []
    for x, y in zip(X, Y):
        z = add(y, S)
        rows.append(
            (
                ((2, scale(-1, x)), (-1, scale(-1, y)), (-1, scale(-1, z))),
                ((-2, x), (1, y), (1, z)),
                ((1, sub(x, y)), (1, sub(x, z)), (-1, sub(y, x)), (-1, sub(z, x))),
            )
        )
    out = Counter()
    for perm in permutations(range(3)):
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))
        for selected in product(*(rows[i][p] for i, p in enumerate(perm))):
            cs, exps = zip(*selected)
            out[add(*exps)] += sign * prod(cs)
    return {e: c for e, c in out.items() if c}


POLY = support()
Y_SUM = add(*Y)
OFF = tuple(sub(add(X[i], scale(2, Y[j])), Y_SUM) for i in range(3) for j in range(3) if i != j)


def witness_groups():
    groups = [[S]]
    for x, y in zip(X, Y):
        groups.extend([[sub(x, y)], [sub(sub(x, y), S)]])
    for values in (X, Y):
        groups.extend([sub(values[i], values[j])] for i in range(3) for j in range(i + 1, 3))
    radial = [sub(scale(2, sub(x, y)), S) for x, y in zip(X, Y)]
    groups.append(radial)
    for i in range(3):
        j, k = [t for t in range(3) if t != i]
        groups.append(
            [
                radial[i],
                sub(add(X[j], X[k]), scale(2, X[i])),
                sub(add(Y[j], Y[k], S), scale(2, X[i])),
            ]
        )
    groups.append(
        [scale(3, sub(X[j], X[0])) for j in (1, 2)]
        + [sub(add(X[j], Y[j]), add(X[0], Y[0])) for j in (1, 2)]
    )
    return groups


GROUPS = witness_groups()


def bezout(a, b):
    old, r = abs(a), abs(b)
    u, v = 1, 0
    while r:
        k = old // r
        old, r = r, old - k * r
        u, v = v, u - k * v
    if b == 0:
        return old, (1 if a > 0 else -1), 0
    u = u if a >= 0 else -u
    return old, u, (old - a * u) // b


def combine(a, x, b, y):
    return tuple(a * u + b * v for u, v in zip(x, y))


def hermite(basis):
    """Canonical row Hermite form using unimodular row operations."""
    b = list(basis)
    rank = 0
    for j in range(6):
        pivot = next((i for i in range(rank, len(b)) if b[i][j]), None)
        if pivot is None:
            continue
        b[rank], b[pivot] = b[pivot], b[rank]
        for i in range(rank + 1, len(b)):
            a, c = b[rank][j], b[i][j]
            if not c:
                continue
            g, u, v = bezout(a, c)
            row, other = b[rank], b[i]
            b[rank] = combine(u, row, v, other)
            b[i] = combine(-c // g, row, a // g, other)
        if b[rank][j] < 0:
            b[rank] = scale(-1, b[rank])
        for i in range(rank):
            k = b[i][j] // b[rank][j]
            if k:
                b[i] = combine(1, b[i], -k, b[rank])
        rank += 1
    if rank != len(b):
        raise ArithmeticError("Dependent kernel directions")
    return tuple(b)


def restrict(basis, h):
    """Return content and saturated kernel of one equation in parameter space."""
    if not any(h):
        return 1, basis
    rows = list(basis)
    coeff = list(h)
    k = next(i for i, c in enumerate(coeff) if c)
    rows[0], rows[k] = rows[k], rows[0]
    coeff[0], coeff[k] = coeff[k], coeff[0]
    for j in range(1, len(rows)):
        a, b = coeff[0], coeff[j]
        if not b:
            continue
        g, u, v = bezout(a, b)
        x, y = rows[0], rows[j]
        rows[0] = combine(u, x, v, y)
        rows[j] = combine(-b // g, x, a // g, y)
        coeff[0], coeff[j] = g, 0
    return abs(coeff[0]), hermite(rows[1:])


def project(v, basis):
    return tuple(dot(v, b) for b in basis)


def factors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def divisors(n):
    return {v for d in range(1, isqrt(n) + 1) if n % d == 0 for v in (d, n // d)}


def exceptional_at(v, n):
    return all(any(dot(w, v) % n for w in group) for group in GROUPS)


def pairings(values):
    if not values:
        yield ()
        return
    a = values[0]
    for j in range(1, len(values)):
        for rest in pairings(values[1:j] + values[j + 1 :]):
            yield ((a, values[j]),) + rest


def initial_systems():
    for pairs in pairings(OFF):
        for choices in product((0, 1), repeat=3):
            yield tuple(
                sub(a, b) if bit == 0 else sub(add(a, b), S) for bit, (a, b) in zip(choices, pairs)
            )


class Census:
    def __init__(self):
        self.contents = set()
        self.lines = set()
        self.nodes = Counter()
        self.bad = set()

    def cut(self, basis, h):
        g, b = restrict(basis, h)
        self.contents.add(g)
        return b

    def line(self, b, coeff, seed, opponents):
        candidates = set()
        for e in opponents:
            candidates.update(divisors(abs(seed[0] - e[0])))
        for n in candidates:
            if n < 3 or n % 2 == 0 or gcd(n, b[5]) != 1:
                continue
            if not exceptional_at(b, n):
                continue
            totals = Counter()
            for (i,), v in coeff.items():
                totals[i % n] += v
            if all(v == 0 for v in totals.values()):
                self.bad.add((n, tuple(x * pow(b[5], -1, n) % n for x in b)))
        self.lines.add(b)

    @cache
    def visit(self, basis):
        d = len(basis)
        self.nodes[d] += 1
        if any(all(all(dot(w, b) == 0 for b in basis) for w in group) for group in GROUPS):
            return
        coeff = Counter()
        for e, c in POLY.items():
            coeff[project(e, basis)] += c
        coeff = {x: c for x, c in coeff.items() if c}
        if not coeff:
            raise ArithmeticError(("Unclassified rational solution", basis))
        pos = sorted(x for x, c in coeff.items() if c > 0)
        neg = sorted(x for x, c in coeff.items() if c < 0)
        origins, opponents = (pos, neg) if len(pos) >= len(neg) else (neg, pos)
        seed = origins[len(origins) // 2]
        if d == 1:
            self.line(basis[0], coeff, seed, opponents)
            return
        children = {self.cut(basis, sub(seed, f)) for f in opponents}
        for child in sorted(children):
            self.visit(child)

    def run(self):
        self.initial_contents = set()
        self.initial_support = Counter()
        for system in initial_systems():
            basis = UNITS
            for f in system:
                h = project(f, basis)
                g, basis = restrict(basis, h)
                self.initial_contents.add(g)
                self.contents.add(g)
            if not any(all(all(dot(w, b) == 0 for b in basis) for w in group) for group in GROUPS):
                coefficients = Counter()
                for exponent, value in POLY.items():
                    coefficients[project(exponent, basis)] += value
                self.initial_support[sum(c != 0 for c in coefficients.values())] += 1
            self.visit(basis)
        return sorted({p for g in self.contents for p in factors(g) if p != 2})


if __name__ == "__main__":
    census = Census()
    primes = census.run()
    print("support", len(POLY), "initial systems", sum(1 for _ in initial_systems()))
    print("kernel dimensions and counts", sorted(census.nodes.items()))
    print("contents", sorted(census.contents))
    print("odd exceptional characteristics", primes)
    print("finite counterexamples", sorted(census.bad))
    print("one-dimensional cases checked", len(census.lines))
    print("initial contents", sorted(census.initial_contents))
    print("surviving template support histogram", sorted(census.initial_support.items()))
    if (
        len(POLY) != 144
        or sum(POLY.values()) != 0
        or len(GROUPS) != 18
        or sum(1 for _ in initial_systems()) != 120
        or census.bad
        or set(primes) - set(range(3, 48))
        or any(n not in (1, 2, 4) for n in census.initial_contents)
        or sum(census.initial_support.values()) != 30
        or max(census.initial_support) != 100
    ):
        raise ArithmeticError("Uncertified balanced determinant classification")
