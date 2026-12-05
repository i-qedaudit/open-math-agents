"""Explore the nonlinear factors on each ordinary matching template."""

from collections import Counter
from math import gcd
import json
from pathlib import Path
from BalancedMedians import (
    GROUPS,
    POLY,
    UNITS,
    ZERO,
    add,
    dot,
    factors as prime_factors,
    initial_systems,
    project,
    restrict,
    sub,
)
from PrimePowers import split_basis
from AllBalanced import coset_key


def multiply(a, b):
    out = Counter()
    for e, c in a.items():
        for f, h in b.items():
            out[add(e, f)] += c * h
    return {e: c for e, c in out.items() if c}


def read_factors():
    entries = json.loads(Path(__file__).with_name("pencil-factors.json").read_bytes())
    seen = set()
    for eqs in initial_systems():
        b = UNITS
        for e in eqs:
            content, b = restrict(b, project(e, b))
            if content & (content - 1):
                raise ArithmeticError("An initial matching has an odd elementary divisor")
        if b in seen or any(all(all(dot(w, x) == 0 for x in b) for w in group) for group in GROUPS):
            continue
        seen.add(b)
        name = ";".join(",".join(map(str, x)) for x in b)
        row = entries[name]
        target = Counter()
        for e, c in POLY.items():
            target[project(e, b)] += c
        target = {e: c for e, c in target.items() if c}
        out = {tuple(row["shift"]): row["unit"]}
        factors = []
        for coefficients, power in row["factors"]:
            f = {tuple(e): c for e, c in coefficients}
            for _ in range(power):
                out = multiply(out, f)
            factors.append(f)
        if out != target:
            raise ArithmeticError("An input factorization differs from the original determinant")
        yield b, factors
    if len(seen) != len(entries) or len(seen) != 30:
        raise ArithmeticError("The list of matching charts is incomplete")


def pad(x):
    return tuple(x) + (0,) * (6 - len(x))


class FactorSearch:
    def __init__(self, cutoff):
        self.cutoff = cutoff
        self.stuck = Counter()
        self.lines = Counter()
        self.visited = Counter()
        self.collision = Counter()
        self.char = set()
        self.line_data = []

    def analyze(self, b, fs):
        self.original = b
        self.forbidden = [[pad(project(g, b)) for g in group] for group in GROUPS]
        for factor in fs:
            self.terms = {pad(e): c for e, c in factor.items()}
            self.seen = set()
            self.visit(UNITS[: len(b)], ZERO, 1)

    def cuts(self, b, a, d, h, c):
        if not any(h):
            return
        g, pivot, base = split_basis(b, h)
        m = g
        for q in prime_factors(g):
            if q < self.cutoff:
                while m % q == 0:
                    m //= q
        unit = g // m
        first = (-c * pow(unit, -1, d)) % d
        dd = d * m
        for j in range(first, dd, d):
            v = tuple((m * x + j * y) % dd for x, y in zip(a, pivot))
            g0 = gcd(dd, *v)
            yield base, tuple(x // g0 for x in v), dd // g0

    def line(self, b, a, d, coeff, span):
        self.line_data.append((self.original, self.forbidden, b, a, d, tuple(coeff.items())))

    def unresolved(self, b, a, d, coeff, odd):
        self.stuck[(len(b), len(coeff), len(odd))] += 1

    def visit(self, b, a, d):
        if any(
            all(dot(w, a) % d == 0 and not any(project(w, b)) for w in group)
            for group in self.forbidden
        ):
            return
        key = coset_key(b, a, d)
        if key in self.seen:
            return
        self.seen.add(key)
        coeff = Counter()
        for e, c in self.terms.items():
            coeff[(project(e, b), dot(e, a) % d)] += c
        coeff = {key: v for key, v in coeff.items() if v}
        if not coeff:
            return
        g = gcd(*coeff.values())
        coeff = {e: c // g for e, c in coeff.items()}
        aug = sum(coeff.values())
        self.visited[len(b)] += 1
        if len(coeff) < 2 * self.cutoff and not any(
            p >= self.cutoff for p in prime_factors(abs(aug))
        ):
            return
        if len(b) <= 1:
            if len(b) == 0:
                self.stuck[(0, len(coeff), d)] += 1
                return
            z = [s[0] for s, h in coeff]
            self.lines[(d, max(z) - min(z))] += 1
            self.line(b, a, d, coeff, max(z) - min(z))
            return
        odd = sorted(k for k, c in coeff.items() if c % 2)
        if len(odd) >= 2 * self.cutoff or (len(odd) >= self.cutoff and aug % 2):
            self.unresolved(b, a, d, coeff, odd)
            return
        counts = Counter(v for v, h in odd)
        v, h = max(odd, key=lambda x: counts[x[0]])
        children = {s for w, k in odd if w != v for s in self.cuts(b, a, d, sub(v, w), h - k)}
        self.collision[len(b)] += 1
        for child in sorted(children):
            self.visit(*child)
