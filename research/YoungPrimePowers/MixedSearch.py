"""Classify orders with a nontrivial cofactor supported on primes above 100."""

from collections import Counter, defaultdict
from functools import cache
from math import gcd

from BalancedMedians import UNITS, ZERO, dot, factors, project, restrict, sub
from PrimePowers import PowerCensus, affine_systems, cut_affine, flat_groups, slopes


@cache
def large(n):
    return frozenset(q for q in factors(n) if q > 100)


def initial_contents(p):
    """Overcount the slope contents of the initial systems, allowing every phase."""
    contents = set()
    kernel = cache(restrict)
    for system in affine_systems(p):
        basis = UNITS
        for row, _ in system:
            content, basis = kernel(basis, project(row, basis))
            contents.add(content)
    return contents


class Mixed(PowerCensus):
    def __init__(self, p):
        super().__init__(p)
        self.primes = set()
        self.linear = set()
        self.max_support = 0

    def run(self):
        for system in affine_systems(self.p):
            self.starts += 1
            states = [(UNITS, ZERO, self.p)]
            for row, offset in system:
                states = [
                    child
                    for b, a, d in states
                    for child in cut_affine(
                        b, a, d, project(row, b), dot(row, a) + offset * (d // self.p), self.p
                    )
                ]
            for b, a, d in states:
                if not b or not any(row[5] for row in b):
                    continue
                if any(all(dot(w, a) % d == 0 for w in group) for group in flat_groups(b)):
                    continue
                # Coefficients attached to a common free slope share its
                # p-primary character. Its fixed phases live in Q(mu_d).
                terms = defaultdict(Counter)
                for v, e, c in slopes(b):
                    terms[v][dot(a, e) % d] += c
                weight = sum(
                    any(row.get(h, 0) != row.get((h + d // self.p) % d, 0) for h in row)
                    for row in terms.values()
                )
                self.max_support = max(self.max_support, weight)
                self.visit(b, a, d)

    def visit(self, basis, a, den):
        # The step must generate a nontrivial component of order coprime to p.
        if not basis or all(b[5] == 0 for b in basis):
            return
        if any(all(dot(w, a) % den == 0 for w in group) for group in flat_groups(basis)):
            return
        key = self.key(basis, a, den)
        if key in self.seen:
            return
        self.seen.add(key)
        self.nodes[len(basis)] += 1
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
        if len(basis) == 1:
            zs = {key[0][0] for key in origins}
            ws = {key[0][0] for key in opponents}
            remaining = None
            for z in sorted(zs):
                pot = set().union(*(large(abs(z - x)) for x in ws if x != z))
                remaining = pot if remaining is None else remaining & pot
                if not remaining:
                    break
            self.linear.update(remaining)
            return
        counts = Counter(v for v, h in opponents)
        v, h = max(origins, key=lambda k: counts[k[0]])
        children = set()
        for w, k in opponents:
            if v != w:
                l = sub(v, w)
                self.primes.update(large(gcd(*l)))
                children.update(cut_affine(basis, a, den, l, h - k, self.p))
        for child in sorted(children):
            self.visit(*child)


if __name__ == "__main__":
    from sys import argv

    for p in map(int, argv[1:]):
        t = Mixed(p)
        for g in initial_contents(p):
            t.primes.update(large(g))
        t.run()
        print(
            p,
            "systems",
            t.starts,
            "support bound",
            t.max_support,
            "branch primes",
            sorted(t.primes),
            "line primes",
            sorted(t.linear),
            "generic",
            len(t.generic),
            "dims",
            sorted(t.nodes.items()),
            flush=True,
        )
        if (
            t.generic
            or t.primes
            or t.linear
            or t.max_support > 100
            or t.starts != {3: 1720, 5: 2424}.get(p, 120)
        ):
            raise ArithmeticError("Unresolved mixed-order branches")
