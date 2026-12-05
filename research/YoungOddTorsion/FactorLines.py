from functools import cache
from math import gcd, isqrt, lcm
from collections import Counter
from FactorSearch import FactorSearch, read_factors
from BalancedMedians import GROUPS, POLY, dot, factors, divisors
import sys


@cache
def phi(n):
    out = n
    for p in factors(n):
        out = out // p * (p - 1)
    return out


@cache
def orders(cut, lim):
    primes = [a for a in range(cut, lim + 2) if all(a % x for x in range(2, isqrt(a) + 1))]
    out = []

    def visit(k, n, h):
        out.append(n)
        for j in range(k, len(primes)):
            p = primes[j]
            z = h * (p - 1)
            if z > lim:
                break
            m = n * p
            while z <= lim:
                visit(j + 1, m, z)
                z *= p
                m *= p

    visit(0, 1, 1)
    return tuple(sorted(out))


@cache
def representatives(n, d, span, cut):
    h = span * phi(d)
    if phi(lcm(n, d)) > h:
        return ()
    g = gcd(n, d)
    seen = set()
    out = []
    for x in range(n):
        w = x % g
        if w not in seen and gcd(x, n) == 1:
            seen.add(w)
            out.append(x)
            if len(seen) == phi(g):
                break
    assert len(seen) == phi(g)
    return tuple(out)


@cache
def phi_poly(n):
    p = [-1] + [0] * (n - 1) + [1]
    for d in sorted(divisors(n) - {n}):
        f = phi_poly(d)
        ell = len(f) - 1
        q = [0] * (len(p) - ell)
        for j in range(len(q) - 1, -1, -1):
            c = p[j + ell]
            q[j] = c
            if c:
                for k, a in enumerate(f):
                    p[k + j] -= a * c
        assert not any(p)
        p = q
    return tuple(p)


def eval_zero(points, n):
    if n == 1:
        return not sum(points.values())
    v = [points.get(i, 0) for i in range(n)]
    f = phi_poly(n)
    for j in range(n - len(f), -1, -1):
        c = v[j + len(f) - 1]
        if c:
            for k, a in enumerate(f):
                v[j + k] -= a * c
    return not any(v)


@cache
def field(n):
    if n == 1:
        return 2, (1,)
    ell = (1000000000 // n) * n + 1
    while ell <= 1000000000 or not all(ell % k for k in range(2, isqrt(ell) + 1)):
        ell += n
    ps = factors(n)
    for i in range(2, ell):
        z = pow(i, (ell - 1) // n, ell)
        if all(pow(z, n // p, ell) != 1 for p in ps):
            break
    rr = [1]
    for _ in range(n - 1):
        rr.append(rr[-1] * z % ell)
    return ell, tuple(rr)


def geometric_zero(v, n):
    ell, r = field(n)
    z = lambda j: r[j % n]
    rows = []
    for x, y in zip((0, v[0], v[1]), v[2:5]):
        t = y + v[5]
        rows.append(
            (
                (2 * z(-x) - z(-y) - z(-t)) % ell,
                (z(y) + z(t) - 2 * z(x)) % ell,
                (z(x - y) + z(x - t) - z(y - x) - z(t - x)) % ell,
            )
        )
    a, b, c = rows
    value = sum(
        a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3]) for i in range(3)
    )
    if value % ell:
        return False
    poly = Counter()
    for e, c in POLY.items():
        poly[dot(e, v) % n] += c
    return eval_zero(poly, n)


def line_checks(solver):
    seen_points = set()
    generic = []
    bad = []
    tested = Counter()
    for orig, excluded, b, a, d, coeff in solver.line_data:
        slope = {}
        for (w, h), c in coeff:
            slope.setdefault(w[0], Counter())[h] += c
        nonzero = [v for v, row in slope.items() if not eval_zero(row, d)]
        if not nonzero:
            generic.append((b, a, d))
            continue
        extent = max(nonzero) - min(nonzero)
        if extent == 0:
            continue
        for n in orders(solver.cutoff, extent * phi(d)):
            for u in representatives(n, d, extent, solver.cutoff):
                den = lcm(n, d)
                param = [((den // d) * x + (den // n) * u * y) % den for x, y in zip(a, b[0])]
                origv = tuple(
                    sum(param[i] * row[j] for i, row in enumerate(orig)) % den for j in range(6)
                )
                g = gcd(den, *origv)
                N = den // g
                if N == 1 or gcd(origv[5] // g, N) != 1:
                    continue
                inv = pow(origv[5] // g, -1, N)
                v = tuple(x // g * inv % N for x in origv)
                if (N, v) in seen_points:
                    continue
                seen_points.add((N, v))
                if any(all(dot(w, v) % N == 0 for w in group) for group in GROUPS):
                    continue
                tested[N] += 1
                if geometric_zero(v, N):
                    bad.append((N, v))
    print(
        "lines",
        len(solver.line_data),
        "unique",
        len(seen_points),
        "candidate points",
        sum(tested.values()),
        "orders",
        len(tested),
        "maximum",
        max(tested, default=0),
        "generic",
        len(generic),
        "bad",
        len(bad),
        flush=True,
    )
    if bad or generic or solver.stuck:
        raise ArithmeticError((bad[:3], generic[:3], solver.stuck))


if __name__ == "__main__":
    q = FactorSearch(int(sys.argv[1]))
    for b, fs in read_factors():
        q.analyze(b, fs)
    print("stuck", q.stuck, flush=True)
    line_checks(q)
