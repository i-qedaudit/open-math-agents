"""Extract necessary linear conditions on odd-order zeros by exact resultants."""

from math import gcd
from functools import cache
from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_mpoly_ctx, nmod_poly
from FactorLines import orders


def univariate_orders(a):
    up = fmpz_poly(a)
    degree = up.degree()
    return tuple(m for m in orders(3, degree) if not (up % fmpz_poly.cyclotomic(m)))


@cache
def modular_cyclotomic(n, ell):
    return nmod_poly([int(a) for a in fmpz_poly.cyclotomic(n)], ell)


def modular_orders(coeffs, ell):
    lo = min(coeffs)
    hi = max(coeffs)
    f = nmod_poly([coeffs.get(i, 0) for i in range(lo, hi + 1)], ell)
    return [m for m in orders(3, f.degree()) if not (f % modular_cyclotomic(m, ell))]


def checked_factors(poly):
    unit, pieces = poly.factor()
    reconstructed = poly.context().constant(int(unit))
    for factor, power in pieces:
        reconstructed *= factor**power
    if reconstructed != poly or not unit:
        raise ArithmeticError("Incomplete resultant factorization")
    return pieces


class Projection:
    def __init__(self, dim):
        self.ring = fmpz_mpoly_ctx.get(tuple("xyzwuv"[:dim]))
        self.dim = dim
        self.sizes = []

    def constraints(self, words):
        e0 = next(iter(words))
        differences = [tuple(x - y for x, y in zip(e, e0)) for e in words if e != e0]
        if not differences:
            return set()
        first = differences[0]
        g = gcd(*(abs(x) for x in first))
        u = tuple(x // g for x in first)
        j = next(i for i, x in enumerate(u) if x)
        if u[j] < 0:
            u = tuple(-x for x in u)
        f = {}
        for e, c in words.items():
            t = e[j] - e0[j]
            k, r = divmod(t, u[j])
            if r or any(z + w * k != x for z, w, x in zip(e0, u, e)):
                break
            f[k] = c
        else:
            a, b = min(f), max(f)
            return {(u, q) for q in univariate_orders([f.get(k, 0) for k in range(a, b + 1)])}
        low = [min(e[j] for e in words) for j in range(self.dim)]
        centered = {tuple(x - y for x, y in zip(e, low)): c for e, c in words.items()}
        p = self.ring.from_dict(centered)
        s = self.ring.from_dict({tuple(2 * i for i in e): c for e, c in centered.items()})
        deg = list(map(int, p.degrees()))
        j = min((i for i in range(self.dim) if deg[i]), key=lambda i: deg[i])
        active = [i for i in range(self.dim) if deg[i]]
        if len(active) == 2:
            other = active[1] if j == active[0] else active[0]
            unit = tuple(int(i == other) for i in range(self.dim))
            for ell in (65537, 65539, 65543):
                field = nmod_mpoly_ctx.get(tuple("xyzwuv"[: self.dim]), ell)
                modp = field.from_dict(centered)
                mods = field.from_dict({tuple(2 * i for i in e): c for e, c in centered.items()})
                if modp.degrees()[j] != deg[j] or mods.degrees()[j] != 2 * deg[j]:
                    continue
                rr = modp.resultant(mods, j)
                if not rr:
                    continue
                vals = {int(e[other]): int(c) for e, c in rr.to_dict().items()}
                conductors = modular_orders(vals, ell)
                self.sizes.append((deg, j, len(rr), tuple(map(int, rr.degrees())), ell))
                return {(unit, m) for m in conductors}
        r = p.resultant(s, j)
        if not r:
            raise ArithmeticError(("invariant multivariate factor", deg, len(words)))
        sizes = tuple(map(int, r.degrees()))
        self.sizes.append((deg, j, len(r), sizes))
        terms = {tuple(map(int, e)): int(v) for e, v in r.to_dict().items()}
        if sum(s > 0 for s in sizes) == 1:
            return self.constraints(terms)
        fs = checked_factors(r)
        ans = set()
        for fac, mult in fs:
            t = {tuple(map(int, e)): int(v) for e, v in fac.to_dict().items()}
            ans.update(self.constraints(t))
        return ans
