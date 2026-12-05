from functools import cache
import sys
from flint import fmpz_mpoly_ctx
from FactorSearch import FactorSearch, read_factors
from FactorLines import line_checks, phi_poly
from Projection import Projection, checked_factors
from BalancedMedians import factors


@cache
def constraint_list(dim, d, items):
    ring = fmpz_mpoly_ctx.get(tuple("xyzwuv"[:dim]))
    low = [min(w[i] for (w, h), c in items) for i in range(dim)]
    if d == 1:
        poly = ring.from_dict({tuple(x - y for x, y in zip(w, low)): c for (w, h), c in items})
    else:
        bigger = fmpz_mpoly_ctx.get(tuple("xyzwuv"[:dim]) + ("a",))
        obj = bigger.from_dict(
            {tuple(x - y for x, y in zip(w, low)) + (h,): c for (w, h), c in items}
        )
        phi = bigger.from_dict({(0,) * dim + (i,): z for i, z in enumerate(phi_poly(d)) if z})
        norm = obj.resultant(phi, dim)
        poly = ring.from_dict({tuple(map(int, e[:-1])): z for e, z in norm.to_dict().items()})
    if not poly:
        return None
    p = Projection(dim)
    fac = checked_factors(poly)
    cond = set()
    for f, k in fac:
        cond.update(p.constraints({tuple(map(int, e)): int(v) for e, v in f.to_dict().items()}))
    return tuple(sorted(cond))


class Search(FactorSearch):
    def unresolved(self, b, a, d, coeff, odd):
        if len(b) >= 4:
            super().unresolved(b, a, d, coeff, odd)
            return
        conditions = constraint_list(len(b), d, tuple(sorted(coeff.items())))
        if conditions is None:
            self.stuck[("generic complex", len(b), d)] += 1
            return
        groups = set()
        for u, k in conditions:
            if any(q < self.cutoff for q in factors(k)):
                continue
            groups.update(self.cuts(b, a, d, tuple(k * x for x in u), 0))
        self.collision[("resultant", len(b), d)] += 1
        for child in sorted(groups):
            self.visit(*child)


if __name__ == "__main__":
    for p in map(int, sys.argv[1:]):
        q = Search(p)
        for b, fs in read_factors():
            q.analyze(b, fs)
        print(p, "stuck", q.stuck, "collisions", q.collision, "nodes", q.visited, flush=True)
        line_checks(q)
