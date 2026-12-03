"""Exact polyhedral orbit calculations in base eight."""

from itertools import accumulate
from functools import lru_cache
from pathlib import Path
import json
import gzip
import islpy as I
from OctalModel import OFFSETS, coords, offset, standard, correction

LOCAL = Path(__file__).resolve().parent
CTX = I.DEFAULT_CONTEXT
VARS = ("q", "x", "y", "u", "z")
SPACE = I.Space.create_from_names(CTX, set=VARS)
ALL = I.BasicSet.universe(SPACE)
ZERO = (0,) * 6
Q, X, Y, U, Z = (tuple(int(i == j) for i in range(6)) for j in range(1, 6))


def plus(a, b):
    return tuple(i + j for i, j in zip(a, b))


def minus(a, b):
    return tuple(i - j for i, j in zip(a, b))


def shift(a, k):
    return (a[0] + k, *a[1:])


def scale(a, k):
    return tuple(k * i for i in a)


def total(seq):
    v = ZERO
    for f in seq:
        v = plus(v, f)
    return v


def fields(d):
    return Q, X, Y, U, shift(U, d[2]), shift(Y, d[1]), shift(X, d[0]), Z


@lru_cache(None)
def inequality(f):
    v = {k: a for k, a in zip(VARS, f[1:]) if a}
    if f[0]:
        v[1] = f[0]
    return I.Constraint.ineq_from_names(SPACE, v)


def clip(b, f):
    if not any(f[1:]):
        return b if f[0] >= 0 else None
    cell = b.add_constraint(inequality(f))
    return None if cell.is_empty() else cell


def split(cell, f):
    return clip(cell, f), clip(cell, shift(scale(f, -1), -1))


def order(b, ls, rs, i, j, ts):
    if i > j:
        yield b, ts
        return
    yes, no = split(b, minus(rs[j], ls[i]))
    if yes is not None:
        yield from order(yes, ls, rs, i + 1, j, ts + (ls[i],))
    if no is not None:
        yield from order(no, ls, rs, i, j - 1, ts + (rs[j],))


def extrema(d, m):
    for lo in range(7):
        v, d = split(d, shift(m[lo], -1))
        if v is not None:
            for hi in range(6, lo, -1):
                h, v = split(v, shift(m[hi], -1))
                if h is not None:
                    yield h, lo + 1, hi + 1
                if v is None:
                    break
            if v is not None:
                yield v, lo + 1, lo + 1
        if d is None:
            break


def expr(a):
    return (
        "("
        + "+".join(
            [str(a[0])] + [str(i) + "*" + k for k, i in zip(VARS, a[1:]) if i]
        ).replace("+-", "-")
        + ")"
    )


def graph(a):
    return I.Map.read_from_str(CTX, "{[q,x,y,u,z]->[" + ",".join(map(expr, a)) + "]}")


def domain(d):
    return aset(
        f"q>=0 and x>={max(0, -d[0])} and y>={max(0, -d[1])} and u>={max(0, -d[2])} and z>=0"
    )


def aset(s="1=1"):
    return I.Set.read_from_str(CTX, "{[q,x,y,u,z]:" + s + "}")


def union(ss):
    res = aset("1=0")
    for s in ss:
        res = res.union(s)
    return res.coalesce()


def build(d):
    h = fields(d)
    start = ALL
    for a in h:
        start = clip(start, a)
    n = total(h)
    l = tuple(accumulate(h[:-1], plus))
    r = tuple(minus(n, a) for a in l)
    out = {}
    for cell, ts in order(start, l, r, 0, 6, ()):
        m = tuple(reversed([minus(b, a) for a, b in zip((ZERO,) + ts, ts)]))
        center = minus(n, scale(ts[-1], 2))
        s = (
            m[6],
            plus(m[0], m[5]),
            plus(m[1], m[4]),
            plus(m[2], m[3]),
            plus(m[6], center),
        )
        for cp, b, a in extrema(cell, m):
            c = correction(b, a)
            dest = offset(c)
            assert dest in OFFSETS
            g = graph(
                tuple(shift(f, v) for f, v in zip(s, coords(c)))
            ).intersect_domain(cp)
            out[dest] = out[dest].union(g) if dest in out else g
    return {k: v.coalesce() for k, v in out.items()}


def catalogs():
    R, P = standard()
    known = {d: [] for d in OFFSETS}
    zero = (0, 0, 0)
    k = (2, -1, 0)
    known[zero].extend(
        aset(s)
        for s in (
            "1<=q<=z and z-q<x and z-q<y and z-q<u",
            "q=0 and x=0 and y=0 and u=z and z>=1",
            "q=0 and x=z and u=z and 1<=y<=z",
            "q=0 and u=z and 1<=x<=z and x+y=2*z",
        )
    )
    known[k].append(aset("q=1 and z=0 and x>=0 and y>=1 and u>=1"))
    for phases in R:
        for h, s in phases:
            assert offset(s) == (0, 0, 0)
            a, b = coords(h), coords(s)
            j = b.index(1)
            t = VARS[j]
            cond = [f"{t}>={a[j]}"] + [
                f"{k}={ii - jj * a[j]}+{jj}*{t}" for k, ii, jj in zip(VARS, a, b)
            ]
            known[offset(h)].append(aset(" and ".join(cond)))
    for orbit in P:
        for h in orbit:
            known[offset(h)].append(
                aset(" and ".join(f"{k}={v}" for k, v in zip(VARS, coords(h))))
            )
    return {d: union(ss) for d, ss in known.items()}


def check(edges, known):
    for d, row in edges.items():
        h = fields(d)
        rep = union(
            aset(" and ".join(expr(v) + "=0" for j, v in enumerate(h) if j != i))
            for i in range(8)
        )
        expected = domain(d).subtract(rep)
        seen = aset("1=0")
        for e, g in row.items():
            assert seen.intersect(g.domain()).is_empty() and g.is_single_valued()
            seen = seen.union(g.domain())
            assert g.range().is_subset(domain(e))
            diff = g.intersect_domain(known[d]).range().subtract(known[e])
            assert diff.is_empty(), (d, e, str(diff.sample_point()))
        assert seen.is_equal(expected) and known[d].is_subset(expected)
    print(
        "Every non-repdigit has its unique valid successor. Catalogue is forward invariant.",
        flush=True,
    )


def stored_layers():
    data = json.loads(gzip.decompress((LOCAL / "OctalRegions.json.gz").read_bytes()))
    space = I.Space.create_from_names(CTX, params=["w"], set=VARS)

    def cell(rows):
        b = I.BasicSet.universe(space)
        for c, w, *coeffs in rows:
            vals = {name: a for name, a in zip(VARS, coeffs) if a}
            if c:
                vals[1] = c
            if w:
                vals["w"] = w
            b = b.add_constraint(I.Constraint.ineq_from_names(space, vals))
        return I.Set.from_basic_set(b)

    return [
        {d: union(cell(rows) for rows in table) for d, table in zip(OFFSETS, layer)}
        for layer in data
    ]


def width_reduction_defects(edges, known):
    # A failing row is an invalid smaller state, a smaller listed state, or
    # a noncommuting legal transition after removing one of each nonzero digit.
    down = I.Map.read_from_str(CTX, "{[q,x,y,u,z]->[q,x-1,y-1,u-1,z-1]}")
    legal = I.Map.read_from_str(CTX, "{[q,x,y,u,z]->[r,a,b,c,s]:q<=1 or r=q}")
    bad = {}
    for d, row in edges.items():
        p = domain(d).subtract(down.intersect_range(domain(d)).domain())
        p = p.union(down.intersect_range(known[d]).domain())
        for e, g in row.items():
            restricted = g.intersect(legal)
            translated = down.apply_range(g).apply_range(down.reverse())
            p = p.union(restricted.subtract(translated).domain())
            row[e] = restricted.coalesce()
        bad[d] = p.coalesce()
    return bad


def main():
    edges = {d: build(d) for d in OFFSETS}
    known = catalogs()
    print(
        "Checking",
        sum(g.n_basic_map() for row in edges.values() for g in row.values()),
        "integer transition pieces.",
        flush=True,
    )
    check(edges, known)
    defective = width_reduction_defects(edges, known)
    floor = I.Set.read_from_str(CTX, "[w]->{[q,x,y,u,z]:z>=w}")
    seed = I.Set.read_from_str(CTX, "[w]->{[q,x,y,u,z]:z=w}")
    bad = {d: domain(d).subtract(known[d]).coalesce() for d in OFFSETS}
    keep = {d: s.intersect(floor).coalesce() for d, s in bad.items()}
    states = {d: p.intersect(seed).coalesce() for d, p in bad.items()}
    stored = stored_layers()

    def relax(s):
        # Dropping local divisions enlarges the set and leaves ordinary half-spaces.
        return union(I.Set.from_basic_set(b.remove_divs()) for b in s.get_basic_sets())

    cover = None
    for k in range(20):
        pieces = sum(p.n_basic_set() for p in states.values())
        print("Region", k, "pieces", pieces, flush=True)
        if k < 19:
            assert all(p.is_equal(stored[k][d]) for d, p in states.items())
        if k == 15:
            cover = states.copy()
        if 15 <= k <= 18:
            assert all(p.intersect(defective[d]).is_empty() for d, p in states.items())
        if k == 19:
            assert all(p.is_subset(cover[d]) for d, p in states.items())
            break
        to = {d: [] for d in OFFSETS}
        for d, row in edges.items():
            for e, g in row.items():
                to[e].append(states[d].apply(g))
        states = {
            d: relax(union(v).intersect(keep[d]).coalesce()) for d, v in to.items()
        }
    print(
        "Region 19 is contained in region 15. Every state in regions 15 to 18 admits the width reduction."
    )


if __name__ == "__main__":
    main()
