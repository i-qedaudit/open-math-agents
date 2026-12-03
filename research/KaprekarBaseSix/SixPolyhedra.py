"""Exact all-width cyclic-state elimination for the base-six Kaprekar map."""

import itertools
from functools import lru_cache
from operator import add, sub
import islpy as isl

OFFSETS = ((0, 0), (2, -1), (1, 2), (-1, 3), (1, -3), (-2, 1), (-1, -2))
WORDS = (
    ("05", "41", "23"),
    ("1554", "4042", "4132", "3043", "3552", "3133"),
    ("31533", "35552"),
    ("205544", "525521", "432222"),
    (
        "31104443",
        "43255222",
        "33204323",
        "41055442",
        "54155311",
        "44404112",
        "43313222",
    ),
)
CTX = isl.DEFAULT_CONTEXT
VARS = ("q", "x", "y", "z")
SPACE = isl.Space.create_from_names(CTX, set=VARS)
ALL = isl.BasicSet.universe(SPACE)
ZERO = (0, 0, 0, 0, 0)
Q, X, Y, Z = (tuple(int(i == j) for i in range(5)) for j in range(1, 5))


def plus(a, b):
    return tuple(map(add, a, b))


def minus(a, b):
    return tuple(map(sub, a, b))


def shift(a, n):
    return (a[0] + n, *a[1:])


def scale(a, n):
    return tuple(n * i for i in a)


def total(seq):
    a = ZERO
    for b in seq:
        a = plus(a, b)
    return a


@lru_cache(None)
def constraint(e, eq):
    v = {k: a for k, a in zip(VARS, e[1:]) if a}
    if e[0]:
        v[1] = e[0]
    return (isl.Constraint.eq_from_names if eq else isl.Constraint.ineq_from_names)(
        SPACE, v
    )


def clip(d, f, eq=False):
    if not any(f[1:]):
        return d if (f[0] == 0 if eq else f[0] >= 0) else None
    v = d.add_constraint(constraint(f, eq))
    return None if v.is_empty() else v


def split(d, f):
    pos = clip(d, f)
    neg = clip(d, shift(scale(f, -1), -1))
    return pos, neg


def cuts(dom, prefixes, opposite, lo, hi, current):
    if lo > hi:
        yield dom, current
        return
    a, b = prefixes[lo], opposite[hi]
    yes, no = split(dom, minus(b, a))
    if yes is not None:
        yield from cuts(yes, prefixes, opposite, lo + 1, hi, current + (a,))
    if no is not None:
        yield from cuts(no, prefixes, opposite, lo, hi - 1, current + (b,))


def endpoints(d, m):
    for lo in range(5):
        v, d = split(d, shift(m[lo], -1))
        if v is not None:
            for hi in range(4, lo, -1):
                last, v = split(v, shift(m[hi], -1))
                if last is not None:
                    yield last, lo + 1, hi + 1
                if v is None:
                    break
            if v is not None:
                yield v, lo + 1, lo + 1
        if d is None:
            break


def straight(f):
    # isl accepts an explicit integer coefficient before each variable.
    terms = [str(f[0])]
    for k, v in zip(VARS, f[1:]):
        if v:
            terms.append(str(v) + "*" + k)
    return "(" + "+".join(terms).replace("+-", "-") + ")"


def graph(x):
    return isl.Map.read_from_str(
        CTX, "{[q,x,y,z]->[" + ",".join(map(straight, x)) + "]}"
    )


def make_edges(delta):
    d, e = delta
    h = (Q, X, Y, shift(Y, e), shift(X, d), Z)
    start = ALL
    for f in h:
        start = clip(start, f)
    n = total(h)
    prefix = tuple(itertools.accumulate(h[:-1], plus))
    opposite = tuple(minus(n, f) for f in prefix)
    out = {}
    for dom, ts in cuts(start, prefix, opposite, 0, 4, ()):
        m = tuple(reversed([minus(b, a) for a, b in zip((ZERO,) + ts, ts)]))
        s0, s1, s2 = m[4], plus(m[0], m[3]), plus(m[1], m[2])
        center = minus(n, scale(ts[-1], 2))
        for cell, b, a in endpoints(dom, m):
            changes = [0] * 6
            for i, v in ((b, -1), (b - 1, 1), (5 - a, -1), (6 - a, 1)):
                changes[i] += v
            dest = (changes[4] - changes[1], changes[3] - changes[2])
            assert dest in OFFSETS
            values = (
                shift(s0, changes[0]),
                shift(s1, changes[1]),
                shift(s2, changes[2]),
                shift(plus(s0, center), changes[5]),
            )
            g = graph(values).intersect_domain(cell)
            out[dest] = g if dest not in out else out[dest].union(g)
    return {k: m.coalesce() for k, m in out.items()}


def aset(cond="1=1"):
    return isl.Set.read_from_str(CTX, "{[q,x,y,z]: " + cond + "}")


def union(parts):
    res = aset("1=0")
    for a in parts:
        res = res.union(a)
    return res.coalesce()


def known(delta):
    d, e = delta
    terms = []
    if delta == (0, 0):
        terms.append("q>=1 and q<=z and z-q<x and z-q<y")
        terms.append("q=0 and 0<=x<=y and y=z and z>=1")
    if delta == (2, -1):
        terms.append("q=1 and x>=0 and y>=2 and z=0")
        terms.append("q=1 and x>=1 and y=1 and z=1")
    if delta == (-2, 1):
        terms.append("q=0 and x=2 and y>=1 and z=2")
    for cycle in WORDS:
        for word in cycle:
            q, x, y, c, b, z = [word.count(str(k)) for k in range(6)]
            if (b - x, c - y) == delta:
                terms.append(f"q={q} and x={x} and y={y} and z={z}")
    return union(aset(c) for c in terms)


def domain(delta):
    d, e = delta
    return aset(f"q>=0 and x>={max(0, -d)} and y>={max(0, -e)} and z>=0")


def nonrepdigit(delta):
    d, e = delta
    counts = (Q, X, Y, shift(Y, e), shift(X, d), Z)
    repdigits = union(
        aset(" and ".join(straight(r) + "=0" for j, r in enumerate(counts) if j != i))
        for i in range(6)
    )
    return domain(delta).subtract(repdigits)


def check_drift(edges):
    def phase(q, x, y, z):
        coords = ",".join((q, x, y, z))
        return isl.Map.read_from_str(CTX, "{[x,y]->[" + coords + "]: x>=1 and y>=x+6}")

    path = [
        ((0, 0), phase("1", "x", "y", "y")),
        ((0, 0), phase("1", "x+1", "y-1", "y")),
        ((-2, 1), phase("0", "x+3", "y-2", "y")),
        ((0, 0), phase("0", "x+3", "y-2", "y-1")),
        ((2, -1), phase("1", "x+2", "y-1", "y-3")),
        ((0, 0), phase("1", "x+3", "y-2", "y-2")),
    ]
    for (d, g), (e, h) in zip(path, path[1:]):
        assert g.apply_range(edges[d][e]).is_equal(h)
    print("Verified the five-step family used in the lower bound on convergence time.")


def solve():
    edges = {delta: make_edges(delta) for delta in OFFSETS}
    check_drift(edges)
    pieces = sum(v.n_basic_map() for row in edges.values() for v in row.values())
    print("Transition pieces:", pieces)
    assert pieces == 592
    catalogue = {delta: known(delta) for delta in OFFSETS}
    legal = isl.Map.read_from_str(CTX, "{[q,x,y,z]->[r,a,b,c]: q<=1 or r=q}")
    floor = isl.Set.read_from_str(CTX, "[w]->{[q,x,y,z]:z>=w}")
    minimal = isl.Set.read_from_str(CTX, "[w]->{[q,x,y,z]:z=w}")
    bad = {
        delta: domain(delta).subtract(catalogue[delta]).intersect(floor).coalesce()
        for delta in OFFSETS
    }
    for delta, row in edges.items():
        covered = aset("1=0")
        for dest, g in row.items():
            assert g.is_single_valued()
            assert covered.intersect(g.domain()).is_empty()
            covered = covered.union(g.domain())
            assert g.range().is_subset(domain(dest))
            assert (
                g.intersect_domain(catalogue[delta]).range().is_subset(catalogue[dest])
            )
            row[dest] = g.intersect(legal).coalesce()
        assert covered.is_equal(nonrepdigit(delta))
    forward = {d: r.intersect(minimal).coalesce() for d, r in bad.items()}
    backward = dict(bad)
    counts = []
    for depth in range(14):
        nf = sum(s.n_basic_set() for s in forward.values())
        anchored = [s.intersect(minimal) for s in backward.values()]
        nb = sum(s.n_basic_set() for s in anchored)
        print(
            f"Depth {depth:2d}  forward pieces {nf:3d}  backward minimum pieces {nb:3d}",
            flush=True,
        )
        assert all(s.is_empty() for s in forward.values()) == (depth == 13)
        assert all(s.is_empty() for s in anchored) == (depth == 13)
        counts.append(nf)
        if depth == 13:
            break
        candidates = {d: [] for d in OFFSETS}
        for d, row in edges.items():
            for dest, g in row.items():
                candidates[dest].append(forward[d].apply(g))
        forward = {
            d: union(v).intersect(bad[d]).coalesce() for d, v in candidates.items()
        }
        backward = {
            d: union(
                [g.intersect_range(backward[dest]).domain() for dest, g in row.items()]
            )
            .intersect(bad[d])
            .coalesce()
            for d, row in edges.items()
        }
    assert counts == [48, 97, 80, 66, 49, 38, 31, 24, 19, 12, 9, 4, 2, 0]
    print("Both unbounded calculations first empty at depth 13.")


if __name__ == "__main__":
    solve()
