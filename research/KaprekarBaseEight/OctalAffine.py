"""Affine rows, the catalogue and an independent exterior-run description of a subtraction."""

from OctalModel import OFFSETS, standard, coords, offset
from math import gcd

N = 7
BASE = tuple(tuple(int(i == j) for i in range(N)) for j in range(N))
ONE, W, Q, X, Y, U, Z = BASE
VARS = (Q, X, Y, U, Z)
ZERO = (0,) * N


def cn(k):
    return (k, 0, 0, 0, 0, 0, 0)


def add(a, b):
    return tuple(i + j for i, j in zip(a, b))


def neg(a):
    return tuple(-i for i in a)


def sub(a, b):
    return tuple(i - j for i, j in zip(a, b))


def shift(a, k):
    return (a[0] + k, *a[1:])


def mul(k, a):
    return tuple(k * i for i in a)


def flip(a):
    return shift(neg(a), -1)


def eq(a, b=ZERO):
    f = sub(a, b)
    return (f, neg(f))


def norm(f):
    g = gcd(*f[1:])
    if not g:
        return cn(0 if f[0] >= 0 else -1)
    return tuple(c // g for c in f)


def val(a, x):
    return a[0] + sum(i * j for i, j in zip(a[1:], x))


def total(seq):
    a = ZERO
    for b in seq:
        a = add(a, b)
    return a


def hist(d, p):
    q, x, y, u, z = p
    return q, x, y, u, shift(u, d[2]), shift(y, d[1]), shift(x, d[0]), z


DOWN = (Q, shift(X, -1), shift(Y, -1), shift(U, -1), shift(Z, -1))


def subst(f, out):
    return tuple(
        sum(i * a[j] for i, a in zip(f, (ONE, W, *out)) if i) for j in range(N)
    )


def true_at(group, p):
    return all(val(f, p) >= 0 for f in group)


def standardize(rows):
    return tuple(dict.fromkeys(f for row in rows if any(f := norm(tuple(row)))))


def catalogue():
    """Each item is its guard, successor mode and affine output coordinates."""
    ret = {d: [] for d in OFFSETS}
    sym = (0, 0, 0)
    nonsym = (2, -1, 0)

    def put(d, guards, e, out):
        ret[d].append((standardize(guards), e, tuple(out)))

    put(
        sym,
        (shift(Q, -1), sub(Z, Q), *[shift(add(sub(a, Z), Q), -1) for a in (X, Y, U)]),
        sym,
        (Q, U, X, Y, Z),
    )
    put(sym, (*eq(Q), *eq(X), *eq(Y), *eq(U, Z), shift(Z, -1)), sym, VARS)
    put(sym, (*eq(Q), *eq(X, Z), *eq(U, Z), shift(Y, -1), sub(Z, Y)), sym, VARS)
    put(
        sym,
        (*eq(Q), *eq(U, Z), shift(X, -1), sub(Z, X), *eq(add(X, Y), mul(2, Z))),
        sym,
        VARS,
    )
    put(
        nonsym,
        (*eq(Q, ONE), *eq(Z), X, shift(Y, -1), shift(U, -1)),
        nonsym,
        (ONE, shift(U, -1), shift(X, 1), Y, ZERO),
    )
    rays, points = standard()
    for ray in rays:
        for i, (h, sl) in enumerate(ray):
            base, slope = coords(h), coords(sl)
            j = slope.index(1)
            parameter = shift(VARS[j], -base[j])
            guard = [parameter]
            for f, b, a in zip(VARS, base, slope):
                guard.extend(eq(f, shift(mul(a, parameter), b)))
            hh, ss = ray[(i + 1) % len(ray)]
            dest = [shift(mul(a, parameter), b) for b, a in zip(coords(hh), coords(ss))]
            put(offset(h), guard, offset(hh), dest)
    for orbit in points:
        for i, h in enumerate(orbit):
            g = orbit[(i + 1) % len(orbit)]
            put(
                offset(h),
                [v for a, b in zip(VARS, coords(h)) for v in eq(a, cn(b))],
                offset(g),
                [cn(b) for b in coords(g)],
            )
    return ret


def branch(d, frame=VARS):
    h = hist(d, frame)
    width = total(h)

    def pair(i, j, l, r, m):
        if i == j:

            def low(k):
                if k == 7:
                    return ("none",)

                def high(b):
                    if k == b:
                        return emit(k + 1, k + 1)
                    return (
                        "if",
                        shift(m[b], -1),
                        lambda: emit(k + 1, b + 1),
                        lambda: high(b - 1),
                    )

                return ("if", shift(m[k], -1), lambda: high(6), lambda: low(k + 1))

            def emit(b, a):
                c = [0] * 8
                for j, k in ((b, -1), (b - 1, 1), (7 - a, -1), (8 - a, 1)):
                    c[j] += k
                s = [m[6]] + [add(m[k - 1], m[6 - k]) for k in (1, 2, 3)]
                z = add(s[0], sub(width, mul(2, total(m))))
                return (
                    "out",
                    offset(c),
                    tuple(shift(k, t) for k, t in zip((*s, z), coords(c))),
                )

            return low(0)
        f = sub(r, l)

        def advance(yes):
            m2 = list(m)
            m2[j - i - 1] = add(m2[j - i - 1], l if yes else r)
            if yes:
                return pair(i + 1, j, h[i + 1], f, m2)
            return pair(i, j - 1, neg(f), h[j - 1], m2)

        return ("if", f, lambda: advance(True), lambda: advance(False))

    return pair(0, 7, h[0], h[7], (ZERO,) * 7)
