#!/usr/bin/env python3
"""Independent digit and integer checks for bases with maximum digit 3 times a power of two."""
from itertools import combinations, product
from math import gcd


def successor(h):
    base = len(h)
    ordered = [j for j, count in enumerate(h) for _ in range(count)]
    up = down = 0
    for low, high in zip(ordered, reversed(ordered)):
        up = up * base + low
        down = down * base + high
    return down - up


def digits(n, base):
    h = [0] * base
    while n:
        n, j = divmod(n, base)
        h[j] += 1
    return tuple(h)


def profile(base, s, c, u):
    a = (base - 1) // 3
    return (s, *(c + u if j in (a, 2*a) else 2*c for j in range(1, base-1)), s+c)


def test_all():
    checked = actual = 0
    for base, limit in ((7, 29), (13, 25), (25, 30), (49, 54)):
        for w in range(base+1, limit+1):
            for s in range(1, (w-base+1)//2 + 1):
                for c in range(1, w-2*s-(base-2)+1):
                    interior = w-2*s-c
                    for cuts in combinations(range(1, interior), base-3):
                        edges = (0, *cuts, interior)
                        h = (s, *(b-a for a, b in zip(edges, edges[1:])), s+c)
                        u = h[(base-1)//3] - c
                        fits = u >= 0 and h == profile(base, s, c, u)
                        n = successor(h)
                        result = digits(n, base) == h
                        assert result == fits, (base, h)
                        if result:
                            assert successor(digits(n, base)) == n
                            actual += 1
                        checked += 1
    return checked, actual


def test_rows():
    rows = 0
    for m in range(2, 9):
        for vector in product(range(1, 5), repeat=m):
            a, c = vector[:-1], vector[-1]
            word = [j for j, count in enumerate(a, 1) for _ in range(count)]
            sums = [x+y for x, y in zip(word+[m]*c, [0]*c+word, strict=True)]
            ns = [0]*(2*m+1)
            for j in sums:
                ns[j] += 1
            for t in range(1, m-1):
                h = min(a[t-1], c)+min(a[t], c)
                k = ns[2*t+1]
                assert (k == h-c) if h >= c else (k <= c-h)
                assert (k == c) == (min(a[t-1], a[t]) >= c)
            hist = (1, *a, 2*c, *reversed(a), c+1)
            folded = (1, *(ns[j]+ns[2*m-j] for j in range(1, 2*m)), c+1)
            assert digits(successor(hist), len(hist)) == folded
            if hist == folded and m >= 3:
                assert (min(a) >= c) == all(hist[j] == 2*c for j in range(3, 2*m-2, 2))
            rows += 1
    below = (1, 3, 2, 3, 1, 4, 1, 3, 2, 3, 3)
    assert digits(successor(below), 11) == below and min(below[1:-1]) < 2
    assert any(below[j] != 4 for j in (3, 5, 7))
    return rows


def parameters(base, w):
    d = 2*(base-1)-3
    for c in range(1, (w-2)//d+1):
        twice_u = w-2-d*c
        if twice_u % 2 == 0 and gcd(c, twice_u//2) == 1:
            yield c, twice_u//2


def test_parameters():
    checked = widths = 0
    for r in range(1, 8):
        top = 3*2**r
        base = top+1
        for s, c, u in product(range(1, 4), range(1, 5), range(7)):
            h = profile(base, s, c, u)
            result = digits(successor(h), base)
            assert result == h and sum(result) == 2*s+(2*top-3)*c+2*u
            assert (s == 1 and gcd(c, *h[1:-1]) == 1) == (s == 1 and gcd(c, u) == 1)
            checked += 1
        for w in range(1, 1001):
            progressions = ((2*top-1, 2), (4*top-2, 4), (8*top-8, 4))
            memberships = sum(w >= first and (w-first) % step == 0 for first, step in progressions)
            assert memberships <= 1 and bool(list(parameters(base, w))) == bool(memberships)
            widths += 1
    solutions = list(parameters(13, 67))
    assert solutions == [(1, 22), (3, 1)]
    points = [successor(profile(13, 1, c, u)) for c, u in solutions]
    assert len(set(points)) == 2 and all(sum(digits(n, 13)) == 67 for n in points)
    assert min(w for w in range(1, 101) if w % 4 == 2 and list(parameters(13, w))) == 46
    assert min(w for w in range(1, 101) if w % 4 == 0 and list(parameters(13, w))) == 88
    return checked, widths


if __name__ == "__main__":
    count, found = test_all()
    rows = test_rows()
    samples, widths = test_parameters()
    print(f"Checked every regular histogram through widths 29, 25, 30 and 54 in bases 7, 13, 25 and 49: {count:,} histograms and {found} fixed integers.")
    print(f"Checked the odd-count bounds and folded subtraction on {rows:,} independent row vectors.")
    print(f"Verified {samples:,} fixed integers and {widths:,} primitive-width decisions in seven bases, including both primitive integers of width 67 in base 13.")
