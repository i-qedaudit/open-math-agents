#!/usr/bin/env python3
"""Verify the two base-eleven families by independent ordinary integer subtraction."""
from collections import Counter
from itertools import combinations, product
from math import gcd


def successor(h):
    base = len(h)
    ordered = [j for j, k in enumerate(h) for _ in range(k)]
    hi = lo = 0
    for a, b in zip(ordered, reversed(ordered)):
        lo = lo*base+a
        hi = hi*base+b
    return hi-lo


def histogram(n, base):
    h = [0]*base
    while n:
        n, j = divmod(n, base)
        h[j] += 1
    return tuple(h)


def family(s, c, e):
    x = min(c, e)
    a = (c+x, c+e-x, c+x, e)
    return (s, *a, 2*c, *reversed(a), s+c)


def test_histograms():
    count = fixed = shorter = 0
    for w in range(12, 28):
        for s in range(1, (w-10)//2 + 1):
            for c in range(1, w-2*s-8):
                inside = w-2*s-c
                for cuts in combinations(range(1, inside), 8):
                    edges = (0, *cuts, inside)
                    h = (s, *(b-a for a, b in zip(edges, edges[1:])), s+c)
                    n = successor(h)
                    actual = histogram(n, 11)
                    matches = actual == h
                    assert matches == (h == family(s, c, h[4])), h
                    if matches:
                        assert successor(actual) == n
                        fixed += 1
                        shorter += h[4] < c
                    count += 1
    assert shorter > 0
    return count, fixed, shorter


def test_edges():
    checked = 0
    for m in range(2, 9):
        for vector in product(range(1, 5), repeat=m):
            a, c = vector[:-1], vector[-1]
            word = [j for j, k in enumerate(a, 1) for _ in range(k)]
            sums = [x+y for x, y in zip(word+[m]*c, [0]*c+word, strict=True)]
            assert sums.count(1) == min(c, a[0]) and sums.count(2*m-1) == min(c, a[-1])
            h = (1, *a, 2*c, *reversed(a), 1+c)
            result = histogram(successor(h), 2*m+1)
            if h == result:
                assert h[1] == c+min(c, h[m-1]) and h[1] > c
            checked += 1
    return checked


def test_counts(limit):
    observed = Counter()
    primitive = {}
    for c in range(1, limit//9+1):
        for e in range(1, limit//4+1):
            h = family(1, c, e)
            w = sum(h)
            if w > limit:
                continue
            assert w == 2+9*c+4*e+2*min(c, e)
            for size in range(w, limit+1, 2):
                observed[size] += 1
            if gcd(c, *h[1:-1]) == 1:
                assert gcd(c, e) == 1
                primitive.setdefault(w, (c, e))
            else:
                assert gcd(c, e) > 1
    coeff = [1]+[0]*limit
    for stride in (2, 4, 9, 15):
        for w in range(stride, limit+1):
            coeff[w] += coeff[w-stride]
    for w in range(limit+1):
        gf = (coeff[w-17] if w >= 17 else 0)-(coeff[w-30] if w >= 30 else 0)
        assert gf == observed[w]
        assert (observed[w] > 0) == (w >= 17 if w%2 else w >= 26)
    gaps = [w for w in range(1, limit+1) if w not in primitive]
    expected = [*range(1, 17), 18, 19, 20, 22, 23, 24, 27, 28, 30, 31, 32, 34, 38,
                39, 40, 42, 43, 46, 47, 48, 50, 54, 58, 64, 70, 72, 78, 88, 94, 102, 118, 128]
    assert gaps == expected
    for w, (c, e) in primitive.items():
        h = family(1, c, e)
        actual = histogram(successor(h), 11)
        assert actual == h and sum(actual) == w
    for s, c, e in product(range(1, 5), range(1, 13), range(1, 15)):
        h = family(s, c, e)
        assert histogram(successor(h), 11) == h
        assert (s == 1 and gcd(c, *h[1:-1]) == 1) == (s == 1 and gcd(c, e) == 1)
    sample = int("A99877554320AA987655332111", 11)
    assert histogram(sample, 11) == family(1, 2, 1) and successor(histogram(sample, 11)) == sample
    return len(primitive)


if __name__ == "__main__":
    n, found, shorter = test_histograms()
    rows = test_edges()
    widths = test_counts(1200)
    print(f"Checked every regular base-eleven histogram through width 27: {n:,} histograms, {found} fixed integers and {shorter} with fewer fours than the maximum-digit excess.")
    print(f"Checked both endpoint counts and the fixed-digit identity on {rows:,} additional row vectors across seven odd bases.")
    print(f"All counting coefficients through width 1,200 agreed. Ordinary subtraction verified a primitive proper point at each of the {widths:,} attained widths, with exactly 48 positive widths missing.")
