#!/usr/bin/env python3
"""Independent finite checks with ordinary sorted subtraction in base 21."""
from collections import Counter
from itertools import combinations, product
from math import gcd

DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def successor(hist):
    base = len(hist)
    ascending = "".join(d*k for d, k in zip(DIGITS[:base], hist, strict=True))
    return int(ascending[::-1], base) - int(ascending, base)


def histogram(n, base):
    digits = [0]*base
    while n:
        n, j = divmod(n, base)
        digits[j] += 1
    return tuple(digits)


def family(s, c, e):
    p = max(c-e, 0)
    a = (2*c, 2*c-p, 2*c, e, 2*c, 2*c-p, 2*c-p, e+p, 2*c-p)
    return (s, *a, 2*c, *reversed(a), s+c)


def source_condition(h):
    total = sum(h)
    prefixes = [0]
    for k in h:
        prefixes.append(prefixes[-1] + k)
    # A prefix through i and a suffix from t are disjoint precisely for i < t.
    return all(prefixes[i+1] != total-prefixes[t]
               for i in range(20) for t in range(i+1, 21))


def check_candidate(h):
    s, c, e = h[0], h[-1]-h[0], h[4]
    n = successor(h)
    observed = histogram(n, 21)
    fixed = observed == h
    assert fixed == (h == family(s, c, e)), h
    if fixed:
        assert successor(observed) == n
        assert source_condition(h) == (e > c)
    return fixed


def unrestricted():
    checked = fixed = 0
    # All 21 counts are positive, the endpoints are s, s+c, and the
    # other nineteen counts are arbitrary positive compositions.
    for width in range(22, 30):
        for s in range(1, (width-20)//2 + 1):
            for c in range(1, width-2*s-18):
                inside = width-2*s-c
                for cuts in combinations(range(1, inside), 18):
                    edges = (0, *cuts, inside)
                    h = (s, *(b-a for a, b in zip(edges, edges[1:])), s+c)
                    fixed += check_candidate(h)
                    checked += 1
    return checked, fixed


def symmetric_box():
    checked = fixed = short = 0
    for a in product(range(1, 5), repeat=9):
        for c in range(1, 4):
            h = (1, *a, 2*c, *reversed(a), 1+c)
            if check_candidate(h):
                fixed += 1
                short += a[3] < c
            checked += 1
    assert short > 0
    return checked, fixed, short


def row_levels():
    checked = 0
    for m in range(2, 10):
        for vector in product(range(1, 5), repeat=m):
            a, c = vector[:-1], vector[-1]
            pad = (c, *a, c)
            if any(x+y < c for x, y in zip(pad, pad[1:])):
                continue
            word = [j for j, k in enumerate(a, 1) for _ in range(k)]
            sums = Counter(x+y for x, y in zip(word+[m]*c, [0]*c+word, strict=True))
            for j in range(1, 2*m):
                i = j//2
                level = (min(c, pad[i])+min(c, pad[i+1])-c if j%2
                         else abs(pad[i]-c))
                assert sums[j] == level, (m, vector, j)
            checked += 1
    return checked


def widths(limit):
    multiplicities = Counter()
    primitive = {}
    for c in range(1, limit//25+1):
        for e in range(1, limit//4+1):
            h = family(1, c, e)
            w = sum(h)
            if w > limit:
                continue
            assert w == 2+31*c+4*e-6*max(c-e, 0)
            assert source_condition(h) == (e > c)
            assert gcd(c, *h[1:-1]) == gcd(c, e)
            for size in range(w, limit+1, 2):
                multiplicities[size] += 1
            if gcd(c, e) == 1:
                primitive.setdefault(w, h)

    coefficients = [1]+[0]*limit
    for stride in (2, 35, 4, 25):
        for w in range(stride, limit+1):
            coefficients[w] += coefficients[w-stride]
    for w in range(limit+1):
        gf = (coefficients[w-37] if w >= 37 else 0)-(coefficients[w-66] if w >= 66 else 0)
        assert gf == multiplicities[w]
        assert (multiplicities[w] > 0) == (w >= 37 if w%2 else w >= 62)
    gaps = [w for w in range(1, limit+1) if w not in primitive]
    assert len(gaps) == 142 and max(gaps) == 488
    for w, h in primitive.items():
        assert sum(h) == w and check_candidate(h)
    return len(primitive), len(gaps), max(gaps)


if __name__ == "__main__":
    n, f = unrestricted()
    print(f"Checked all {n:,} regular base-21 histograms through width 29, finding {f} fixed integers.")
    n, f, short = symmetric_box()
    print(f"Checked {n:,} symmetric histograms with unit outer frame and central count 2c, finding "
          f"{f} fixed integers including {short} with fewer fours than c.")
    print(f"Checked all row levels on {row_levels():,} covered vectors in eight odd bases.")
    n, g, last = widths(1600)
    print(f"All coefficients through width 1,600 agreed. Ordinary subtraction verified primitive "
          f"witnesses at {n:,} widths, with {g} positive gaps and last gap {last}.")
