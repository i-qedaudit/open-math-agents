#!/usr/bin/env python3
"""Independent integer and digit-count checks for regular Kaprekar fixed points."""
from itertools import combinations, product
from math import gcd


def sorted_value(digits, base):
    value = 0
    for digit in digits:
        value = base*value + digit
    return value


def successor(h):
    base = len(h)
    ordered = [d for d, copies in enumerate(h) for _ in range(copies)]
    return sorted_value(reversed(ordered), base) - sorted_value(ordered, base)


def histogram(n, base):
    counts = [0]*base
    while n:
        n, digit = divmod(n, base)
        counts[digit] += 1
    return tuple(counts)


def fixed(h):
    value = successor(h)
    output = histogram(value, len(h))
    if output == h:
        assert successor(output) == value
        return True
    return False


def verify_counts(h):
    maximum = len(h)-1
    power = maximum & -maximum
    odd = maximum//power
    c = h[-1]-h[0]
    for j in range(1, maximum):
        if j % power:
            assert h[j] <= 2*c, (h, j)
        if j % odd == 0:
            assert h[j] == 2*c, (h, j)


def small_histograms():
    checked = actual = dyadic = 0
    limits = ((3, 36), (5, 26), (7, 23), (9, 23), (11, 21), (13, 20), (17, 21), (33, 36))
    for base, limit in limits:
        for width in range(base+1, limit+1):
            for cuts in combinations(range(1, width), base-1):
                s = cuts[0]
                c = width-cuts[-1]-s
                if c <= 0:
                    continue
                edges = (0,)+cuts+(width,)
                h = tuple(right-left for left, right in zip(edges, edges[1:]))
                checked += 1
                is_fixed = fixed(h)
                if (base-1) & (base-2) == 0:
                    dyadic += 1
                    assert is_fixed == all(k == 2*c for k in h[1:-1]), h
                if is_fixed:
                    actual += 1
                    verify_counts(h)
    return checked, actual, dyadic


def paired_rows():
    tested = 0
    for m in range(2, 9):
        for vector in product(range(1, 5), repeat=m):
            a, c = vector[:-1], vector[-1]
            u = [j for j, k in enumerate(a, 1) for _ in range(k)]
            sums = [x+y for x, y in zip(u+[m]*c, [0]*c+u, strict=True)]
            frequency = [0]*(2*m+1)
            for j in sums:
                frequency[j] += 1
            assert all(frequency[j] <= c for j in range(1, 2*m, 2))
            for i, k in enumerate(a, 1):
                if k >= c:
                    assert frequency[2*i] == k-c
                else:
                    assert frequency[2*i] <= c-k
            s = 2
            h = (s, *a, 2*c, *reversed(a), s+c)
            actual = histogram(successor(h), len(h))
            predicted = (s, *(frequency[j]+frequency[2*m-j] for j in range(1, 2*m)), s+c)
            assert actual == predicted
            if actual == h:
                verify_counts(h)
            tested += 1
    return tested


def families():
    pure = mixed = 0
    for r in range(1, 9):
        maximum = 2**r
        for s, c in product(range(1, 5), range(1, 6)):
            h = (s, *((2*c,)*(maximum-1)), s+c)
            assert fixed(h) and sum(h) == 2*s+(2*maximum-1)*c
            assert (s == 1 and gcd(c, *h[1:-1]) == 1) == (s == c == 1)
            pure += 1
    for base in range(3, 66, 2):
        top = base-1
        power = top & -top
        if power == top:
            continue
        values = set()
        for u in range(6):
            h = (1, *(1+u if j % power == 0 else 2 for j in range(1, top)), 2)
            assert fixed(h) and gcd(h[-1]-h[0], *h[1:-1]) == 1
            verify_counts(h)
            values.add(successor(h))
            mixed += 1
        assert len(values) == 6
    for a in ((3, 2, 3, 1), (4, 3, 4, 1, 4, 3, 3, 2, 3)):
        h = (1, *a, 4, *reversed(a), 3)
        assert fixed(h) and min(h[1:-1]) < 2
        verify_counts(h)
    return pure, mixed


if __name__ == '__main__':
    checked, actual, dyadic = small_histograms()
    rows = paired_rows()
    pure, mixed = families()
    print(f"Checked {checked:,} unrestricted regular histograms in eight bases. Found {actual:,} fixed histograms. The full classification agreed on all {dyadic:,} dyadic cases.")
    print(f"Verified both digit-row bounds and the ordinary subtraction output on {rows:,} additional multiplicity vectors.")
    print(f"Verified {pure} parameter pairs across eight dyadic bases, {mixed} primitive proper points in the other tested odd bases, and fixed examples below the earlier multiplicity bound in bases 11 and 21.")
