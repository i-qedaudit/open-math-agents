#!/usr/bin/env python3
"""Check the cumulative inequality by ordinary integer subtraction and direct prefix/suffix sums."""
from collections import Counter
from itertools import combinations, product
from math import gcd

ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
CENSUS = {3: 42, 5: 36, 7: 28, 9: 25, 11: 26, 13: 22, 15: 22, 17: 23, 19: 24, 21: 25}


def subtraction(hist):
    b = len(hist)
    if b <= len(ALPHABET):
        word = "".join(ch*k for ch, k in zip(ALPHABET[:b], hist, strict=True))
        return int(word[::-1], b) - int(word, b)
    asc = desc = 0
    for j in range(b):
        k, label = hist[j], b-1-j
        scale = b**k
        asc = asc*scale+j*((scale-1)//(b-1))
        scale = b**hist[label]
        desc = desc*scale+label*((scale-1)//(b-1))
    return desc-asc


def histogram(n, b):
    counts = [0]*b
    while n:
        n, j = divmod(n, b)
        counts[j] += 1
    return tuple(counts)


def tied_pairs(h):
    # Direct suffix sums, all distinct because every multiplicity is positive.
    suffix = {}
    total = 0
    for u in reversed(range(len(h))):
        total += h[u]
        suffix[total] = u
    pairs = []
    total = 0
    for i, k in enumerate(h):
        total += k
        u = suffix.get(total)
        if u is not None and i < u:
            pairs.append((i, u))
    return pairs


def by_intervals(h):
    B = len(h)-1
    c = h[-1]-h[0]
    pairs = []
    for first in range(1, B//2):
        total = 0
        for end in range(first, B//2):
            total += h[end]
            if total >= c:
                if total == c:
                    pairs.append((end, B-first+1))
                break
    return sorted(pairs)


def factors(B):
    a = B & -B
    return a, B//a


def orbits(t):
    unused = set(range(1, t))
    sets = []
    while unused:
        todo = [min(unused)]
        orbit = set()
        while todo:
            j = todo.pop()
            if j in orbit:
                continue
            orbit.add(j)
            todo.extend(((-j) % t, (2*j) % t))
        unused -= orbit
        sets.append(tuple(sorted(orbit)))
    return sets


def chamber(a, t, s, c, groups, weights):
    B = a*t
    h = [s]+[2*c]*(B-1)+[s+c]
    for group, k in zip(groups, weights, strict=True):
        for u in group:
            h[a*u] = c+k
    return tuple(h)


def parameter_weights(groups, limit):
    if not groups:
        yield ()
        return
    size = len(groups[0])
    for k in range(limit//size+1):
        for tail in parameter_weights(groups[1:], limit-k*size):
            yield (k, *tail)


def candidate_histograms(b, upper):
    for w in range(b+1, upper+1):
        for s in range(1, (w-b+1)//2+1):
            for c in range(1, w-2*s-b+3):
                mass = w-2*s-c
                for cuts in combinations(range(1, mass), b-3):
                    edges = (0, *cuts, mass)
                    yield (s, *(v-u for u, v in zip(edges, edges[1:])), s+c)


def census():
    total = fixed = failures = short = 0
    for b, upper in CENSUS.items():
        B = b-1
        a, t = factors(B)
        groups = orbits(t)
        found = set()
        for h in candidate_histograms(b, upper):
            total += 1
            n = subtraction(h)
            if histogram(n, b) != h:
                continue
            fixed += 1
            s, c = h[0], h[-1]-h[0]
            pairs = tied_pairs(h)
            failures += bool(pairs)
            assert h[1:-1] == h[-2:0:-1] and h[B//2] == 2*c
            assert pairs == by_intervals(h)
            if t == 1:
                assert not pairs
            if t == 5:
                assert all(h[i] >= c for i in range(1, B, 2))
                assert bool(pairs) == any(h[i] == c for i in range(1, B//2))
            if min(h[1:-1]) < c:
                short += 1
                continue
            found.add(h)
            weights = [h[a*g[0]]-c for g in groups]
            assert h == chamber(a, t, s, c, groups, weights)
            expected = [(a*u, B-a*u+1) for u in range(1, (t-1)//2+1) if h[a*u] == c]
            assert pairs == expected
        predicted = set()
        for s in range(1, upper//2+1):
            for c in range(1, upper//(2*B-t)+1):
                budget = upper-2*s-c*(2*B-t)
                if budget < 0:
                    continue
                for weights in parameter_weights(groups, budget):
                    predicted.add(chamber(a, t, s, c, groups, weights))
        assert predicted == found
    assert failures and short
    return total, fixed, failures, short


def test_profiles():
    seen = set()
    tied = 0
    for a, t in product((2, 4, 8, 16), (1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 25)):
        B = a*t
        groups = orbits(t)
        cases = {tuple([k]*len(groups)) for k in (0, 1, 3)}
        cases.update(tuple((j+phase)%3 for j in range(len(groups))) for phase in range(3))
        for s, c in ((1, 1), (2, 1), (1, 2), (3, 4)):
            for weights in cases:
                h = chamber(a, t, s, c, groups, weights)
                up = chamber(a, t, s, c, groups, [k+1 for k in weights])
                predicted = [(a*u, B-a*u+1) for u in range(1, (t-1)//2+1) if h[a*u] == c]
                assert sum(h) == 2*s+c*(2*B-t)+sum(len(g)*k for g, k in zip(groups, weights, strict=True))
                assert tied_pairs(h) == by_intervals(h) == predicted
                assert len(predicted) == sum(len(g)//2 for g, k in zip(groups, weights, strict=True) if k == 0)
                assert sum(up) == sum(h)+t-1 and not tied_pairs(up)
                for hist in (h, up):
                    if hist in seen:
                        continue
                    assert histogram(subtraction(hist), B+1) == hist
                    seen.add(hist)
                    tied += len(tied_pairs(hist))
    return len(seen), tied


def product_coefficients():
    checked = 0
    bound = 40
    for t in (1, 3, 5, 7, 9, 15, 21, 25, 31, 45, 63):
        groups = orbits(t)
        counts = Counter({(0, 0): 1})
        for g in groups:
            size = len(g)
            new = Counter()
            for (mass, ties), count in counts.items():
                new[mass, ties+size//2] += count
                for extra in range(size, bound-mass+1, size):
                    new[mass+extra, ties] += count
            counts = new
        observed = Counter()
        for weights in parameter_weights(groups, bound):
            h = chamber(2, t, 1, 1, groups, weights)
            observed[sum(h)-(2+3*t), len(tied_pairs(h))] += 1
        assert observed == counts
        for mass in range(bound+1):
            total = sum(count for (m, _), count in observed.items() if m == mass-(t-1))
            assert counts[mass, 0] == total
        checked += 1
    return checked



def base27_lower(c, p, q):
    return (2*c, c+q-p, 2*c, c-p, 2*c, c+q, 2*c-p, c-q, 2*c-p-q, c+q, 2*c-q, c+q-p)


def reflect27(s, c, lower):
    return (s, *lower, 2*c, *reversed(lower), s+c)


def region_search():
    # Odd-digit equations determine the six odd counts once the deficits are chosen.
    # Vary four even counts independently, including inconsistent fold equations.
    candidates = 0
    found = set()
    for c in range(2, 6):
        for p, q in product(range(1, c), repeat=2):
            odds = (2*c, 2*c, 2*c, 2*c-p, 2*c-p-q, 2*c-q)
            if min(odds) < c:
                continue
            expected = base27_lower(c, p, q)
            for k2, k6, k10, k12 in product(range(c, 2*c+1), repeat=4):
                lower = [0]*12
                lower[::2] = odds
                lower[1::2] = (k2, c-p, k6, c-q, k10, k12)
                h = reflect27(1, c, lower)
                n = subtraction(h)
                candidates += 1
                fixed = histogram(n, 27) == h
                assert fixed == (p <= q and tuple(lower) == expected)
                if fixed:
                    assert (c, p, q) not in found
                    found.add((c, p, q))
                    pairs = tied_pairs(h)
                    assert pairs == by_intervals(h)
                    assert (not pairs) == (p < q and p+q < c)
    assert found == {(c, p, q) for c in range(2, 6)
                     for p in range(1, c) for q in range(p, c-p+1)}
    return candidates, len(found)


def region_widths(limit):
    counts, passing = Counter(), Counter()
    minima = []
    # The width is at least 2+35c since q >= p and 2p <= c.
    for c in range(2, (limit-2)//35+1):
        for p in range(1, c):
            for q in range(p, c-p+1):
                lower = base27_lower(c, p, q)
                unit = reflect27(1, c, lower)
                w = sum(unit)
                if w > limit:
                    continue
                assert w == 2+39*c+2*q-10*p
                assert gcd(c, *unit[1:-1]) == gcd(c, p, q)
                for s in range(1, (limit-w)//2+2):
                    h = reflect27(s, c, lower)
                    n = subtraction(h)
                    assert histogram(n, 27) == h
                    w_s = sum(h)
                    counts[w_s] += 1
                    if not tied_pairs(h):
                        passing[w_s] += 1
                        if w_s == 152:
                            minima.append((s, c, p, q))
    product_counts = [0]*(limit+1)
    product_counts[0] = 1
    for size in (2, 70, 41, 39):
        for w in range(size, limit+1):
            product_counts[w] += product_counts[w-size]
    for w in range(limit+1):
        assert counts[w] == (product_counts[w-72] if w >= 72 else 0)
        assert passing[w] == (product_counts[w-152] if w >= 152 else 0)
    assert minima == [(1, 4, 1, 2)] and min(passing) == 152
    for c in range(4, 37):
        h = reflect27(1, c, base27_lower(c, 1, 2))
        assert histogram(subtraction(h), 27) == h and not tied_pairs(h)
        assert h[4] < c and h[8] < c and gcd(c, *h[1:-1]) == 1
        assert sum(h) == 39*c-4
    return sum(counts.values()), sum(passing.values())


if __name__ == "__main__":
    n, f, fail, short = census()
    print(f"Exhausted {n:,} regular histograms in ten odd bases. Among {f:,} fixed integers, "
          f"{fail:,} fail the inequality. An interior multiplicity falls below the excess in {short:,} of them.")
    n, ties = test_profiles()
    print(f"Ordinary subtraction verified {n:,} orbit profiles across 44 choices of base, "
          f"including every one of their {ties:,} tied prefix/suffix pairs.")
    n = product_coefficients()
    print(f"All bivariate coefficients and width translations agreed through excess width 40 "
          f"for {n} odd factors.")

    n, found = region_search()
    print(f"Independently varied four even base-27 counts in {n:,} candidate histograms. "
          f"Ordinary subtraction recovered exactly {found} predicted fixed integers.")
    n, passing = region_widths(500)
    print(f"Through width 500, all {n:,} base-27 integers in the two-deficit region verified, "
          f"including {passing:,} satisfying the inequality. Both width series agree in every degree.")
    example = int("CBA98765320CBA976543211", 13)
    h = histogram(example, 13)
    assert subtraction(h) == example and tied_pairs(h) == [(4, 9)]
    assert sum(h[:5]) == sum(h[9:]) == 8
