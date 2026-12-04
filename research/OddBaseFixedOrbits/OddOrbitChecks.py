#!/usr/bin/env python3
"""Independent verification by literal integer subtraction and exhaustive small histograms."""
from itertools import combinations, product
from math import gcd


def counts_of(n, base):
    counts = [0] * base
    while n:
        n, digit = divmod(n, base)
        counts[digit] += 1
    return tuple(counts)


def rearranged(counts, digits):
    value = 0
    base = len(counts)
    for digit in digits:
        for _ in range(counts[digit]):
            value = value * base + digit
    return value


def subtract(counts):
    base = len(counts)
    return rearranged(counts, reversed(range(base))) - rearranged(counts, range(base))


def orbits(base):
    top = base - 1
    a = top & -top
    t = top // a
    unseen = set(range(1, t))
    groups = []
    while unseen:
        pending = [min(unseen)]
        members = set()
        while pending:
            r = pending.pop()
            if r in members:
                continue
            members.add(r)
            pending.extend((2*r % t, -r % t))
        unseen.difference_update(members)
        groups.append(tuple(sorted(a*r for r in members)))
    return t, tuple(groups)


def fits(h, groups):
    c = h[-1] - h[0]
    variable = {d for group in groups for d in group}
    if any(h[d] != 2*c for d in range(1, len(h)-1) if d not in variable):
        return False
    return all(len({h[d] for d in group}) == 1 for group in groups)


def profile(base, groups, s, c, weights):
    counts = [s] + [2*c]*(base-2) + [s+c]
    for group, weight in zip(groups, weights, strict=True):
        for d in group:
            counts[d] = c+weight
    return tuple(counts)


def small_histograms():
    tested = regular = fixed = 0
    for base, max_width in ((3, 35), (5, 26), (7, 23), (9, 22), (11, 21), (13, 20)):
        _, groups = orbits(base)
        for width in range(base, max_width+1):
            for cuts in combinations(range(1, width), base-1):
                s = cuts[0]
                c = width-cuts[-1]-s
                if c <= 0:
                    continue
                edges = (0,) + cuts + (width,)
                h = tuple(hi-lo for lo, hi in zip(edges, edges[1:]))
                regular += 1
                value = subtract(h)
                literal = counts_of(value, base) == h
                if literal:
                    assert h[(base-1)//2] == 2*c
                if min(h[1:-1]) < c:
                    continue
                tested += 1
                assert literal == fits(h, groups), (base, h, literal)
                if literal:
                    assert subtract(counts_of(value, base)) == value
                    fixed += 1
    return regular, tested, fixed


def independent_weights():
    checked = 0
    for base in range(3, 66, 2):
        t, groups = orbits(base)
        for s, c in ((1, 1), (2, 1), (1, 2), (3, 4)):
            found = set()
            for weights in product((0, 1, 3), repeat=len(groups)):
                h = profile(base, groups, s, c, weights)
                value = subtract(h)
                literal = counts_of(value, base)
                assert literal == h and subtract(literal) == value
                assert h[(base-1)//2] == 2*c
                assert sum(h) == 2*s+c*(2*(base-1)-t)+sum(len(g)*k for g, k in zip(groups, weights))
                if s == c == 1:
                    assert gcd(*h[1:-1], c) == 1
                assert value not in found
                found.add(value)
                checked += 1
    _, groups = orbits(61)
    assert sorted(map(len, groups)) == [2, 4, 8]
    width115 = {subtract(h)
                for k in product(range(5), repeat=3)
                if sum(h := profile(61, groups, 1, 1, k)) == 115}
    assert len(width115) == 4
    outside = (1, 3, 2, 3, 1, 4, 1, 3, 2, 3, 3)
    assert counts_of(subtract(outside), 11) == outside
    assert min(outside[1:-1]) < outside[-1]-outside[0]
    return checked


if __name__ == "__main__":
    regular, tested, fixed = small_histograms()
    print(f"Checked {regular:,} regular histograms, including {tested:,} covered by the classification; found {fixed:,} fixed histograms among those covered.")
    print(f"Verified {independent_weights():,} independent choices of orbit weights by integer subtraction in 32 odd bases.")
    print("Base 61 has four such primitive proper points at width 115. The base-eleven example verifies the role of the multiplicity hypothesis.")
