#!/usr/bin/env python3
"""Direct integer subtraction checks for the odd-base cumulative inequality classification."""
from itertools import product
from math import gcd
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "OddFixedPointInequality"))
from OddInequalityChecks import histogram, subtraction, tied_pairs


def weights(B):
    e = B//8
    a = [(0, 3), (4*e, 12)]
    b = [(0, 9), (1, 2), (2, 2), (3, 2)]
    c = [(0, 2), (2*e, 9), (4*e, 4)]
    d = [(0, 2), (1, 2), (2, 2), (4*e-2, 2), (4*e-1, 2), (4*e, 5)]
    f = [(0, 3), (1, 6), (3, 4), (6, 2)]
    g = [(0, 1), (e, 9), (3*e, 1), (4*e, 4)]
    h = [(0, 3), (1, 2), (2*e-1, 2), (2*e, 6), (2*e+1, 2)]
    tail_a = [(1, 3), (2, 3), (3, 3), (4, 1), (5, 1), (6, 1), (9, 1), (12, 1), (15, 1)]
    tail_b = [(1, 6), (3, 1), (4, 4), (8, 1), (9, 2), (15, 1)]
    tail_c = [(1, 3), (2, 1), (5, 1), (4*e-5, 2), (4*e-2, 2), (4*e-1, 6)]
    return [(a, b), (b, tail_a), (c, d), (d, f), (f, tail_b), (g, h), (h, tail_c)]


def framed(B, pairs):
    counts = [1] + [2]*B
    for d, weight in pairs:
        for label in (d, -d):
            counts[(label-1) % B+1] += weight
    return tuple(counts)


def verify_transitions():
    checked = 0
    for p in range(41):
        B = 8*p+32
        for source, target in weights(B):
            actual = histogram(subtraction(framed(B, source)), B+1)
            assert actual == framed(B, target)
            checked += 1
    return checked


def verify_family(v):
    B = 2**v
    b = B+1
    initial = [1] + [2]*(B-1) + [8]
    initial[B//2] = 26
    first = n = subtraction(initial)
    seen = set()
    ties = []
    width = 2*B+31
    period = 3*v+1
    for j in range(period):
        assert n > 0 and n not in seen
        seen.add(n)
        h = histogram(n, b)
        assert sum(h) == width and all(h) and h[0] == 1 and h[-1] > 1
        assert gcd(*h[1:-1], h[-1]-1) == 1
        for i, u in tied_pairs(h):
            lower, upper = sum(h[:i+1]), sum(h[u:])
            assert lower == upper
            ties.append((j, i, u, lower))
        n = subtraction(h)
    assert n == first
    assert ties == [(2*v-1, 3*B//8, 5*B//8+1, 3*B//4+11)]
    return period


def verify_small_bases():
    checked = 0
    for B in (2, 4):
        for s in (1, 2, 3):
            for core in product(range(1, 7), repeat=B):
                h = (s, *core[:-1], core[-1]+s)
                after = histogram(subtraction(h), B+1)
                assert after[0] <= s
                pairs = tied_pairs(h)
                if after[0] == s and all(after) and after[-1] > s:
                    assert not pairs
                if pairs:
                    word = [j for j, c in enumerate(core, 1) for _ in range(c)]
                    gaps = {x-y for x, y in zip(word, reversed(word), strict=True)}
                    for i, u in pairs:
                        delta = u-1-i
                        assert delta not in gaps and -delta not in gaps
                checked += 1
    return checked


if __name__ == "__main__":
    print(f"Verified {verify_transitions()} exceptional transitions for all multiples of eight from 32 through 352.", flush=True)
    count = sum(verify_family(v) for v in range(5, 13))
    print(f"Verified all {count} phases of eight ordinary integer cycles, in bases 33 through 4097, including every tie and its common count.", flush=True)
    print(f"Verified the skipped-difference criterion and zero-count bound for {verify_small_bases()} regular histograms in bases 3 and 5.", flush=True)
